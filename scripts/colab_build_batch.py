#!/usr/bin/env python3
"""Colab / Linux batch verifier for Lean 4 modules (hardened fail-closed edition).

Guarantees:
- Rejects empty module lists, duplicate module entries, invalid module names (including numeric-start
  segments), missing sources, and out-of-order dependent lists (rc=1).
- Exits with non-zero status (1) whenever ANY requested module fails, produces a missing/empty/symlink
  `.olean`, leaves behind a stale pre-existing `.olean` on direct builds, or fails exact 40-byte
  NUL-padded Lean 4.36.0 `.olean` header + commit verification.
- Uses collision-free `<module>.log` filenames (`A.B.log` vs `A_B.log`).
- Distinguishes own-module errors vs upstream dependency build errors.
- Binds `--resume` strictly to: environment fingerprint (`lean-toolchain`, `lean --version`,
  `lake --version`, `lake-manifest.json`, `lakefile.toml`, `--extra-args`, `--lean-args`,
  `--phase2-native`, native dynlib SHA-256 digests, and relevant Lean/Lake environment variables),
  per-module build mode, target source SHA-256, comment-aware transitive local import closure
  source SHA-256, transitive dependency `.olean` SHA-256 closure, and existing on-disk `.olean`
  SHA-256 + valid Lean 4.36.0 binary header.
- Uses exact deterministic native `.so` paths under `--phase2-native`, recording exact dynlib
  SHA-256 hashes and re-verifying every built `.olean` AND every native dynlib at the end of the run.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
MOD_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z_][A-Za-z0-9_.]*)")
EXPECTED_OLEAN_HEADER = b"olean\x02\x014.36.0".ljust(40, b"\x00")
EXPECTED_LEAN_COMMIT = b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

LEAN_ENV_KEYS = (
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN_OPTS",
    "LEAN_ARGS",
    "LEAN_NUM_THREADS",
    "ELAN_TOOLCHAIN",
    "LAKE_NO_CACHE",
    "LAKE_ARTIFACT_CACHE",
    "MATHLIB_NO_CACHE_ON_UPDATE",
)

EXACT_DYNLIB_RELPATHS = (
    pathlib.Path(".lake/build/lib/lean/no__three__in__line_NoThreeInLine_Continuum_QuadtreeFastKernel.so"),
    pathlib.Path(".lake/build/lib/lean/no__three__in__line_NoThreeInLine_Continuum_Phase2Cert_GridArrays.so"),
)


def sha256_file(path: pathlib.Path) -> str:
    if not (path.is_file() and not path.is_symlink()):
        return "MISSING"
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def valid_olean(path: pathlib.Path) -> bool:
    if not (path.is_file() and not path.is_symlink()):
        return False
    if path.stat().st_size <= 96:
        return False
    with path.open("rb") as f:
        hdr = f.read(96)
    return hdr[:40] == EXPECTED_OLEAN_HEADER and hdr[40:80] == EXPECTED_LEAN_COMMIT


def cmd_output(cmd, env) -> str:
    try:
        r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
        lines = (r.stdout + r.stderr).strip().splitlines()
        return lines[0] if lines else f"rc={r.returncode}"
    except Exception as e:
        return f"unavailable ({e})"


def classify_errors(mod: str, log_text: str):
    own_rel = mod.replace(".", "/") + ".lean"
    all_errs = [l for l in log_text.splitlines() if re.search(r"error(\([^)]*\))?:", l)]
    own_errs = [l for l in all_errs if own_rel in l]
    dep_errs = [
        l for l in all_errs
        if own_rel not in l and "build failed" not in l and not l.strip().startswith("error: build failed")
    ]
    if own_errs:
        kind = "OWN_ERROR"
    elif dep_errs:
        kind = "DEP_ERROR"
    else:
        kind = "BUILD_ERROR"
    return kind, own_errs, dep_errs, all_errs


def olean_path_for(mod: str) -> pathlib.Path:
    return ROOT / ".lake" / "build" / "lib" / "lean" / (mod.replace(".", "/") + ".olean")


def ilean_path_for(mod: str) -> pathlib.Path:
    return ROOT / ".lake" / "build" / "lib" / "lean" / (mod.replace(".", "/") + ".ilean")


def c_path_for(mod: str) -> pathlib.Path:
    return ROOT / ".lake" / "build" / "ir" / (mod.replace(".", "/") + ".c")


def is_phase2_chunk(mod: str) -> bool:
    return bool(re.fullmatch(r"NoThreeInLine\.Continuum\.Phase2Cert\.Chunk\d\d", mod))


def strip_lean_comments(text: str) -> str:
    """Replace Lean line/nested-block comments with spaces while preserving newlines."""
    out = []
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "\n":
                    out.append("\n")
                    i += 1
                elif text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif ch == "«":
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == "»":
                    i += 1
                    break
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def local_imports_of(mod: str, imp_cache: dict) -> list[str]:
    if mod not in imp_cache:
        src = ROOT / (mod.replace(".", "/") + ".lean")
        deps = []
        if src.is_file() and not src.is_symlink():
            cleaned = strip_lean_comments(src.read_text(encoding="utf-8"))
            for line in cleaned.splitlines():
                m = IMPORT_RE.match(line)
                if m:
                    tgt = m.group(1)
                    if tgt == "NoThreeInLine" or tgt.startswith("NoThreeInLine."):
                        deps.append(tgt)
        imp_cache[mod] = deps
    return imp_cache[mod]


def transitive_local_deps(mod: str, imp_cache: dict) -> set[str]:
    seen = set()
    stack = [mod]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for d in local_imports_of(cur, imp_cache):
            if d not in seen:
                stack.append(d)
    return seen


def compute_deps_sha256(mod: str, sha_cache: dict, imp_cache: dict) -> str:
    """Deterministic SHA-256 over the full transitive local import source tree of `mod`."""
    seen = transitive_local_deps(mod, imp_cache)
    h = hashlib.sha256()
    for m in sorted(seen):
        if m not in sha_cache:
            sha_cache[m] = sha256_file(ROOT / (m.replace(".", "/") + ".lean"))
        h.update(f"{m}:{sha_cache[m]}\n".encode("utf-8"))
    return h.hexdigest()


def compute_deps_olean_sha256(mod: str, imp_cache: dict) -> str:
    """Deterministic SHA-256 over all on-disk `.olean` artifacts of transitive local imports of `mod`."""
    deps = sorted(transitive_local_deps(mod, imp_cache) - {mod})
    h = hashlib.sha256()
    for d in deps:
        ol = olean_path_for(d)
        ok_hdr = "OK" if valid_olean(ol) else "INVALID"
        h.update(f"{d}:{ok_hdr}:{sha256_file(ol)}\n".encode("utf-8"))
    return h.hexdigest()


def ensure_phase2_dynlibs(env, extra_args):
    r = subprocess.run(
        [
            "lake", "build", *extra_args,
            "NoThreeInLine.Continuum.QuadtreeFastKernel:dynlib",
            "NoThreeInLine.Continuum.Phase2Cert.GridArrays:dynlib",
        ],
        cwd=ROOT, env=env, capture_output=True, text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"Failed building Phase-2 dynlibs (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    paths = []
    hashes = {}
    for rel in EXACT_DYNLIB_RELPATHS:
        p = ROOT / rel
        if not (p.is_file() and not p.is_symlink() and p.stat().st_size > 0):
            raise RuntimeError(f"Expected native dynlib missing or invalid: {p}")
        paths.append(str(p))
        hashes[rel.as_posix()] = sha256_file(p)
    return tuple(paths), hashes


def safe_log_path(logs_dir: pathlib.Path, mod: str) -> pathlib.Path:
    cand = (logs_dir / (mod + ".log")).resolve()
    if cand.parent != logs_dir.resolve():
        raise ValueError(f"Unsafe log path escaped logs_dir: {cand}")
    return cand


def build_one(mod: str, env, extra_args, lean_args, log_path: pathlib.Path, dynlibs=None, use_direct_lean=False):
    t0 = time.time()
    ol = olean_path_for(mod)
    il = ilean_path_for(mod)
    cf = c_path_for(mod)
    if dynlibs or use_direct_lean:
        ol.parent.mkdir(parents=True, exist_ok=True)
        cf.parent.mkdir(parents=True, exist_ok=True)
        if ol.is_file() or ol.is_symlink():
            ol.unlink()
        cmd = ["lake", "env", "lean", *lean_args]
        if dynlibs:
            for so in dynlibs:
                cmd.append(f"--load-dynlib={so}")
        cmd.extend(["-o", str(ol), "-i", str(il), "-c", str(cf), mod.replace(".", "/") + ".lean"])
        mode = "direct_lean_native" if dynlibs else "direct_lean"
    else:
        cmd = ["lake", "build", *extra_args, mod]
        mode = "lake_build"
    with log_path.open("w", encoding="utf-8") as f:
        r = subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
    dt = time.time() - t0
    return r.returncode, dt, cmd, mode


def main():
    ap = argparse.ArgumentParser(description="Fail-closed batch Lean verifier for Colab/Linux.")
    ap.add_argument("modules_file", nargs="?", default=str(ROOT / "scripts" / "colab_modules.txt"))
    ap.add_argument("--logs", default="/content/build_logs")
    ap.add_argument(
        "--resume", action="store_true",
        help="Skip modules already OK in status.json ONLY when env, mode, dynlibs, source, transitive deps, dep .oleans, and target .olean SHA-256 all match.",
    )
    ap.add_argument(
        "--phase2-native", action="store_true",
        help="Build Phase-2 Chunk00..Chunk31 using exact native QuadtreeFastKernel/GridArrays dynlibs.",
    )
    ap.add_argument("--jobs", type=int, default=4, help="Parallel worker count for --phase2-native chunk builds (default 4).")
    ap.add_argument("--extra-args", nargs="*", default=[], help="Extra arguments passed to `lake build`.")
    ap.add_argument("--lean-args", nargs="*", default=[], help="Extra arguments passed to direct `lake env lean`.")
    args = ap.parse_args()

    logs_dir = pathlib.Path(args.logs).resolve()
    logs_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")

    mod_file = pathlib.Path(args.modules_file)
    if not mod_file.is_file():
        print(f"ERROR: modules file not found: {mod_file}", file=sys.stderr)
        sys.exit(1)

    mods = [
        m.strip() for m in mod_file.read_text(encoding="utf-8").splitlines()
        if m.strip() and not m.strip().startswith("#")
    ]
    if not mods:
        print(f"ERROR: empty module list in {mod_file}", file=sys.stderr)
        sys.exit(1)

    seen_mods = set()
    for m in mods:
        if not MOD_RE.fullmatch(m):
            print(f"ERROR: invalid module name: {m!r}", file=sys.stderr)
            sys.exit(1)
        if m in seen_mods:
            print(f"ERROR: duplicate module entry in {mod_file}: {m}", file=sys.stderr)
            sys.exit(1)
        seen_mods.add(m)

    status_path = logs_dir / "status.json"
    prev_payload = {}
    prev_status = {}
    if args.resume and status_path.exists():
        try:
            prev_payload = json.loads(status_path.read_text(encoding="utf-8"))
            prev_status = prev_payload.get("modules", {})
        except Exception:
            prev_payload = {}
            prev_status = {}

    lean_ver = cmd_output(["lean", "--version"], env)
    lake_ver = cmd_output(["lake", "--version"], env)
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() if (ROOT / "lean-toolchain").exists() else "MISSING"
    manifest_sha = sha256_file(ROOT / "lake-manifest.json")
    lakefile_sha = sha256_file(ROOT / "lakefile.toml")
    lean_env = {k: env.get(k) for k in LEAN_ENV_KEYS if k in env}

    sha_cache = {}
    imp_cache = {}
    pos_of = {m: idx for idx, m in enumerate(mods)}
    out_of_order = {}
    for idx, m in enumerate(mods):
        tdeps = transitive_local_deps(m, imp_cache) - {m}
        later = sorted([d for d in tdeps if d in pos_of and pos_of[d] > idx], key=lambda x: pos_of[x])
        if later:
            out_of_order[m] = later

    if out_of_order:
        meta = {
            "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "root": str(ROOT),
            "modules_file": str(mod_file),
            "module_count": len(mods),
            "phase2_native": args.phase2_native,
            "jobs": args.jobs,
            "lean_version": lean_ver,
            "lake_version": lake_ver,
            "lean_toolchain": toolchain,
            "lake_manifest_sha256": manifest_sha,
            "lakefile_sha256": lakefile_sha,
            "lean_env": lean_env,
            "env_fingerprint": "ORDER_CHECK_FAILED",
            "dynlib_sha256": {},
        }
        results = {}
        for m in mods:
            results[m] = {
                "status": "FAIL",
                "mode": "order_check",
                "error_kind": "OUT_OF_ORDER" if m in out_of_order else "ABORTED_OUT_OF_ORDER",
                "later_deps": out_of_order.get(m, []),
            }
        payload = {
            "meta": meta,
            "counts": {"total": len(mods), "ok": 0, "fail": len(mods), "skipped": 0},
            "own_error_modules": list(out_of_order.keys()),
            "dep_error_modules": [],
            "unverified_modules": list(mods),
            "modules": results,
        }
        status_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        (logs_dir / "UNVERIFIED.txt").write_text("\n".join(mods) + "\n", encoding="utf-8")
        for m, later in out_of_order.items():
            print(f"ERROR: module {m} appears before transitive dependencies: {', '.join(later)}", file=sys.stderr)
        sys.exit(1)

    dynlibs = None
    dynlib_hashes = {}
    if args.phase2_native and any(is_phase2_chunk(m) for m in mods):
        dynlibs, dynlib_hashes = ensure_phase2_dynlibs(env, args.extra_args)

    env_fp = hashlib.sha256(
        json.dumps(
            {
                "lean_version": lean_ver,
                "lake_version": lake_ver,
                "lean_toolchain": toolchain,
                "lake_manifest_sha256": manifest_sha,
                "lakefile_sha256": lakefile_sha,
                "extra_args": args.extra_args,
                "lean_args": args.lean_args,
                "phase2_native": args.phase2_native,
                "dynlib_sha256": dynlib_hashes,
                "lean_env": lean_env,
            },
            sort_keys=True,
        ).encode("utf-8")
    ).hexdigest()

    meta = {
        "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "root": str(ROOT),
        "modules_file": str(mod_file),
        "module_count": len(mods),
        "phase2_native": args.phase2_native,
        "jobs": args.jobs,
        "lean_version": lean_ver,
        "lake_version": lake_ver,
        "lean_toolchain": toolchain,
        "lake_manifest_sha256": manifest_sha,
        "lakefile_sha256": lakefile_sha,
        "lean_env": lean_env,
        "env_fingerprint": env_fp,
        "dynlib_sha256": dynlib_hashes,
    }

    summary = logs_dir / "SUMMARY.txt"
    summary.write_text(
        f"started {meta['started']} ({len(mods)} modules)\n"
        f"lean={lean_ver} | lake={lake_ver} | toolchain={toolchain}\n"
        f"lake-manifest.json sha256={manifest_sha} | env_fp={env_fp[:12]}\n",
        encoding="utf-8",
    )

    def note(line: str):
        with summary.open("a", encoding="utf-8") as f:
            f.write(line + "\n")
        print(line, flush=True)

    if dynlibs:
        note(f"Native dynlibs ready: {dynlib_hashes}")

    results = {}
    ok = fail = skipped = 0
    own_fail_mods = []
    dep_fail_mods = []
    used_native_chunks = False

    def can_resume(mod: str, src_sha: str, deps_sha: str, deps_olean_sha: str, expected_mode: str) -> bool:
        if not args.resume:
            return False
        prev_meta = prev_payload.get("meta", {})
        if prev_meta.get("env_fingerprint") != env_fp:
            return False
        if prev_meta.get("phase2_native") != args.phase2_native:
            return False
        if prev_meta.get("dynlib_sha256", {}) != dynlib_hashes:
            return False
        prev = prev_status.get(mod)
        if not prev or prev.get("status") != "OK":
            return False
        if prev.get("mode") != expected_mode:
            return False
        if prev.get("sha256") != src_sha or prev.get("deps_sha256") != deps_sha:
            return False
        if prev.get("deps_olean_sha256") != deps_olean_sha:
            return False
        ol = olean_path_for(mod)
        if not valid_olean(ol):
            return False
        return sha256_file(ol) == prev.get("olean_sha256")

    def save_status():
        status_payload = {
            "meta": meta,
            "counts": {"total": len(mods), "ok": ok, "fail": fail, "skipped": skipped},
            "own_error_modules": own_fail_mods,
            "dep_error_modules": dep_fail_mods,
            "unverified_modules": [x for x in mods if results.get(x, {}).get("status") != "OK"],
            "modules": results,
        }
        status_path.write_text(json.dumps(status_payload, indent=2), encoding="utf-8")

    def record_result(
        idx_label: str,
        m: str,
        src_sha: str,
        deps_sha: str,
        deps_olean_sha: str,
        rc: int,
        dt: float,
        cmd,
        mode: str,
        log: pathlib.Path,
    ):
        nonlocal ok, fail
        ol = olean_path_for(m)
        if rc == 0 and valid_olean(ol):
            ok += 1
            ol_sha = sha256_file(ol)
            results[m] = {
                "status": "OK",
                "mode": mode,
                "cmd": cmd,
                "seconds": round(dt, 2),
                "sha256": src_sha,
                "deps_sha256": deps_sha,
                "deps_olean_sha256": deps_olean_sha,
                "olean_bytes": ol.stat().st_size,
                "olean_sha256": ol_sha,
                "log": str(log),
            }
            note(f"[{idx_label}] OK   {m} [{mode}] ({dt:.1f}s) src={src_sha[:12]} olean={ol_sha[:12]}")
        else:
            fail += 1
            text = log.read_text(encoding="utf-8", errors="replace") if log.exists() else ""
            kind, own_errs, dep_errs, all_errs = classify_errors(m, text)
            if rc == 0 and not valid_olean(ol):
                kind = "MISSING_OR_INVALID_OLEAN"
            if kind == "OWN_ERROR":
                own_fail_mods.append(m)
            else:
                dep_fail_mods.append(m)
            results[m] = {
                "status": "FAIL",
                "mode": mode,
                "cmd": cmd,
                "error_kind": kind,
                "returncode": rc,
                "seconds": round(dt, 2),
                "sha256": src_sha,
                "deps_sha256": deps_sha,
                "deps_olean_sha256": deps_olean_sha,
                "own_error_count": len(own_errs),
                "dep_error_count": len(dep_errs),
                "total_error_count": len(all_errs),
                "sample_errors": (own_errs or dep_errs or all_errs)[:5],
                "log": str(log),
            }
            note(
                f"[{idx_label}] FAIL {m} [{kind}] ({dt:.1f}s) "
                f"own_errs={len(own_errs)} dep_errs={len(dep_errs)} src={src_sha[:12]}"
            )
            for l in (own_errs or dep_errs or all_errs)[:3]:
                note("      " + l[:300])
        save_status()

    i = 0
    while i < len(mods):
        m = mods[i]
        if args.phase2_native and dynlibs and is_phase2_chunk(m):
            used_native_chunks = True
            batch = []
            while i < len(mods) and is_phase2_chunk(mods[i]):
                bm = mods[i]
                i += 1
                src = ROOT / (bm.replace(".", "/") + ".lean")
                src_sha = sha256_file(src)
                deps_sha = compute_deps_sha256(bm, sha_cache, imp_cache)
                deps_ol_sha = compute_deps_olean_sha256(bm, imp_cache)
                if src_sha == "MISSING":
                    log = safe_log_path(logs_dir, bm)
                    log.write_text(f"error: source file not found: {src}\n", encoding="utf-8")
                    record_result(f"{i}/{len(mods)}", bm, src_sha, deps_sha, deps_ol_sha, 1, 0.0, [], "missing_src", log)
                elif can_resume(bm, src_sha, deps_sha, deps_ol_sha, "direct_lean_native"):
                    skipped += 1
                    ok += 1
                    results[bm] = prev_status[bm]
                    note(f"[{i}/{len(mods)}] SKIP {bm} (verified resume src={src_sha[:12]} deps={deps_sha[:12]})")
                    save_status()
                else:
                    batch.append((i, bm, src_sha, deps_sha, deps_ol_sha))
            if batch:
                with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
                    fut_map = {}
                    for bi, bm, bsha, bdsha, bdolsha in batch:
                        log = safe_log_path(logs_dir, bm)
                        fut = ex.submit(build_one, bm, env, args.extra_args, args.lean_args, log, dynlibs, True)
                        fut_map[fut] = (bi, bm, bsha, bdsha, bdolsha, log)
                    for fut in concurrent.futures.as_completed(fut_map):
                        bi, bm, bsha, bdsha, bdolsha, log = fut_map[fut]
                        rc, dt, cmd, mode = fut.result()
                        record_result(f"{bi}/{len(mods)}", bm, bsha, bdsha, bdolsha, rc, dt, cmd, mode, log)
            continue

        i += 1
        src = ROOT / (m.replace(".", "/") + ".lean")
        src_sha = sha256_file(src)
        deps_sha = compute_deps_sha256(m, sha_cache, imp_cache)
        deps_ol_sha = compute_deps_olean_sha256(m, imp_cache)
        log = safe_log_path(logs_dir, m)
        if src_sha == "MISSING":
            log.write_text(f"error: source file not found: {src}\n", encoding="utf-8")
            record_result(f"{i}/{len(mods)}", m, src_sha, deps_sha, deps_ol_sha, 1, 0.0, [], "missing_src", log)
            continue

        use_direct = used_native_chunks and (
            m == "NoThreeInLine.Continuum.Phase2Cert"
            or "NoThreeInLine.Continuum.Phase2Cert" in (imp_cache.get(m) or [])
            or m in {
                "NoThreeInLine.Closure.CertifiedExit",
                "NoThreeInLine.Closure.UnconditionalMainTheorem",
                "NoThreeInLine.VerificationTarget",
                "NoThreeInLine.AxiomAudit",
            }
        )
        expected_mode = "direct_lean" if use_direct else "lake_build"
        if can_resume(m, src_sha, deps_sha, deps_ol_sha, expected_mode):
            skipped += 1
            ok += 1
            results[m] = prev_status[m]
            note(f"[{i}/{len(mods)}] SKIP {m} (verified resume src={src_sha[:12]} deps={deps_sha[:12]})")
            save_status()
            continue

        rc, dt, cmd, mode = build_one(m, env, args.extra_args, args.lean_args, log, dynlibs=None, use_direct_lean=use_direct)
        record_result(f"{i}/{len(mods)}", m, src_sha, deps_sha, deps_ol_sha, rc, dt, cmd, mode, log)

    # Final post-run artifact verification pass across ALL requested modules and native dynlibs
    post_missing = []
    for m in mods:
        if results.get(m, {}).get("status") == "OK":
            ol = olean_path_for(m)
            if not (valid_olean(ol) and sha256_file(ol) == results[m].get("olean_sha256")):
                post_missing.append(m)
                results[m]["status"] = "FAIL"
                results[m]["error_kind"] = "POST_VERIFY_FAILED"
                ok -= 1
                fail += 1
    if post_missing:
        note("POST-VERIFY FAILED FOR: " + ", ".join(post_missing))
        save_status()

    dynlib_tampered = []
    for rel_str, want_sha in dynlib_hashes.items():
        p = ROOT / rel_str
        if not (p.is_file() and not p.is_symlink() and sha256_file(p) == want_sha):
            dynlib_tampered.append(rel_str)
    if dynlib_tampered:
        note("POST-VERIFY DYNLIB CHANGED OR INVALID: " + ", ".join(dynlib_tampered))
        for m in mods:
            if results.get(m, {}).get("status") == "OK" and results[m].get("mode") == "direct_lean_native":
                results[m]["status"] = "FAIL"
                results[m]["error_kind"] = "POST_VERIFY_DYNLIB_CHANGED"
                ok -= 1
                fail += 1
        save_status()

    unverified = [x for x in mods if results.get(x, {}).get("status") != "OK"]
    (logs_dir / "UNVERIFIED.txt").write_text("\n".join(unverified) + ("\n" if unverified else ""), encoding="utf-8")

    note(
        f"done {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}: "
        f"ok={ok} (skipped={skipped}) fail={fail} own_fail={len(own_fail_mods)} dep_fail={len(dep_fail_mods)}"
    )
    if unverified:
        note("UNVERIFIED MODULES: " + ", ".join(unverified))
    sys.exit(1 if (fail > 0 or len(unverified) > 0 or len(dynlib_tampered) > 0) else 0)


if __name__ == "__main__":
    main()
