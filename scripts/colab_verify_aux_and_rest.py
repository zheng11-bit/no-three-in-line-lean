#!/usr/bin/env python3
import hashlib, os, re, shutil, subprocess, sys, tarfile, time

REPO = '/content/no-three-in-line-lean'
DRIVE = '/content/drive/MyDrive/Lean_Verification/run_20261207'
TAR_NAME = 'sync_aux_33_v2.tar.gz'
CANDS = [f'/content/{TAR_NAME}', f'/tmp/{TAR_NAME}', os.path.join(DRIVE, TAR_NAME)]
EXPECTED_GEOPIN_SHA = '53de1d08fd95921c6e63fedab7717054f5b06b76acf083477911d3a2d2073b43'
EXPECTED_AUX_SHA = '8f84c99f2bbe2b2b5d978713e9d7b7e16e51431b5a2fc5dd7736a9d7c0ff1913'

REMAINING_8 = [
    'NoThreeInLine.Closure.ConcreteStkSeqDischarge',
    'NoThreeInLine.Closure.ConcreteConSeqDischarge',
    'NoThreeInLine.Closure.ConcreteConDrift',
    'NoThreeInLine.Closure.ConcreteConFinalDischarge',
    'NoThreeInLine.Closure.ConcreteStkDrift',
    'NoThreeInLine.Closure.ConcreteStkDevWinDischarge',
    'NoThreeInLine.Closure.ConcreteStkFinalDischarge',
    'NoThreeInLine.Closure.ConcreteFourTailsAssembly',
]

def print_errors(label, text, max_errs=45, max_lines=8):
    lines = text.splitlines()
    errs = []
    i = 0
    while i < len(lines):
        if re.search(r':\d+:\d+:\s*error:', lines[i]) or lines[i].startswith('error:'):
            block = [lines[i]]
            j = i + 1
            while j < len(lines) and len(block) < max_lines:
                if re.search(r':\d+:\d+:\s*(error|warning|info):', lines[j]):
                    break
                block.append(lines[j])
                j += 1
            errs.append('\n'.join(block))
            i = j
        else:
            i += 1
    print(f'=== {label}: {len(errs)} ERROR BLOCKS (showing first {min(len(errs), max_errs)}) ===', flush=True)
    for idx, blk in enumerate(errs[:max_errs], 1):
        print(f'[E{idx}] {blk}', flush=True)
    if not errs:
        print('TAIL OUTPUT:\n' + '\n'.join(lines[-30:]), flush=True)

def update_checkpoint(tag, extra_files):
    if not os.path.isdir(DRIVE):
        print('WARNING: Drive dir missing:', DRIVE, flush=True)
        return
    t0 = time.time()
    ckpt_tmp = f'/tmp/closure_checkpoint_{tag}.tar.gz'
    existing_extra = [f for f in extra_files if os.path.exists(os.path.join(REPO, f))]
    cmd = ['tar', '-czf', ckpt_tmp, '-C', REPO, '.lake/build'] + existing_extra
    subprocess.run(cmd, check=True)
    dst = os.path.join(DRIVE, 'closure_checkpoint_latest.tar.gz')
    shutil.copy2(ckpt_tmp, dst + '.tmp')
    os.replace(dst + '.tmp', dst)
    print(f'DRIVE CHECKPOINT UPDATED ({tag}): {dst} ({os.path.getsize(dst)/1048576:.2f} MiB in {time.time()-t0:.1f}s)', flush=True)

def ensure_env_and_repo():
    elan_bin = os.path.expanduser('~/.elan/bin')
    if not os.path.exists(os.path.join(elan_bin, 'lake')):
        print('=== INSTALLING ELAN ===', flush=True)
        subprocess.run(
            'curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none',
            shell=True, check=True
        )
    env = os.environ.copy()
    env['PATH'] = elan_bin + ':' + env['PATH']

    if not os.path.isdir(REPO) or not os.path.isdir(os.path.join(REPO, '.lake/build')):
        print('=== AUTO-RESTORING REPO + CHECKPOINT FROM DRIVE ===', flush=True)
        if not os.path.isdir(DRIVE):
            print('ERROR: Drive not mounted at', DRIVE, flush=True)
            sys.exit(3)
        entries = sorted(os.listdir(DRIVE))
        print('DRIVE CONTENTS:', entries, flush=True)
        # Find base source archive and packages archive if present
        os.makedirs(REPO, exist_ok=True)
        src_cands = [e for e in entries if e.endswith('.tar.gz') and ('repo' in e or 'src' in e or 'no3' in e or 'snapshot' in e) and 'checkpoint' not in e and 'sync' not in e and 'packages' not in e]
        pkg_cands = [e for e in entries if e.endswith('.tar.gz') and 'packages' in e]
        ckpt_path = os.path.join(DRIVE, 'closure_checkpoint_latest.tar.gz')
        if not os.path.exists(os.path.join(REPO, 'lakefile.toml')):
            if not src_cands:
                print('ERROR: No base repo tarball found in', DRIVE, 'entries=', entries, flush=True)
                sys.exit(3)
            src_tar = os.path.join(DRIVE, src_cands[-1])
            print('EXTRACTING BASE REPO:', src_tar, flush=True)
            with tarfile.open(src_tar, 'r:gz') as tf:
                names = tf.getnames()
            if names and names[0].startswith('no-three-in-line-lean/'):
                subprocess.run(['tar', '-xzf', src_tar, '-C', '/content'], check=True)
            else:
                subprocess.run(['tar', '-xzf', src_tar, '-C', REPO], check=True)
        if pkg_cands and not os.path.isdir(os.path.join(REPO, '.lake/packages/mathlib')):
            pkg_tar = os.path.join(DRIVE, pkg_cands[-1])
            print('EXTRACTING LAKE PACKAGES:', pkg_tar, flush=True)
            subprocess.run(['tar', '-xzf', pkg_tar, '-C', REPO], check=True)
        if os.path.exists(ckpt_path):
            print('EXTRACTING CLOSURE CHECKPOINT:', ckpt_path, flush=True)
            subprocess.run(['tar', '-xzf', ckpt_path, '-C', REPO], check=True)
        else:
            print('WARNING: closure_checkpoint_latest.tar.gz not found at', ckpt_path, flush=True)
        if not os.path.isdir(os.path.join(REPO, '.lake/packages/mathlib')):
            print('=== FETCHING MATHLIB CACHE VIA LAKE ===', flush=True)
            subprocess.run(['lake', 'exe', 'cache', 'get'], cwd=REPO, env=env, check=False)

    # Ensure toolchain is installed
    tc = open(os.path.join(REPO, 'lean-toolchain'), encoding='utf-8').read().strip()
    print('LEAN TOOLCHAIN:', tc, flush=True)
    subprocess.run(['lean', '--version'], cwd=REPO, env=env, check=True)
    return env

def main():
    tar_path = next((p for p in CANDS if os.path.exists(p)), None)
    if tar_path is None:
        print(f'ERROR: Missing {TAR_NAME} in {CANDS}', flush=True)
        sys.exit(2)
    print('USING TAR:', tar_path, os.path.getsize(tar_path), 'bytes', flush=True)

    env = ensure_env_and_repo()

    if os.path.isdir(DRIVE) and tar_path != os.path.join(DRIVE, TAR_NAME):
        shutil.copy2(tar_path, os.path.join(DRIVE, TAR_NAME))

    with tarfile.open(tar_path, 'r:gz') as tf:
        for m in tf.getmembers():
            if m.name.startswith('NoThreeInLine/'):
                tf.extract(m, path=REPO)

    geopin_rel = 'NoThreeInLine/Closure/ConcreteConSeqGeoPin.lean'
    aux_rel = 'NoThreeInLine/Closure/ConcreteConSeqAux.lean'
    got_gp = hashlib.sha256(open(os.path.join(REPO, geopin_rel), 'rb').read()).hexdigest()
    got_aux = hashlib.sha256(open(os.path.join(REPO, aux_rel), 'rb').read()).hexdigest()
    assert got_gp == EXPECTED_GEOPIN_SHA, f'SHA mismatch on {geopin_rel}: {got_gp[:12]} != {EXPECTED_GEOPIN_SHA[:12]}'
    assert got_aux == EXPECTED_AUX_SHA, f'SHA mismatch on {aux_rel}: {got_aux[:12]} != {EXPECTED_AUX_SHA[:12]}'
    print('VERIFIED', geopin_rel, got_gp[:12], flush=True)
    print('VERIFIED', aux_rel, got_aux[:12], flush=True)

    log_dir = os.path.join(DRIVE, 'logs_aux_v2_round') if os.path.isdir(DRIVE) else '/tmp/logs_aux_v2_round'
    os.makedirs(log_dir, exist_ok=True)

    # 1. Build updated ConcreteConSeqGeoPin (53de1d08fd95) first
    mod_gp = 'NoThreeInLine.Closure.ConcreteConSeqGeoPin'
    print('=== LAKE BUILD', mod_gp, '===', flush=True)
    t0 = time.time()
    proc_gp = subprocess.run(['lake', 'build', mod_gp], cwd=REPO, env=env, capture_output=True, text=True)
    dt_gp = time.time() - t0
    out_gp = proc_gp.stdout + ('\n' + proc_gp.stderr if proc_gp.stderr else '')
    open(os.path.join(log_dir, 'ConcreteConSeqGeoPin.log'), 'w', encoding='utf-8').write(out_gp)
    print(f'BUILD {mod_gp} RC={proc_gp.returncode} ELAPSED={dt_gp:.1f}s', flush=True)
    if proc_gp.returncode != 0:
        print_errors(mod_gp, out_gp, max_errs=40)
        sys.exit(1)

    # 2. Build ConcreteConSeqAux (8f84c99f2bbe)
    mod_aux = 'NoThreeInLine.Closure.ConcreteConSeqAux'
    print('=== LAKE BUILD', mod_aux, '===', flush=True)
    t0 = time.time()
    proc = subprocess.run(['lake', 'build', mod_aux], cwd=REPO, env=env, capture_output=True, text=True)
    elapsed = time.time() - t0
    combined = proc.stdout + ('\n' + proc.stderr if proc.stderr else '')
    open(os.path.join(log_dir, 'ConcreteConSeqAux.log'), 'w', encoding='utf-8').write(combined)
    open('/tmp/aux_build.log', 'w', encoding='utf-8').write(combined)
    print(f'BUILD {mod_aux} RC={proc.returncode} ELAPSED={elapsed:.1f}s', flush=True)
    if proc.returncode != 0:
        print_errors(mod_aux, combined, max_errs=45, max_lines=10)
        sys.exit(1)

    # 3. Axiom audit on ConcreteConSeqGeoPin + ConcreteConSeqAux
    open('/tmp/AuditAux33.lean', 'w', encoding='utf-8').write(
        'import NoThreeInLine.Closure.ConcreteConSeqAux\n'
        '#print axioms NoThreeInLine.Closure.card_conRes_unpinned_active_le\n'
        '#print axioms NoThreeInLine.Closure.card_conBase_geomBlocked_pin_le\n'
        '#print axioms NoThreeInLine.Closure.card_conBase_anyLine_pin_le\n'
        '#print axioms NoThreeInLine.Closure.card_conBase_lowLine_pin_le\n'
        '#print axioms NoThreeInLine.Closure.seqGrid_goodDens_of_not_gloFull\n'
        '#print axioms NoThreeInLine.Closure.abstract_gv_early_and_late_bounds\n'
        '#print axioms NoThreeInLine.Closure.partialExpect_doubleExtra_split_bound\n'
    )
    ax = subprocess.run(['lake', 'env', 'lean', '/tmp/AuditAux33.lean'], cwd=REPO, env=env, capture_output=True, text=True)
    print('=== AUX AXIOM AUDIT RC=' + str(ax.returncode) + ' ===\n' + ax.stdout, flush=True)
    if ax.stderr:
        print('AXIOM STDERR:\n' + ax.stderr, flush=True)
    assert ax.returncode == 0 and 'sorryAx' not in ax.stdout and 'ofReduceBool' not in ax.stdout

    extra_src = [
        'NoThreeInLine/Closure/ConcreteConSeqGeoPin.lean',
        'NoThreeInLine/Closure/ConcreteStkCharEnergyDischarge.lean',
        'NoThreeInLine/Closure/ConcreteConSeqAux.lean',
    ]
    update_checkpoint('33', extra_src)

    # 4. Build the remaining 8 Closure modules in topological order
    results = {}
    any_new_ok = False
    for mod in REMAINING_8:
        print('=== LAKE BUILD', mod, '===', flush=True)
        t0 = time.time()
        p = subprocess.run(['lake', 'build', mod], cwd=REPO, env=env, capture_output=True, text=True)
        dt = time.time() - t0
        out = p.stdout + ('\n' + p.stderr if p.stderr else '')
        short = mod.split('.')[-1]
        open(os.path.join(log_dir, f'{short}.log'), 'w', encoding='utf-8').write(out)
        results[mod] = (p.returncode, dt)
        print(f'BUILD {mod} RC={p.returncode} ELAPSED={dt:.1f}s', flush=True)
        if p.returncode == 0:
            any_new_ok = True
        else:
            print_errors(short, out, max_errs=25, max_lines=8)

    mods_txt = [l.strip() for l in open(os.path.join(REPO, 'scripts/colab_closure_modules.txt'), encoding='utf-8') if l.strip() and not l.strip().startswith('#')]
    built = [m for m in mods_txt if os.path.exists(os.path.join(REPO, '.lake/build/lib/lean', m.replace('.', '/') + '.olean'))]
    print(f'CLOSURE OLEANS BUILT: {len(built)}/{len(mods_txt)}', flush=True)
    for mod, (rc, dt) in results.items():
        print(f'  {mod}: RC={rc} ({dt:.1f}s)', flush=True)

    if any_new_ok:
        update_checkpoint(str(len(built)), extra_src)

    if len(built) == len(mods_txt):
        print('=== ALL 41/41 CLOSURE MODULES BUILT! ===', flush=True)
        sys.exit(0)
    else:
        print('=== PARTIAL CLOSURE PROGRESS (SEE ERRORS ABOVE) ===', flush=True)
        sys.exit(1)

if __name__ == '__main__':
    main()
