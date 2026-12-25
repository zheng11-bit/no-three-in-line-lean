#!/usr/bin/env python3
import hashlib, os, shutil, subprocess, tarfile, time

REPO = '/content/no-three-in-line-lean'
DRIVE = '/content/drive/MyDrive/Lean_Verification/run_20261207'
CANDS = ['/content/sync_verified_32.tar.gz', '/tmp/sync_verified_32.tar.gz', os.path.join(DRIVE, 'sync_verified_32.tar.gz')]
TAR_PATH = next((p for p in CANDS if os.path.exists(p)), None)
assert TAR_PATH is not None, f'Missing sync_verified_32.tar.gz in {CANDS}'
print('USING TAR:', TAR_PATH, os.path.getsize(TAR_PATH), 'bytes', flush=True)

assert os.path.isdir(REPO), f'Missing repo {REPO} (restore Cells 1-7 first!)'
assert os.path.isdir(os.path.join(REPO, '.lake/build')), 'Missing .lake/build (restore checkpoint first!)'

if os.path.isdir(DRIVE) and TAR_PATH != os.path.join(DRIVE, 'sync_verified_32.tar.gz'):
    shutil.copy2(TAR_PATH, os.path.join(DRIVE, 'sync_verified_32.tar.gz'))

with tarfile.open(TAR_PATH, 'r:gz') as tf:
    for m in tf.getmembers():
        if m.name.startswith('NoThreeInLine/'):
            tf.extract(m, path=REPO)

expected = {
    'NoThreeInLine/Closure/ConcreteConSeqGeoPin.lean': 'b8a9e0b96928d7897b4cf0e411f6ae33d0f69079aa00672ac058900d41b9127f',
    'NoThreeInLine/Closure/ConcreteStkCharEnergyDischarge.lean': '0a9d0980a499235aabd0dafa59c9405b98ac6d9eb4570caecfb4bc8beb88ef94',
}
for rel, sha in expected.items():
    got = hashlib.sha256(open(os.path.join(REPO, rel), 'rb').read()).hexdigest()
    assert got == sha, f'SHA mismatch on {rel}: {got[:12]} != {sha[:12]}'
    print('VERIFIED', rel, got[:12], flush=True)

env = os.environ.copy()
env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env['PATH']

for mod in ['NoThreeInLine.Closure.ConcreteConSeqGeoPin', 'NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge']:
    print('=== LAKE BUILD', mod, '===', flush=True)
    t0 = time.time()
    proc = subprocess.run(['lake', 'build', mod], cwd=REPO, env=env, capture_output=True, text=True)
    print(f'BUILD {mod} RC={proc.returncode} ELAPSED={time.time()-t0:.1f}s', flush=True)
    if proc.stdout.strip():
        print('STDOUT tail:\n' + '\n'.join(proc.stdout.strip().splitlines()[-15:]), flush=True)
    if proc.stderr.strip():
        print('STDERR tail:\n' + '\n'.join(proc.stderr.strip().splitlines()[-15:]), flush=True)
    assert proc.returncode == 0, f'lake build {mod} failed'

open('/tmp/Audit32.lean', 'w', encoding='utf-8').write(
    'import NoThreeInLine.Closure.ConcreteConSeqGeoPin\n'
    'import NoThreeInLine.Closure.ConcreteStkCharEnergyDischarge\n'
    '#print axioms NoThreeInLine.Closure.card_conBase_pin_le\n'
    '#print axioms NoThreeInLine.Closure.card_conBase_band1_pin_le\n'
    '#print axioms NoThreeInLine.Closure.concretePaperSpecFull_charEnergyInt_tail_discharged\n'
)
ax = subprocess.run(['lake', 'env', 'lean', '/tmp/Audit32.lean'], cwd=REPO, env=env, capture_output=True, text=True)
print('=== AXIOM AUDIT RC=' + str(ax.returncode) + ' ===\n' + ax.stdout, flush=True)
if ax.stderr.strip():
    print('AX_STDERR:', ax.stderr, flush=True)
assert ax.returncode == 0 and 'sorryAx' not in ax.stdout and 'ofReduceBool' not in ax.stdout

mods_txt = [l.strip() for l in open(os.path.join(REPO, 'scripts/colab_closure_modules.txt'), encoding='utf-8') if l.strip() and not l.strip().startswith('#')]
built = [m for m in mods_txt if os.path.exists(os.path.join(REPO, '.lake/build/lib/lean', m.replace('.', '/') + '.olean'))]
print(f'CLOSURE OLEANS BUILT: {len(built)}/{len(mods_txt)}', flush=True)

if os.path.isdir(DRIVE):
    t0 = time.time()
    ckpt_tmp = '/tmp/closure_checkpoint_32.tar.gz'
    subprocess.run(['tar', '-czf', ckpt_tmp, '-C', REPO, '.lake/build', 'NoThreeInLine/Closure/ConcreteConSeqGeoPin.lean', 'NoThreeInLine/Closure/ConcreteStkCharEnergyDischarge.lean'], check=True)
    dst = os.path.join(DRIVE, 'closure_checkpoint_latest.tar.gz')
    shutil.copy2(ckpt_tmp, dst + '.tmp')
    os.replace(dst + '.tmp', dst)
    print(f'DRIVE CHECKPOINT UPDATED: {dst} ({os.path.getsize(dst)/1048576:.2f} MiB in {time.time()-t0:.1f}s)', flush=True)
else:
    print('WARNING: Drive dir missing:', DRIVE, flush=True)

print('=== SYNC_BUILD_32 COMPLETE ===', flush=True)
