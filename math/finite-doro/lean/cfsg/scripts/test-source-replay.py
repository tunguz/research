#!/usr/bin/env python3
"""Exercise the kernel-replay safeguards using small, freshly compiled modules."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
WORKER = HERE / 'source-replay.py'


def test(directory):
    build = directory / 'build'
    sources = build / 'Fixture'
    sources.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    log = directory / 'check.tsv'

    def compile_module(name, body):
        path = sources / (name + '.lean')
        path.write_text('module\n' + body.strip() + '\n')
        subprocess.run(['lean', '-j1', f'--root={build}', '-o', path.with_suffix('.olean'), path],
                       cwd=HERE, env=env, check=True)

    def check(description, *args, targets=(), error=None, expected=''):
        if targets:
            targetfile = directory / 'selected.txt'
            targetfile.write_text(''.join('Fixture.' + n + '\n' for n in targets))
            selection = ['--modules', targetfile]
        else:
            selection = ['--root', sources]
        log.unlink(missing_ok=True)
        r = subprocess.run([sys.executable, '-B', WORKER, '--source-tree', build, '--log', log,
                            *selection, *args], cwd=HERE, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        data = log.read_text()
        success = data.splitlines()[-1].startswith('SUCCESS\t')
        if error is None:
            valid = r.returncode == 0 and success and expected in data
        else:
            valid = r.returncode != 0 and not success and error in r.stdout
        if not valid:
            raise RuntimeError(f'Failed {description}:\n{r.stdout}\n{data}')
        print(f'Passed {description}', flush=True)

    original = """
public section
def a : Nat := 42
theorem checkA : a = a := rfl
axiom untrusted : False
"""
    compile_module('A', original)
    compile_module('B', """
public import Fixture.A
public section
theorem checkB : a = a := checkA
theorem checkUntrusted : False := untrusted
""")
    check('private proof bodies and dependency traversal', '--theorem', 'checkB',
          expected='AUDIT\tcheckB\t')
    check('separate batches', '--batch-size', '1', expected='SUCCESS\tmodules=2')
    check('reject unexpected axiom', '--theorem', 'checkUntrusted',
          error='unexpected axiom untrusted')
    private = sources / 'B.olean.private'
    moved = directory / 'B.private'
    private.rename(moved)
    check('reject missing proof file', error='missing or inconsistent private data')
    private.symlink_to(moved)
    check('reject out-of-tree target', error='outside the source tree')
    compile_module('C', 'public import Fixture.B')
    check('reject out-of-tree dependency', targets=('C',), error='external artifact outside')
    private.unlink()
    moved.rename(private)
    check('reject reimported target', targets=('A', 'C'), error='external import includes replay target')
    compile_module('Secret', 'public def hiddenNumber : Nat := 17')
    compile_module('Interface', """
public import Fixture.A
import Fixture.B
public import Fixture.Secret
import all Fixture.Secret
public section
private theorem proofByUnfolding : hiddenNumber = 17 := rfl
theorem proofByReference : a = a := checkB
""")
    # B is an ordinary import. Its proof body is intentionally absent in
    # interface mode. The definition behind 'import all' must remain present.
    private.rename(moved)
    check('ordinary and import all interfaces', '--public-base', targets=('Interface',),
          expected='PUBLIC_BASE\t')
    moved.rename(private)
    secret = sources / 'Secret.olean.private'
    secret.rename(moved)
    check('require private data for import all', '--public-base', targets=('Interface',),
          error='Secret.olean.private')
    moved.rename(secret)
    # Force two independently compiled versions of a theorem into the same
    # replay. Its public interface in the external base has no proof.
    compile_module('DuplicateBase', """
public import Fixture.A
public theorem repeated : a = a := rfl
""")
    compile_module('ExternalUser', 'public import Fixture.DuplicateBase')
    duplicate = """
public import Fixture.A
public theorem repeated : a = a := checkA
"""
    targets = ('DuplicateBody', 'ExternalUser')
    compile_module('DuplicateBody', 'public theorem repeated : True := True.intro')
    check('reject conflicting duplicate type', '--public-base', targets=targets,
          error='incompatible interface for duplicate repeated')
    compile_module('DuplicateBody', duplicate)
    check('check proof matching an erased interface', '--public-base', targets=targets,
          expected='duplicate_theorems=1')
    # B still has the old proof term. Recompile only A with a different theorem type.
    compile_module('A', original.replace('checkA : a = a', 'checkA : (0 : Nat) = 0'))
    check('reject invalid duplicate body', '--public-base', targets=targets,
          error='invalid duplicate repeated')
    check('reject stale proof term', targets=('A', 'B'), error="declaration type mismatch, 'checkB'")
    check('reject stale target even with public base', '--public-base', targets=('B',),
          error="declaration type mismatch, 'checkB'")


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        test(Path(temp).resolve())
