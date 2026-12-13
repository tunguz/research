#!/usr/bin/env python3
"""Replay the original catalogue with a higher recursion and lazy-delta budget.

This is a modified con-ron executable. The name of its --verified mode does
not imply that upstream's proof covers the modified constants. Build and
audit commands, from cfsg with Cargo on PATH, are

    python3 -B scripts/source-high-fuel2.py --out .lake/source/high-fuel2
    python3 -B scripts/source-high-fuel2.py --audit --out .lake/source/high-fuel2

The input, proof controls, pinned source revision and checks are the same as
in source-high-fuel.py. The separate defeq loop exhausted its original limit
on the long Tits hexadecimal array certificate.
"""
from pathlib import Path
import os
import runpy
import subprocess as sp
import sys


if __name__ == '__main__':
    first = runpy.run_path(str(Path(__file__).with_name('source-high-fuel.py')))
    first['OPTIONS'][:] = ['--verified', '--jobs=7', '--progress=1000']
    patches = first['PATCHES']
    path, old, _ = patches[1]
    patches[1] = (path, old, 'pub const STACK_BYTES: usize = 1 << 35;')
    patches.append(('crates/con-ron-core/src/kernel/core_k.rs',
                    'pub fn defeq_loop_fuel() -> u64 {\n    100000\n}',
                    'pub fn defeq_loop_fuel() -> u64 {\n    50000000\n}'))
    if not any(a == '--out' or a.startswith('--out=') for a in sys.argv):
        sys.argv.extend(['--out', str(first['ROOT'] / 'high-fuel2')])
    def checker(out, create):
        repo = out / 'con-ron'
        if create:
            sp.run(['git', 'clone', '--filter=blob:none', '--no-checkout', first['URL'], repo],
                   check=True)
            sp.run(['git', 'checkout', '--detach', first['PIN']], cwd=repo, check=True)

        def git(*args):
            return sp.check_output(['git', *args], cwd=repo)

        require = first['require']
        require(git('rev-parse', 'HEAD').decode().strip() == first['PIN'], 'wrong checkout')
        files = {}
        for name, old, new in patches:
            src = files.get(name) or git('show', f'HEAD:{name}').decode()
            require(src.count(old) == 1, 'unexpected source layout')
            files[name] = src.replace(old, new)
        for name, modified in files.items():
            if create:
                (repo / name).write_bytes(modified.encode())
            require((repo / name).read_bytes() == modified.encode(), 'wrong change in ' + name)
        modified = git('diff', '--name-only', 'HEAD').decode().splitlines()
        require(sorted(modified) == sorted(files), 'unexpected changed sources')
        if create:
            (out / 'high.patch').write_bytes(git('diff', 'HEAD'))
            env = dict(os.environ, CARGO_HOME=str(out / 'cargo-home'), CARGO_BUILD_JOBS='2',
                       CARGO_PROFILE_RELEASE_STRIP='none')
            sp.run(['cargo', 'build', '--release', '--locked'], cwd=repo, check=True, env=env)
        return repo / 'target/release/con-ron'

    first['main'].__globals__['checker'] = checker
    first['main']()
