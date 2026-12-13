#!/usr/bin/env python3
"""Rebuild and run the pinned con-ron with larger recursion and stack budgets.

Requires Git and Cargo. The recorded run used rustc 1.100.1. No installed
toolchain file is modified. This is a modified executable in --verified mode.
The upstream theorem for the original checker does not automatically apply.

Run from cfsg after source-export.py catalogue and test-source-export.py.
Use --audit to verify an existing run, including its original export and logs.
"""
import argparse
from datetime import datetime
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import time

ROOT = Path(__file__).resolve().parents[1] / '.lake/source'
EXPORT = ROOT / 'exports/catalogue/export.ndjson'
CONTROLS = ROOT / 'exports/controls'
URL = 'https://github.com/leanprover/con-ron'
# GIT_TAG in Lean 4.36.0 src/CMakeLists.txt at 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
PIN = 'cb54c9a4e5f604a678b0230f96b8358b9fd73c82'
TARGET = 'Doro.Imported.finiteDoro_of_catalogue'
SIGNATURE = '08cf5489a06d08dc1105ee183a0428265f4406e97335ef9ab21f84ed8c56425a'
DEFINITIONS = '6376324efbc57cdcd5a58f6dfa9db3872df5f4c7c355cc7fdb33dd99bcd8c8c9'
OPTIONS = ['--verified', '--jobs=3', '--progress=1000']
PATCHES = [
    ('crates/con-ron-core/src/kernel/core_k.rs',
     'pub fn check_fuel() -> u64 {\n    100000\n}', 'pub fn check_fuel() -> u64 {\n    2000000\n}'),
    ('crates/con-ron/src/driver.rs',
     'pub const STACK_BYTES: usize = 1 << 30;', 'pub const STACK_BYTES: usize = 1 << 33;'),
]


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(p):
    h = sha256()
    with p.open('rb') as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def checker(out, create):
    repo = out / 'con-ron'
    if create:
        sp.run(['git', 'clone', '--filter=blob:none', '--no-checkout', URL, repo], check=True)
        sp.run(['git', 'checkout', '--detach', PIN], cwd=repo, check=True)

    def git(*args):
        return sp.check_output(['git', *args], cwd=repo)

    require(git('rev-parse', 'HEAD').decode().strip() == PIN, 'wrong checkout')
    for name, old, new in PATCHES:
        src = git('show', f'HEAD:{name}').decode()
        require(src.count(old) == 1, 'unexpected source layout')
        patched = src.replace(old, new).encode()
        if create:
            (repo / name).write_bytes(patched)
        require((repo / name).read_bytes() == patched, 'unexpected change in ' + name)
    modified = git('diff', '--name-only', 'HEAD').decode().splitlines()
    require(sorted(modified) == sorted(p[0] for p in PATCHES), 'unexpected changed sources')
    if create:
        (out / 'high.patch').write_bytes(git('diff', 'HEAD'))
        env = dict(os.environ, CARGO_HOME=str(out / 'cargo-home'), CARGO_BUILD_JOBS='3')
        sp.run(['cargo', 'build', '--release', '--locked'], cwd=repo, check=True, env=env)
    return repo / 'target/release/con-ron'


def record(out, binary, label, source, code, create):
    log = out / (label + '.log')
    if create:
        with log.open('xb') as f:
            p = sp.Popen([binary, *OPTIONS, source], stdout=f, stderr=sp.STDOUT, stdin=sp.DEVNULL)
            (out / (label + '.pid')).write_text(str(p.pid) + '\n')
            require(p.wait() == code, f'unexpected exit code {p.returncode}, see {log}')
    lines = log.read_text().splitlines()
    require(lines, f'empty checker log {log}')
    if not code:
        require(re.match(r'^con-ron: accepted [1-9]\d* declarations \(--verified\)$', lines[-1]),
                'missing acceptance')
        for phase in ('install', 'check'):
            require(any(re.match(rf'^con-ron: {phase} done: ([1-9]\d*)/\1\b', s) for s in lines),
                    'missing completed phase ' + phase)
    else:
        require('rejected: type mismatch in declaration [at thm Eq.symm' in lines[-1],
                'invalid-proof control failed')
    print(label, lines[-1], flush=True)
    return dict(exit=code, source_sha256=digest(source), log_sha256=digest(log), verdict=lines[-1])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, default=ROOT / 'high-fuel/reproduction',
                    help='new run directory, or completed directory with --audit')
    ap.add_argument('--audit', action='store_true')
    args = ap.parse_args()
    out = args.out.resolve()
    if not args.audit:
        out.mkdir(parents=True, exist_ok=False)
    summary = json.loads(EXPORT.with_name('audit.json').read_text())
    require(summary['target'] == TARGET and summary['statement_verified']
            and summary['statement_sha256'] == SIGNATURE and summary['doro_digest'] == DEFINITIONS
            and set(summary['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
            and summary['sha256'] == digest(EXPORT), 'export audit mismatch')
    binary = checker(out, not args.audit)
    info = dict(target=TARGET, sha256=summary['sha256'], pin=PIN, options=OPTIONS,
                executable_sha256=digest(binary), patch_sha256=digest(out / 'high.patch'))
    for label, name, code in [('positive', 'positive', 0), ('negative', 'invalid-proof', 1)]:
        info[label] = record(out, binary, label, CONTROLS / (name + '.ndjson'), code, not args.audit)
    if not args.audit:
        info['compiler'] = sp.check_output(['rustc', '-V'], text=True).strip()
        info['start'] = datetime.now().astimezone().isoformat()
        (out / 'inputs.json').write_text(json.dumps(info, indent=2) + '\n')
    started = time.monotonic()
    info.update(record(out, binary, 'catalogue', EXPORT, 0, not args.audit))
    require(info['source_sha256'] == info['sha256'] and info['executable_sha256'] == digest(binary),
            'file changed during check')
    receipt = out / 'receipt.json'
    if args.audit:
        result = json.loads(receipt.read_text())
        require(all(result[k] == v for k, v in info.items()), 'inconsistent receipt')
        print('Verified receipt', receipt)
    else:
        info['checker'] = 'con-ron high fuel (modified)'
        info['seconds'] = round(time.monotonic()-started, 2)
        receipt.write_text(json.dumps(info, indent=2) + '\n')


if __name__ == '__main__':
    main()
