#!/usr/bin/env python3
"""Start the support checkpoint while an unrelated CFSG source build finishes.

Use only after the isolated mathlib build completes. The worker, inputs
and acceptance criteria are those of source-run.py. Work stays in a separate
directory until the replay and its hash audit both pass. A concurrent
driver that has already opened its own checkpoint takes precedence.
"""
import fcntl
import json
import os
from pathlib import Path
import runpy


def main():
    scripts = Path(__file__).resolve().parent
    run = runpy.run_path(str(scripts / 'source-run.py'))
    base, up, deps = run['BASE'], run['UP'], run['DEPS']
    work = base / 'support-work'
    dest = run['CHECKS'] / 'support'
    work.mkdir(exist_ok=True)
    os.chdir(run['ROOT'])
    os.environ['SOURCE_THREADS'] = '2'
    run['clean_env']()
    with (work / 'support.lock').open('a+') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if dest.exists():
            raise SystemExit('Support checkpoint already started')
        if ((run['LOG'] / 'initial-oleans').read_text().split() != ['0','0'] or
                not (up / '.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.trace').exists()):
            raise SystemExit('Expected an isolated mathlib build')
        run['call'](run['PY']+[scripts/'source-packages.py'], work/'revisions.log')
        env = run['paths']()
        graph = dict(json.loads(line) for line in (deps/'imports.jsonl').read_text().splitlines())
        modular = set((deps/'modular.txt').read_text().splitlines())
        label, names = run['partition'](graph, 2400)[0]
        if label != 'support' or any(run['pkg'](n) in ('TauCeti', 'cfsg') for n in names):
            raise SystemExit('Unexpected group')
        files = [base/'checkout.ok', up/'lake-manifest.json', up/'lean-toolchain',
                 scripts/'source-replay.py', scripts/'SourceReplay.lean',
                 deps/'imports.jsonl', deps/'modular.txt']

        def key():
            return ''.join(run['digest'](p) for p in files)

        group = run['run_group']
        result = group(label, names, graph, modular, env, key(), 'build', directory=work)
        if result != group(label, names, graph, modular, env, key(), 'audit', directory=work):
            raise SystemExit('Audit mismatch')
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            # An existing populated destination cannot be replaced by rename.
            (work / label).rename(dest)
            run['say']('Verified support checkpoint available to source driver', result)
        else:
            run['say']('Driver already started. Leaving independent result in', work)


if __name__ == '__main__':
    main()
