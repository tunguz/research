#!/usr/bin/env python3
"""Snapshot the source build, excluding partial or dependency-incomplete modules."""
import argparse
from collections import Counter
from pathlib import Path
import json
import runpy
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE / 'source-run.py'))
BASE, UP, NS = runner['BASE'], runner['UP'], runner['NS']


def snapshot():
    found = {}
    for pkg, namespaces in NS['LIBRARIES'].items():
        directory = UP if pkg == 'cfsg' else UP / '.lake/packages' / pkg
        build = directory / '.lake/build/lib/lean'
        for f in build.rglob('*.olean'):
            path = f.relative_to(build)
            if path.parts[0].split('.')[0] not in namespaces:
                continue
            name = '.'.join(path.with_suffix('').parts)
            if (f.with_suffix('.trace').is_file() and
                    (directory / path.with_suffix('.lean')).is_file()):
                found[name] = (f, str(directory / path.with_suffix('.lean')))
    g, _, modular = NS['read_graph']({n: f for n, (_, f) in found.items()}, 2)
    closed = set()
    # A single pass over previously completed jobs may miss racing builds.
    # Only count entries for which the entire import chain was in this snapshot.
    pending = {}
    for n, deps in g.items():
        if n in modular and any(not Path(str(found[n][0]) + ext).exists()
                                for ext in ('.server', '.private')):
            continue
        pending[n] = deps
    while True:
        add = [n for n, deps in pending.items() if all(d in closed for d in deps)]
        if not add:
            break
        closed.update(add)
        for n in add:
            del pending[n]
    return sorted(closed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--out', type=Path, default=BASE / 'snapshot')
    args = parser.parse_args()
    runner['clean_env']()
    env = runner['paths']()
    names = snapshot()
    counts = Counter(runner['pkg'](n) for n in names)
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    listing = out / 'closed.txt'
    listing.write_text(''.join(n + '\n' for n in names))
    summary = {'total': len(names), 'by_package': dict(counts)}
    print(summary, flush=True)
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    if args.replay:
        log = out / 'replay.tsv'
        sp.run([sys.executable, '-B', HERE / 'source-replay.py', '--source-tree', BASE,
                '--modules', listing, '--log', log], check=True, env=env, cwd=UP)
        origins = [x for x in log.read_text().splitlines() if x.startswith('ORIGIN\t')]
        if len(origins) != 1 or origins[0].split('\t')[1] != '0':
            raise SystemExit('Replay used external artifacts beyond the toolchain')
        print('Complete replay with only the Lean installation as base.', flush=True)


if __name__ == '__main__':
    main()
