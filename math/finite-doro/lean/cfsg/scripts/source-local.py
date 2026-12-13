#!/usr/bin/env python3
"""Prepare and, after upstream replay, check Doro in the isolated source tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys

from lean_setup import public_artifacts

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / '.lake/source'
UP = BASE / 'CFSG'
LOCAL = BASE / 'local'
LIB = LOCAL / 'lib/lean'
SCRIPTS = ROOT / 'scripts'
DEPS = runpy.run_path(str(SCRIPTS / 'source-deps.py'))


def copy(src, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.is_file() or src.read_bytes() != target.read_bytes():
        shutil.copyfile(src, target)


def link(p, dest):
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.is_symlink():
        p.symlink_to(dest, target_is_directory=True)
    if p.resolve() != dest.resolve():
        raise SystemExit(f'Invalid path: {p}')


def snapshot():
    link(LOCAL / '.lake/packages/cfsg', UP)
    for f in ['prepare-bridges.py', 'prepare-e6.py', 'Full.lean', 'ElabFull.lean', 'CheckCached.lean']:
        copy(SCRIPTS / f, LOCAL / 'scripts' / f)
    copy(ROOT / 'lean-toolchain', LOCAL / 'lean-toolchain')
    sp.run([sys.executable, '-B', 'scripts/prepare-bridges.py'], cwd=LOCAL, check=True)
    for src, ns in [(LOCAL / '.lake/generated', 'DoroBridge'), (ROOT.parent, 'DoroPilot'),
                    (ROOT, 'DoroIntegration')]:
        for f in (src / ns).rglob('*.lean'):
            copy(f, LOCAL / f.relative_to(src))
        if (src / (ns + '.lean')).exists():
            copy(src / (ns + '.lean'), LOCAL / (ns + '.lean'))
    paths = {'.'.join(f.relative_to(LOCAL).with_suffix('').parts): str(f)
             for f in sorted(LOCAL.glob('Doro*/**/*.lean'))}
    paths['DoroIntegration'] = str(LOCAL / 'DoroIntegration.lean')
    graph = DEPS['read_graph'](paths, 2)[0]
    todo = ['DoroIntegration']
    selected, external = {}, set()
    while todo:
        n = todo.pop()
        if n in selected:
            continue
        if n not in graph:
            external.add(n)
            continue
        selected[n] = [d for d in graph[n] if d in paths]
        todo.extend(graph[n])
    (LOCAL / 'external.txt').write_text(''.join(m + '\n' for m in sorted(external)))
    (LOCAL / 'modules.txt').write_text(''.join(m + '\n' for m in TopologicalSorter(selected).static_order()))
    hashes = {m: hashlib.sha256(Path(paths[m]).read_bytes()).hexdigest() for m in selected}
    (LOCAL / 'inputs.json').write_text(json.dumps(hashes, indent=2, sort_keys=True))
    print(f'{len(selected)} local modules, {len(external)} external entry points', flush=True)
    return selected


def build_library(graph, jobs, work, lib, env):
    lib.mkdir(exist_ok=True, parents=True)

    def build(name):
        rel = Path(name.replace('.', '/'))
        output = (lib / rel).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        sp.run(['lean', '-j2', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-o', output, rel.with_suffix('.lean')], env=env, cwd=work, check=True)
        return name

    sorter = TopologicalSorter(graph)
    sorter.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for n in pool.map(build, sorter.get_ready()):
                sorter.done(n)
                print('Source build', n, flush=True)


def pilot(jobs, wait):
    """Independently check the standalone implications as soon as mathlib is available."""
    import time
    runner = runpy.run_path(str(SCRIPTS / 'source-run.py'))
    runner['clean_env']()
    work = BASE / 'standalone'
    lib = work / 'lib/lean'
    work.mkdir(exist_ok=True, parents=True)
    copy(ROOT / 'lean-toolchain', work / 'lean-toolchain')
    names = [n for n in (LOCAL / 'modules.txt').read_text().splitlines()
             if n.startswith('DoroPilot.')]
    paths = {}
    for n in names:
        rel = Path(n.replace('.', '/') + '.lean')
        copy(ROOT.parent / rel, work / rel)
        paths[n] = str(work / rel)
    graph = DEPS['read_graph'](paths, 2)[0]
    external = {d for deps in graph.values() for d in deps if d not in paths}
    if 'Mathlib' not in external or any(d.split('.')[0] != 'Mathlib' for d in external):
        raise SystemExit(f'Unexpected standalone dependencies: {external}')
    graph = {n: [d for d in deps if d in paths] for n, deps in graph.items()}
    listing = work / 'modules.txt'
    listing.write_text(''.join(n + '\n' for n in TopologicalSorter(graph).static_order()))
    print(len(graph), 'standalone modules, mathlib only', flush=True)
    root = UP / '.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.trace'
    if wait and not root.exists():
        print('Waiting for the isolated mathlib build', flush=True)
        driver = json.loads((BASE / 'process.json').read_text())
        while not root.exists():
            if runner['identity'](driver['pid']) != driver['started']:
                raise SystemExit('Source driver exited before mathlib was ready')
            time.sleep(30)
    if not root.exists():
        raise SystemExit('Isolated mathlib build is incomplete')
    env = runner['paths']()
    excluded = {(UP / '.lake/build/lib/lean').resolve(),
                (UP / '.lake/packages/TauCeti/.lake/build/lib/lean').resolve()}
    env['LEAN_PATH'] = os.pathsep.join([str(lib)] + [
        p for p in env['LEAN_PATH'].split(os.pathsep) if Path(p).resolve() not in excluded])
    build_library(graph, jobs, work, lib, env)
    sp.run([sys.executable, '-B', SCRIPTS / 'source-replay.py', '--source-tree', BASE,
            '--modules', listing, '--log', work / 'replay.tsv',
            '--theorem', 'Doro.finiteDoro_of_Q0', '--theorem', 'Doro.finiteDoro_of_cfsg'],
           env=env, cwd=work, check=True)


def check(graph, jobs):
    env = dict(os.environ, LEAN_PATH=str(LIB) + os.pathsep + os.environ['LEAN_PATH'])
    build_library(graph, jobs, LOCAL, LIB, env)
    sp.run([sys.executable, '-B', SCRIPTS / 'source-replay.py', '--source-tree', BASE,
            '--modules', LOCAL / 'modules.txt', '--log', BASE / 'logs/local-replay.tsv',
            '--theorem', 'Doro.Imported.finiteDoro_of_catalogue'], env=env, cwd=LOCAL, check=True)
    # The previous two Lean checkers have fixed relative paths. Both are
    # resolved inside LOCAL and point exclusively to this run's new products.
    cfsg_lib = UP / '.lake/build/lib/lean'
    paths = LOCAL / '.lake/verification'
    link(paths / 'lib/lean', cfsg_lib)
    link(paths / 'rebuilt', cfsg_lib)
    setup = {'name': 'Full', 'isModule': True, 'importArts': dict(public_artifacts(cfsg_lib)),
             'dynlibs': [], 'plugins': [], 'options': {}}
    with (paths / 'Full.setup.json').open('w') as stream:
        json.dump(setup, stream, separators=(',', ':'))
    for script in ('CheckCached', 'ElabFull'):
        sp.run(['lean', '-j3', '--run', f'scripts/{script}.lean'], cwd=LOCAL, env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--finish', action='store_true')
    modes.add_argument('--pilot', action='store_true')
    parser.add_argument('--wait-for-mathlib', action='store_true')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.pilot:
        pilot(args.jobs, args.wait_for_mathlib)
    else:
        selected = snapshot()
        if args.finish:
            check(selected, args.jobs)
        else:
            # The main driver calls this preparation step before it opens
            # checks/support. Let an earlier support replay publish its
            # checkpoint first. The lock is released even if that job fails.
            lock = BASE / 'support-work/support.lock'
            if lock.exists():
                print('Joining the support worker before the first checkpoint', flush=True)
                with lock.open('r') as f:
                    fcntl.flock(f, fcntl.LOCK_SH)
