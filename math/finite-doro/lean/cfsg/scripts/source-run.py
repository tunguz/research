#!/usr/bin/env python3
"""Run or resume source-only builds and kernel checks. See cfsg/SOURCE_REBUILD.md."""
import argparse
from collections import Counter
import fcntl
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import time

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent
BASE = ROOT / '.lake/source'
UP = BASE / 'CFSG'
LOG = BASE / 'logs'
CHECKS = BASE / 'checks'
DEPS = BASE / 'all-deps'
PY = [sys.executable, '-B']
NS = runpy.run_path(str(SCRIPTS / 'source-deps.py'))
OWNER = {lib: pkg for pkg, libs in NS['LIBRARIES'].items() for lib in libs}
ROOTS = [NS['SPORADIC'], NS['CLASSIFICATION'], 'Mathlib']


def say(*args):
    print(time.strftime('%Y-%m-%dT%H:%M:%S%z'), *args, flush=True)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        while buf := f.read(1 << 20):
            h.update(buf)
    return h.hexdigest()


def write(path, data):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(data, indent=2) + '\n')
    tmp.replace(path)


def call(cmd, log, cwd=ROOT, env=None):
    say('Running', *cmd[:4], '...', log.name)
    with log.open('w') as f:
        result = sp.run(cmd, cwd=cwd, stdout=f, stderr=sp.STDOUT, env=env)
    if result.returncode:
        raise SystemExit(f'Failed ({result.returncode}). See {log}')


def clean_env():
    for var in ('LAKE_CONFIG', 'LAKE_CACHE_SERVICE', 'LEAN_PATH', 'LEAN_SRC_PATH'):
        os.environ.pop(var, None)
    os.environ.update(LAKE_NO_CACHE='true', LAKE_ARTIFACT_CACHE='false',
                      LAKE_CACHE_DIR='', LAKE_SYSTEM_CACHE_DIR='', LEAN_ABORT_ON_PANIC='1',
                      MATHLIB_NO_CACHE_ON_UPDATE='1',
                      LEAN_NUM_THREADS=os.getenv('SOURCE_THREADS', '10'))


def paths():
    leanlib = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip()) / 'lib/lean'
    path = sp.check_output(['lake', '--no-cache', 'env', 'printenv', 'LEAN_PATH'],
                           text=True, cwd=UP).strip()
    allowed = {(UP / '.lake/build/lib/lean').resolve(), leanlib.resolve()}
    for pkg in json.loads((UP / 'lake-manifest.json').read_text())['packages']:
        allowed.add((UP / '.lake/packages' / pkg['name'] / '.lake/build/lib/lean').resolve())
    if {Path(p).resolve() for p in path.split(os.pathsep)} != allowed:
        raise SystemExit(f'Unexpected search path: {path}')
    (LOG / 'path').write_text(path + '\n')
    return dict(os.environ, LEAN_PATH=path)


def prepare():
    call(PY + [SCRIPTS / 'source-checkout.py', '--bootstrap'], LOG / 'mount.log')
    call(PY + [SCRIPTS / 'source-packages.py'], LOG / 'packages.log')
    initial = LOG / 'initial-oleans'
    if not initial.exists():
        if next((BASE / 'build').rglob('*.olean'), None):
            raise SystemExit('No source provenance for existing build products')
        initial.write_text('0\n0\n')
    if initial.read_text().split() != ['0', '0']:
        raise SystemExit('Expected an initially empty source build')
    check = ['--verify'] if (BASE / 'checkout.ok').exists() else []
    call(PY + [SCRIPTS / 'source-checkout.py', *check], LOG / 'verify-sources.log')
    call(PY + [SCRIPTS / 'source-local.py'], LOG / 'prepare-local.log')
    depcmd = PY + [SCRIPTS / 'source-deps.py']
    roots = ROOTS + (BASE / 'local/external.txt').read_text().splitlines()
    summary = DEPS / 'summary.json'
    if (not summary.exists() or not (BASE / 'deps/summary.json').exists()
            or set(json.loads(summary.read_text())['roots']) != set(roots)):
        call(depcmd + ['-o', DEPS, '--also-default', BASE / 'deps'] +
             [a for r in dict.fromkeys(roots) for a in ['--root', r]], LOG / 'all-census.log')
    return paths()


def pkg(name):
    return OWNER[name.split('.')[0]]


def partition(graph, size):
    # First the entire support library, then all TauCeti imports. Within
    # CFSG, prefer the outer bound, followed by the remaining Doro inputs.
    # SpinAgreement checks quickly against its normal module interfaces.
    # Giving the kernel all private definitions of its imports makes
    # conversion expand until the worker runs out of memory. Isolate it
    # and its dependents after their prerequisites have been replayed.
    spin = 'TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.SpinAgreement'
    tau, after = [], {}
    for n, imports in graph.items():
        if pkg(n) == 'TauCeti':
            if n == spin or any(dep in after for dep in imports):
                after[n] = None
            else:
                tau.append(n)
    groups = [('support', [n for n in graph if pkg(n) not in ('cfsg', 'TauCeti')]),
              ('TauCeti-core', tau), ('TauCeti-spin', list(after))]
    remaining = {n for n in graph if pkg(n) == 'cfsg'}
    for label, roots in [('sporadic', ROOTS[:1]),
                         ('local', (BASE / 'local/external.txt').read_text().splitlines()),
                         ('classification', ROOTS[1:2])]:
        members = set()
        todo = list(roots)
        while todo:
            n = todo.pop()
            if n in remaining and n not in members:
                members.add(n)
                todo.extend(graph[n])
        ordered = [n for n in graph if n in members]
        for i in range(0, len(ordered), size):
            groups.append((f'{label}-{i//size:04d}', ordered[i:i+size]))
        remaining -= members
    seen = set()
    for label, group in groups:
        for n in group:
            if n in seen or any(d not in seen for d in graph[n]):
                raise SystemExit(f'Broken topological order at {n}')
            seen.add(n)
    if seen != graph.keys():
        raise SystemExit('Partition missed required modules')
    return [(label, group) for label, group in groups if group]


def artifacts(names, modular):
    h = hashlib.sha256()
    for name in names:
        root = UP if pkg(name) == 'cfsg' else UP / '.lake/packages' / pkg(name)
        obj = root / '.lake/build/lib/lean' / (name.replace('.', '/') + '.olean')
        for ext in (['', '.server', '.private'] if name in modular else ['']):
            file = Path(str(obj) + ext)
            if not file.resolve().is_relative_to(BASE) or not file.is_file():
                return None
            h.update((name + ext + '\0' + digest(file)).encode())
    return h.hexdigest()


def parts(names, graph):
    # Only maximal selected targets need to be passed to Lake. Split long
    # argument lists for hosts with a small ARG_MAX.
    used = {d for n in names for d in graph[n]}
    batch, length = [], 0
    for n in names:
        if n in used:
            continue
        if length > 75000:
            yield batch
            batch, length = [], 0
        batch.append('+' + n + ':olean')
        length += len(n.encode()) + 9
    if batch:
        yield batch


def run_group(label, names, graph, modular, env, key, mode, *, directory=None):
    out = (CHECKS if directory is None else directory) / label
    out.mkdir(exist_ok=True, parents=True)
    listing = out / 'names.txt'
    listing.write_text(''.join(n + '\n' for n in names))
    key = hashlib.sha256((key + digest(listing)).encode()).hexdigest()
    stamp = out / 'replayed.json'
    log = out / 'replay.tsv'
    if stamp.exists() and log.exists():
        prev = json.loads(stamp.read_text())
        if (prev.get('key') == key and prev.get('log') == digest(log)
                and prev.get('objects') and prev['objects'] == artifacts(names, modular)):
            say(label, 'reused verified checkpoint', len(names))
            return prev['chain']
    if mode == 'audit':
        raise SystemExit(f'Missing or changed checkpoint: {label}')
    stamp.unlink(missing_ok=True)
    if shutil.disk_usage(BASE).free < 150 * 1024**3:
        raise SystemExit('Disk space below 150 GiB, paused before next build')
    say(label, 'source build', len(names), 'modules')
    for i, targets in enumerate(parts(names, graph)):
        call(['lake', '--no-cache', 'build', *targets], out / f'build-{i:03d}.log', UP)
    before = artifacts(names, modular)
    if not before:
        raise SystemExit(f'{label}: missing source product')
    cmd = PY + [SCRIPTS / 'source-replay.py', '--source-tree', BASE,
                '--modules', listing, '--log', log]
    if (label == 'TauCeti-spin' or pkg(names[0]) == 'cfsg') and all(n in modular for n in names):
        cmd.append('--public-base')
    call(cmd, out / 'replay.log', env=env)
    lines = log.read_text().splitlines()
    if label == 'support' and not any(line.startswith('ORIGIN\t0\t') for line in lines):
        raise SystemExit('Support replay depended on non-toolchain imports')
    if (not lines[-1].startswith('SUCCESS\t')
            or Counter(line.split('\t')[1] for line in lines if line.startswith('OK\t')) != Counter(names)):
        raise SystemExit(f'Incomplete replay: {label}')
    if before != artifacts(names, modular):
        raise SystemExit(f'Objects changed during replay: {label}')
    chain = hashlib.sha256((key + before).encode()).hexdigest()
    write(stamp, dict(key=key, objects=before, log=digest(log), chain=chain,
                      count=len(names), summary=lines[-1]))
    say(label, lines[-1])
    # Lake emits large argument files per invocation. Only prune setup
    # metadata from this completed source build, never proof artifacts.
    if pkg(names[0]) == 'cfsg':
        for n in names:
            (UP / '.lake/build/ir' / (n.replace('.', '/') + '.setup.json')).unlink(missing_ok=True)
    return chain


def identity(pid):
    proc = sp.run(['ps', '-p', str(pid), '-o', 'lstart='], text=True, stdout=sp.PIPE)
    return proc.stdout.strip() if proc.returncode == 0 else ''


def join(pids):
    # During the first run, parts of the build may already be active.
    # Wait only for those processes. Lake checks every target again below,
    # so an exited job never counts as evidence for a successful build.
    pending = {p: identity(p) for p in pids}
    while pending:
        say('Waiting for existing builds', sorted(pending))
        for _ in range(20):
            time.sleep(15)
            pending = {p: born for p, born in pending.items() if born and identity(p) == born}
            if not pending:
                return


def status():
    """Report live build counts and completed replay stamps without claiming an audit."""
    job = BASE / 'process.json'
    if job.exists():
        info = json.loads(job.read_text())
        active = identity(info['pid']) == info['started']
        print('Driver PID', info['pid'], 'running' if active else 'exited')
    for pkg_name in ('mathlib', 'TauCeti', 'cfsg'):
        p = UP if pkg_name == 'cfsg' else UP / '.lake/packages' / pkg_name
        print(pkg_name, sum(1 for _ in (p / '.lake/build/lib/lean').rglob('*.olean')), 'objects')
    if (BASE / 'checkout.ok').exists():
        print('Verified source tree', (BASE / 'checkout.ok').read_text().strip())
    elif (LOG / 'checkout.log').exists():
        print('Extracting:', (LOG / 'checkout.log').read_text().splitlines()[-1:])
    stamps = sorted(CHECKS.glob('*/replayed.json'))
    done = [json.loads(p.read_text()) for p in stamps]
    print(len(done), 'checkpoint records,', sum(s['count'] for s in done), 'recorded modules')
    closed = set()
    for path in sorted([*BASE.glob('snapshot*/replay.tsv'), *LOG.glob('*-replay.tsv'),
                        *BASE.glob('standalone/replay.tsv')]):
        lines = path.read_text().splitlines()
        label = path.relative_to(BASE)
        if lines and lines[-1].startswith('SUCCESS'):
            print(label, lines[-1])
            origins = [line for line in lines if line.startswith('ORIGIN\t')]
            if len(origins) == 1 and origins[0].startswith('ORIGIN\t0\t'):
                closed.update(row.split('\t')[1] for row in lines if row.startswith('OK\t'))
        else:
            print(label, 'partial replay,', sum(row.startswith('OK\t') for row in lines))
    if closed and (DEPS / 'union.txt').exists():
        required = set((DEPS / 'union.txt').read_text().splitlines())
        print('Standalone replays with only the toolchain as base cover',
              len(closed & required), 'of', len(required), 'required modules')
        scheduled = set()
        for stamp, info in zip(stamps, done):
            log = stamp.with_name('replay.tsv')
            if log.is_file() and info['log'] == digest(log):
                scheduled.update(row.split('\t')[1] for row in log.read_text().splitlines()
                                 if row.startswith('OK\t'))
        print('Distinct required modules in standalone and checkpoint logs',
              len((closed | scheduled) & required), 'of', len(required),
              '(use source-status.py --objects for the audited count)')
    support = BASE / 'support-work/support/replay.tsv'
    if support.exists() and not (CHECKS / 'support/replayed.json').exists():
        try:
            rows = support.read_text().splitlines()
        except FileNotFoundError:
            rows = []  # a completed group is moved into checks/ atomically
        if rows:
            print('Support replay in progress,', sum(r.startswith('OK\t') for r in rows),
                  'of', sum(r.startswith('PLAN\t') for r in rows), 'modules (overlaps early runs)')
    if (BASE / 'finished.json').exists():
        print('A final verification record exists. See', BASE / 'finished.json')
    for log in ['driver.log', 'Mathlib.log', 'early-build', 'early-tau.log', 'pilot.log']:
        path = LOG / log
        if path.exists():
            print(log, path.read_text(errors='replace').splitlines()[-1:])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--status', action='store_true', help='show live counts without changing the build')
    ap.add_argument('--after-pid', type=int, action='append', default=[],
                    help='wait for an already running source build (repeatable)')
    ap.add_argument('--chunk', type=int, default=2400)
    ap.add_argument('--plan', action='store_true', help='validate the partition without running builds')
    ap.add_argument('--audit', action='store_true', help='verify recorded checkpoints without building')
    ap.add_argument('--through', help='stop after this checkpoint, e.g. support')
    args = ap.parse_args()
    if args.status:
        return status()
    if args.chunk < 1:
        ap.error('expected a positive chunk size')
    os.chdir(ROOT)
    clean_env()
    LOG.mkdir(exist_ok=True, parents=True)
    if args.plan:
        graph = dict(json.loads(x) for x in (DEPS / 'imports.jsonl').read_text().splitlines())
        groups = partition(graph, args.chunk)
        say('Verified import order for', len(graph), 'modules in', len(groups), 'checkpoints')
        for name, names in groups:
            print(name, len(names), names[-1])
        return
    with (BASE / 'driver.lock').open('a+') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        write(BASE / 'process.json', dict(pid=os.getpid(), started=identity(os.getpid())))
        join(args.after_pid)
        if not args.audit:
            (BASE / 'finished.json').unlink(missing_ok=True)
        env = prepare() if not args.audit else paths()
        graph = dict(json.loads(x) for x in (DEPS / 'imports.jsonl').read_text().splitlines())
        modular = set((DEPS / 'modular.txt').read_text().splitlines())
        groups = partition(graph, args.chunk)
        if args.through and args.through not in dict(groups):
            ap.error('unknown checkpoint')
        say('Verified import order for', len(graph), 'modules in', len(groups), 'checkpoints')
        if args.audit:
            if (LOG / 'initial-oleans').read_text().split() != ['0', '0']:
                raise SystemExit('Missing empty-build evidence')
            call(PY + [SCRIPTS / 'source-checkout.py', '--verify'], LOG / 'audit-sources.log')
            call(PY + [SCRIPTS / 'source-packages.py'], LOG / 'audit-packages.log')
        key = ''.join(digest(p) for p in (BASE / 'checkout.ok', UP / 'lake-manifest.json',
                      UP / 'lean-toolchain', SCRIPTS / 'source-replay.py', SCRIPTS / 'SourceReplay.lean',
                      DEPS / 'imports.jsonl', DEPS / 'modular.txt'))
        for name, names in groups:
            key = run_group(name, names, graph, modular, env, key, 'audit' if args.audit else 'build')
            if name == args.through:
                return
        if not args.audit:
            call(PY + [SCRIPTS / 'source-local.py', '--finish'], LOG / 'final.log', env=env)
            write(BASE / 'finished.json', dict(upstream=key, local=digest(BASE / 'local/inputs.json'),
                  full=digest(SCRIPTS / 'Full.lean'), final=digest(LOG / 'final.log')))
            say('Full source verification passed')


if __name__ == '__main__':
    main()
