#!/usr/bin/env python3
"""Replay already source-built Lean modules in topological order.

Run in the *source build* environment, e.g. under lake env or with an
explicit LEAN_PATH. This never calls Lake, fetches a cache or builds a
missing target. Larger batches amortize import cost. A log is complete only
if the process exits successfully and the final line starts with SUCCESS.

--public-base reduces only the environment outside the selected batch. Its
external theorem interfaces may hide proofs. This is a relative check against
those interfaces. Only the targets' private terms are independently replayed.
Use the full mode on a dependency-closed selection for a direct axiom audit.
"""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import os
import subprocess
import sys
import tempfile

WORKER = Path(__file__).resolve().with_name('SourceReplay.lean')


def canonical(name):
    """Plain components as printed by Lean's Name.toString false."""
    name = name.replace('«', '').replace('»', '')
    if not all(name.split('.')) or any(c in name for c in '\n\t\r/'):
        raise ValueError(f'bad module name {name!r}')
    return name


def targets(args):
    requested = {}
    for listing in args.modules:
        for line in listing.read_text().splitlines():
            if line.strip() and not line.lstrip().startswith('#'):
                requested[canonical(line.strip())] = None
    for folder in args.root:
        folder = folder.resolve(strict=True)
        if not folder.is_dir():
            raise ValueError(f'expected a namespace directory, got {folder}')
        files = sorted(folder.rglob('*.olean'))
        sibling = folder.with_suffix('.olean')
        if sibling.exists():
            files.append(sibling)
        if not files:
            raise ValueError(f'no compiled targets under {folder}')
        for obj in files:
            n = canonical('.'.join(obj.relative_to(folder.parent).with_suffix('').parts))
            if requested.get(n) and requested[n] != obj:
                raise ValueError(f'two artifacts for {n}')
            requested[n] = obj.resolve(strict=True)
    if not requested:
        raise ValueError('no targets to replay')
    return requested


def worker(mode, names, tmp, checks=()):
    tmp.write_text(''.join(n + '\n' for n in names))
    cmd = ['lean', '-j1', '--run', str(WORKER), mode, str(tmp), *checks]
    with subprocess.Popen(cmd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as proc:
        try:
            tail = []
            for line in proc.stdout:
                line = line.rstrip('\n')
                if not line.startswith(('PLAN\t', 'OK\t', 'ALL\t', 'PUB\t')):
                    tail = [*tail[-11:], line]
                yield line
        except BaseException:
            proc.terminate()
            raise
        code = proc.wait()
        if code:
            detail = '\n'.join(tail)
            raise RuntimeError(f'{mode} worker exited with status {code}\n{detail}')


def plan(requested, tmp, log):
    graph = {}
    for line in worker('plan', requested, tmp):
        fields = line.split('\t')
        if fields[0] != 'PLAN' or len(fields) < 4:
            raise RuntimeError(f'unexpected planning output: {line}')
        _, name, file, kind, *imports = fields
        if name not in requested or name in graph:
            raise RuntimeError(f'unexpected planned module {name}')
        if requested[name] and requested[name] != Path(file):
            raise RuntimeError(f'{name} resolves to {file}, expected {requested[name]}')
        if kind not in ('regular', 'module') or any(n not in requested for n in imports):
            raise RuntimeError(f'invalid import data for {name}')
        graph[name] = [sys.intern(n) for n in imports]
        log.write(line + '\n')
    log.flush()
    if graph.keys() != requested.keys():
        raise RuntimeError('incomplete import graph')
    return list(TopologicalSorter(graph).static_order())


def interface_plan(batch, tmp, log):
    """Plan public data without keeping a second mapping during replay."""
    table = tmp.with_name('interfaces')
    count = Counter()
    complete = False
    with table.open('w') as stream:
        for line in worker('interfaces', batch, tmp):
            f = line.split('\t')
            if not complete and len(f) == 2 and f[0] in ('ALL', 'PUB'):
                count[f[0]] += 1
                print(line, file=stream)
            elif not complete and f == ['INTERFACES', str(sum(count.values()))]:
                complete = True
            else:
                raise RuntimeError(f'unexpected interface output: {line}')
    if not complete:
        raise RuntimeError('incomplete interface graph')
    print('PUBLIC_BASE', count['PUB'], count['ALL'], sep='\t', file=log, flush=True)
    print(f"External interfaces: {count['PUB']} ordinary, {count['ALL']} private", flush=True)
    return table


def run_batch(batch, checks, tmp, log, progress, source, public_base):
    n = 0
    done = False
    base = None
    audited = []
    origin = False
    mode, params = ('checked', [str(source), *checks]) if source else ('run', checks)
    if public_base:
        table = interface_plan(batch, tmp, log)
        mode, params = 'public-base', [str(table), str(source or '')]
    errors = []
    for line in worker(mode, batch, tmp, params):
        print(line, file=log, flush=True)
        f = line.split('\t')
        if done:
            raise RuntimeError(f'output after completion: {line}')
        if errors:
            errors.append(line)
            continue
        if f[0] == 'BASE' and len(f) == 2 and base is None:
            base = int(f[1])
            print(f'Trusted imports for this batch: {int(f[1])}', flush=True)
        elif f[0] == 'ORIGIN' and len(f) >= 3 and base is not None and source and not origin:
            if sum(int(c.split('=')[1]) for c in f[3:]) != base:
                raise RuntimeError(f'inconsistent import counts: {line}')
            origin = True
            print(f'Checked {f[1]} external source artifacts and {f[2]} toolchain artifacts',
                  *f[3:], flush=True)
        elif f[0] == 'OK' and len(f) == 7 and base is not None and n < len(batch) and f[1] == batch[n]:
            total, thms, axioms, skipped, dups = map(int, f[2:])
            if thms + axioms + skipped > total or dups > thms:
                raise RuntimeError(f'invalid counts: {line}')
            progress.update(modules=1, declarations=total, theorems=thms,
                            axiom_declarations=axioms, unsafe_or_partial=skipped,
                            duplicate_theorems=dups)
            n += 1
            if progress['modules'] % 100 == 0 or n == len(batch):
                print(f"Replayed {progress['modules']} modules through {f[1]}", flush=True)
        elif f[0] == 'AUDIT' and len(f) == 4 and n == len(batch):
            audited.append(f[1])
            print(line, flush=True)
        elif f == ['DONE', str(len(batch))] and n == len(batch) and audited == checks:
            done = True
        else:
            errors.append(line)
    if errors:
        raise RuntimeError('unexpected worker output: ' + '\n'.join(errors[:12]))
    if not done or (source and not origin):
        raise RuntimeError(f'incomplete replay after {n} modules')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--modules', action='append', type=Path, default=[],
                    help='target list, one dotted module name per line (repeatable)')
    ap.add_argument('--root', action='append', type=Path, default=[],
                    help='namespace directory, e.g. lib/lean/Mathlib (repeatable). '
                         'Require LEAN_PATH to resolve every selected file to this tree.')
    ap.add_argument('--log', type=Path, required=True, help='output TSV, overwritten')
    ap.add_argument('--source-tree', type=Path,
                    help='all replay targets must resolve under this directory. Trusted imports '
                         'must resolve under it or in this Lean installation.')
    ap.add_argument('--public-base', action='store_true',
                    help='for modular targets, replay their full private terms against trusted '
                         'external public interfaces, including full data for import all. '
                         'Cannot be used to audit transitive axioms.')
    ap.add_argument('--batch-size', type=int, default=0, help='modules per kernel process, 0 for all')
    ap.add_argument('--theorem', action='append', default=[],
                    help='follow real proof dependencies and reject nonstandard axioms '
                         '(repeatable, single batch only)')
    args = ap.parse_args()
    if args.public_base and args.theorem:
        ap.error('--theorem requires full proof bodies for the trusted imports')
    if args.batch_size < 0:
        ap.error('negative batch size')
    if args.source_tree:
        args.source_tree = args.source_tree.resolve(strict=True)
        if not args.source_tree.is_dir():
            ap.error('expected a source tree directory')
    requested = targets(args)
    size = args.batch_size or len(requested)
    if size < len(requested) and args.theorem:
        ap.error('theorem audits require a single batch')
    if args.log.resolve() in {file.resolve() for file in args.modules}:
        ap.error('the output log cannot be a target list')
    args.log.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as d, args.log.open('w') as log:
        tmp = Path(d) / 'targets'
        print('LEAN_PATH', os.getenv('LEAN_PATH', ''), sep='\t', file=log)
        print('VERSION', subprocess.check_output(['lean', '--version'], text=True).strip(),
              sep='\t', file=log)
        if args.source_tree:
            print('SOURCE_TREE', args.source_tree, sep='\t', file=log)
        order = plan(requested, tmp, log)
        print(f'Planned {len(order)} modules, log {args.log}', flush=True)
        progress = Counter()
        for start in range(0, len(order), size):
            batch = order[start:start + size]
            print(f'Checking {start+1}–{start+len(batch)} of {len(order)}', flush=True)
            run_batch(batch, args.theorem, tmp, log, progress, args.source_tree, args.public_base)
        if progress['modules'] != len(order):
            raise RuntimeError('incomplete module coverage')
        summary = 'SUCCESS\t' + '\t'.join(f'{k}={v}' for k, v in progress.items())
        print(summary, file=log, flush=True)
        print(summary)


if __name__ == '__main__':
    try:
        main()
    except (RuntimeError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
