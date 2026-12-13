#!/usr/bin/env python3
"""Collect completed replay evidence, with distinct counts across overlapping runs."""
import argparse
from collections import Counter
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
RUN = runpy.run_path(str(HERE / "source-run.py"))
BASE = RUN['BASE']
LOG = RUN['LOG']
FIELDS = ['declarations', 'theorems', 'axiom_declarations', 'unsafe_or_partial', 'duplicate_theorems']


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def replay(log, *, relative=False):
    lines = log.read_text().splitlines()
    require(lines and lines[-1].startswith('SUCCESS\t'), f'No completed replay in {log}')
    plan = {line.split('\t')[1] for line in lines if line.startswith('PLAN\t')}
    versions = [line.split('\t')[1] for line in lines if line.startswith('VERSION\t')]
    require(len(versions) == 1, f'Missing Lean version in {log}')
    require(lines.count(f'SOURCE_TREE\t{BASE.resolve()}') == 1, f'Wrong build tree in {log}')
    origins = [line.split('\t')[1:] for line in lines if line.startswith('ORIGIN\t')]
    require(len(origins) == 1 and (relative or origins[0][0] == '0'), f'Unexpected external base in {log}')
    checked = {}
    for line in lines:
        if line.startswith('OK\t'):
            _, name, *counts = line.split('\t')
            require(name not in checked and len(counts) == 5, f'Bad record in {log}')
            checked[name] = [int(item) for item in counts]
    summary = dict(item.split('=') for item in lines[-1].split('\t')[1:])
    require(plan == checked.keys() and int(summary['modules']) == len(plan), f'Incomplete {log}')
    for i, key in enumerate(FIELDS):
        require(int(summary[key]) == sum(v[i] for v in checked.values()), f'Bad count for {key}')
    require(plan and lines.count(f'DONE\t{len(plan)}') == 1, f'Missing completion in {log}')
    return checked, dict(summary={k: int(v) for k, v in summary.items()}, lean=versions[0],
                         by_package=Counter(map(RUN['pkg'], checked)),
                         trusted_module_counts=origins[0][2:],
                         theorem_audits=[x.split('\t')[1:] for x in lines if x.startswith('AUDIT\t')],
                         log_sha256=RUN['digest'](log))


def exports():
    results = {}
    for src in sorted((BASE / 'exports').glob('*/audit.json')):
        audit = json.loads(src.read_text())
        if not audit.get('statement_verified'):
            continue
        require(set(audit['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}, str(src))
        accepted = {}
        for file in src.parent.glob('*.json'):
            result = json.loads(file.read_text())
            if result.get('exit') != 0 or result.get('sha256') != audit['sha256']:
                continue
            require(result['target'] == audit['target'], f'Unexpected replay target in {file}')
            accepted[file.stem] = {k: result[k] for k in ('seconds', 'options') if k in result}
        results[src.parent.name] = dict(audit=audit, successful_checks=accepted)
    return results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, default=BASE / 'evidence')
    ap.add_argument('--worker-used', type=Path, default=HERE / 'SourceReplay.lean',
                    help='Lean worker version used in the recorded source replays')
    ap.add_argument('logs', nargs='+', type=Path)
    args = ap.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    checked, receipts = {}, {}
    for log in args.logs:
        records, receipt = replay(log)
        receipts[log.resolve().relative_to(BASE).as_posix()] = receipt
        for n, counts in records.items():
            # Duplicate generated theorem names depend on the chosen replay order.
            require(n not in checked or checked[n][:4] == counts[:4], f'Inconsistent {n}')
            checked[n] = counts
    modules = sorted(checked)
    targets = ''.join(n + '\n' for n in modules)
    roots = {}
    for name in ('classification', 'sporadic', 'union'):
        full = set((BASE / 'all-deps' / f'{name}.txt').read_text().splitlines())
        package = {n for n in full if RUN['pkg'](n) == 'cfsg'}
        roots[name] = dict(replayed=len(full.intersection(modules)), required=len(full),
                           replayed_cfsg=len(package.intersection(modules)), required_cfsg=len(package))
    other = sorted(set(modules) - full)
    for line in (BASE / 'all-deps/imports.jsonl').open():
        name, deps = json.loads(line)
        if name in checked:
            require(all(d in checked for d in deps), f'Incomplete source closure at {name}')
    manifest = dict(as_of=datetime.now().astimezone().isoformat(timespec='seconds'),
                    source_tree=(BASE / 'checkout.ok').read_text().strip(),
                    outside_required_graph=other,
                    scripts={s: RUN['digest'](args.worker_used if s == 'SourceReplay.lean' else HERE / s)
                             for s in ['SourceReplay.lean', 'source-replay.py', 'source-deps.py']},
                    targets_sha256=sha256(targets.encode()).hexdigest(),
                    replayed_modules=len(modules), by_package=Counter(map(RUN['pkg'], modules)),
                    totals={k: sum(v[i] for v in checked.values()) for i, k in enumerate(FIELDS[:4])},
                    coverage=roots, source_replays=receipts, untrusted_export_inputs=exports())
    (args.out / 'targets.txt').write_text(targets)
    RUN['write'](args.out / 'results.json', manifest)
    print(manifest['totals'], manifest['coverage'])


if __name__ == '__main__':
    main()
