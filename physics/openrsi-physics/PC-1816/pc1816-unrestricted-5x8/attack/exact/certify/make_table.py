#!/usr/bin/env python3
"""Summarise certificates/ into summary.json (totals plus one row per saved core).

usage: make_table.py  (run from this folder; reads the two saved core files)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax', 'results'))
FOLLOW = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'followup'))
SOURCES = [('P4', 4, os.path.join(NONMAX, 'cegar_P4B11_state.json')),
           ('P5', 5, os.path.join(NONMAX, 'cegar_B8_state.json'))]


def astra(P, path, coincident):
    cmd = [sys.executable, '-B', os.path.join(FOLLOW, 'check_metric_power_cores.py'), str(P), path]
    if coincident:
        cmd.append('--allow-coincident')
    out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
    return set(json.loads(out)['excluded_indices_zero_based'])


def main():
    summary = {}
    lines = []
    for tag, P, path in SOURCES:
        cores = json.load(open(path))['cores']
        a_dist = astra(P, path, False)
        a_coin = astra(P, path, True)
        rows = []
        counts = {'total': len(cores), 'certified': 0, 'combinatorial': 0, 'algebraic': 0,
                  'uses_distinct_rays': 0, 'astra_distinct': len(a_dist), 'astra_coincident': len(a_coin),
                  'by_settings': {}}
        lines.append(f'\n### {tag}: {os.path.basename(path)} ({len(cores)} cores)\n')
        lines.append('| core | settings | edges | certified | method | details | Astra (distinct / coincident) |')
        lines.append('|---:|---|---:|---|---|---|---|')
        for k, core in enumerate(cores):
            parts = sorted({u[0] for e in core for u in e})
            fn = os.path.join(HERE, 'certificates', f'{tag}_core{k:03d}.json')
            bs = counts['by_settings'].setdefault(len(parts), {'total': 0, 'certified': 0})
            bs['total'] += 1
            if os.path.exists(fn):
                c = json.load(open(fn))
                counts['certified'] += 1
                bs['certified'] += 1
                counts[c['method']] += 1
                dist = c['assumptions'].get('distinct_rays')
                counts['uses_distinct_rays'] += bool(dist)
                if c['method'] == 'algebraic':
                    det = (f"mode {c.get('mode', 'B')}, ref {c['reference']}, degree "
                           f"{c['positivstellensatz']['degree']}, {len(c['positivstellensatz']['terms'])} terms"
                           + (', phase-fixed' if c.get('phase_fix') else ''))
                else:
                    det = f"{len(c['facts'])} facts, {c['contradiction']['rule']}"
                cert = 'yes' + (' (distinct rays)' if dist else '')
                meth = c['method']
            else:
                cert, meth, det = 'no', '-', ''
            ast = f"{'yes' if k in a_dist else 'no'} / {'yes' if k in a_coin else 'no'}"
            lines.append(f'| {k} | {",".join(map(str, parts))} | {len(core)} | {cert} | {meth} | {det} | {ast} |')
            rows.append({'core': k, 'settings': parts, 'edges': len(core), 'certified': cert != 'no',
                         'method': meth, 'details': det, 'astra_distinct': k in a_dist,
                         'astra_coincident': k in a_coin})
        missed = sorted((a_dist | a_coin) - {r['core'] for r in rows if r['certified']})
        counts['astra_but_not_here'] = missed
        counts['rows'] = rows
        summary[tag] = counts
    with open(os.path.join(HERE, 'summary.json'), 'w') as f:
        json.dump(summary, f, indent=1)
    brief = {t: {k: v for k, v in s.items() if k != 'rows'} for t, s in summary.items()}
    print(json.dumps(brief, indent=1))
    if '--rows' in sys.argv:
        print('\n'.join(lines))


if __name__ == '__main__':
    main()
