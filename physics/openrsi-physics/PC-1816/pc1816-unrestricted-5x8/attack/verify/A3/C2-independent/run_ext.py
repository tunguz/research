#!/usr/bin/env python3
"""Probe with the extended (ROOT + VAND) sound closure: do any 'numerical' cores, or any exact
cores in coincident-ray mode, acquire a metric-power proof?  Writes results/run_ext.json and
results/proofs_ext.json (proofs re-checked by proof_check.check_proof(..., ext=True)).

Usage: python -B run_ext.py [L]
"""
import collections
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from mp_engine_ext import ClosureExt  # noqa: E402
from proof_check import check_proof  # noqa: E402

STATE = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/results/state.json'))
PRELOAD = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/preload_cores.json'))


def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    st = json.load(open(STATE))
    pre = json.load(open(PRELOAD))['cores']
    rows, proofs = [], []
    t = time.time()
    items = []
    for i, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
        if info['kind'] == 'exact':
            items.append(('new%d_exact' % i, C, [False]))
        else:
            items.append(('new%d_numerical' % i, C, [True, False]))
    for j, c in enumerate(pre):
        items.append(('pre%d_%s%d_%s' % (j, c['source'], c['index'], c['kind']), c['edges'],
                      [False] if c['exact'] else [True, False]))
    for label, C, modes in items:
        row = {'label': label}
        for distinct in modes:
            E = ClosureExt(5, C, L, distinct)
            c = E.run()
            key = 'ext_L%d_%s' % (L, 'dist' if distinct else 'coinc')
            row[key] = c is not None
            if c is not None:
                pf = E.proof()
                ok, msg = check_proof(C, distinct, pf, 5, ext=True)
                row[key + '_proof_ok'] = ok
                row[key + '_rules'] = dict(collections.Counter(s['rule'] for s in pf['steps']))
                proofs.append({'label': label, 'edges': C, 'distinct': distinct, 'L': L, 'nsettings': 5,
                               'ext': True, 'proof': pf})
        rows.append(row)
    summ = collections.Counter()
    for r in rows:
        kind = 'new_numerical' if r['label'].endswith('numerical') and r['label'].startswith('new') else \
            'new_exact' if r['label'].startswith('new') else \
            'pre_numerical' if r['label'].endswith('numerical') else 'pre_exact'
        for k, v in r.items():
            if k.startswith('ext_') and isinstance(v, bool) and not k.endswith('_ok'):
                summ[kind + ':' + k] += v
            if k.endswith('_proof_ok'):
                summ[kind + ':' + k] += v
    out = {'L': L, 'summary': dict(summ), 'elapsed_s': time.time() - t,
           'certified_numerical': [r['label'] for r in rows if 'numerical' in r['label']
                                   and (r.get('ext_L%d_dist' % L) or r.get('ext_L%d_coinc' % L))],
           'rows': rows}
    json.dump(out, open(os.path.join(HERE, 'results', 'run_ext_L%d.json' % L), 'w'), indent=0)
    json.dump({'proofs': proofs}, open(os.path.join(HERE, 'results', 'proofs_ext_L%d.json' % L), 'w'))
    print(json.dumps({k: out[k] for k in ('L', 'summary', 'elapsed_s', 'certified_numerical')}, indent=1))


if __name__ == '__main__':
    main()
