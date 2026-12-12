#!/usr/bin/env python3
"""C4-stress: for a core with a zero on the excluded triangle edge, measure the least residual
at forced triangle slack delta (state restricted to s2 + s3 >= 1 + delta) for delta = 1e-2..1e-7,
starting from the edge zero and from random starts.  A power-law decay to 0 as delta -> 0 means
the zero set touches the region only on the excluded edge.
Usage: python -B slack_scan.py CORE_INDEX"""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa


def main():
    k = int(sys.argv[1])
    st = json.load(open(os.path.join(IR.TR, 'results/coincident_state.json')))
    ce, P = IR.compress(st['cores'][k])
    pb0 = IR.Prob(ce, P)
    rng = np.random.default_rng(31 + k)
    T0 = time.time()
    zero = None
    tries = 0
    while zero is None and tries < 120 and time.time() - T0 < 150:
        tries += 1
        z0 = np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, size=2)])
        c, x, inf = IR.lm(pb0, z0, 4000)
        if c < 1e-20:
            zero = (c, x, inf)
    out = {'core_index': k, 'tries_to_edge_zero': tries, 'scan': []}
    if zero is None:
        print('no edge zero found'); json.dump(out, open(os.path.join(HERE, f'slack_scan_{k}.json'), 'w'), indent=1); return
    out['edge_zero'] = {'cost': zero[0], 'info': zero[2]}
    print('edge zero', zero[0], zero[2], flush=True)
    for delta in (1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 1e-6, 1e-7):
        pbd = IR.Prob(ce, P, delta=delta)
        z = zero[1].copy()
        lo = max(zero[2]['s3'], 1 - zero[2]['s3'] + delta)
        z[18 * P], z[18 * P + 1] = pbd.params_from_state(min(1.0, lo + 1e-15), zero[2]['s3'])
        c1, x1, i1 = IR.lm(pbd, z, 20000)
        best = (c1, i1)
        for _ in range(6):
            z0 = np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, size=2)])
            c2, x2, i2 = IR.lm(pbd, z0, 6000)
            if c2 < best[0]:
                best = (c2, i2)
        rec = {'delta': delta, 'from_edge_zero': c1, 'best': best[0], 'best_state': [best[1]['s2'], best[1]['s3']],
               'best_slack': best[1]['triangle_slack']}
        out['scan'].append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(out, open(os.path.join(HERE, f'slack_scan_{k}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
