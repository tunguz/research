#!/usr/bin/env python3
"""Verifier F1-2, part 5: re-check the track's integer covers (stored as generator lists E;
excluded set T = closure(E)) at selected points with the independent model:
union of T = all words, and each T feasible at G (own dual separation over elig(T), own primal fit).
Generator index convention assumed: lines in first-occurrence order of perp over slot pairs
(same as our construction), then 21 planes in slot order; checked via closure sizes."""
import os, sys, json, time
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json

OUT = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def closure(m, E):
    T = np.ones(m.NW, bool)
    nl = len(m.lines)
    for g in E:
        if g < nl:
            T &= m.hit[g]
        else:
            T &= m.M[:, g - nl]
    return T


def main():
    m = Model()
    want = sys.argv[1].split(',')
    files = sys.argv[2:]
    out = {}
    for f in files:
        for line in open(os.path.join(LAND, f)):
            r = json.loads(line)
            lab = r['label']
            if lab not in want or lab in out or r.get('int_cols') is None:
                continue
            G = G_from_json(r['G']) if isinstance(r['G'], list) else None
            t0 = time.time()
            cov = np.zeros(m.NW, bool)
            sizes = []
            worst_dual = 0.0
            worst_resid = 0.0
            ncert_inf = 0
            for E in r['int_cols']:
                T = closure(m, E)
                sizes.append(int(T.sum()))
                cov |= T
                idx = np.nonzero(T)[0]
                lines, slots = m.elig_set(idx)
                val, z = m.separate(G, lines, slots)
                worst_dual = min(worst_dual, val)
                if val < -1e-7:
                    c = m.certify_infeasible(G, lines, slots, z)
                    if c is not None and c < -1e-7:
                        ncert_inf += 1
                worst_resid = max(worst_resid, m.set_feasible_primal(G, idx))
            out[lab] = {'n_sets': len(r['int_cols']), 'sizes_sorted': sorted(sizes, reverse=True),
                        'track_int_sizes': r.get('int_sizes'),
                        'sizes_match': sorted(sizes, reverse=True) == sorted(r.get('int_sizes', []), reverse=True),
                        'covers_all': bool(cov.all()), 'n_uncovered': int((~cov).sum()),
                        'worst_dual_value': float(worst_dual), 'n_sets_certified_infeasible': ncert_inf,
                        'worst_primal_residual': float(worst_resid), 'time_s': time.time() - t0}
            print(lab, out[lab], flush=True)
    json.dump(out, open(OUT + '/check_covers_%s.json' % sys.argv[1].replace(',', '_')[:60], 'w'), indent=1)


if __name__ == '__main__':
    main()
