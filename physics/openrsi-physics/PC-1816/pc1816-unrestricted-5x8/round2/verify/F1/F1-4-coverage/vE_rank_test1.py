#!/usr/bin/env python3
"""F1-4 audit, job E:
(1) the 307 orbits excluded by the 'rank<3' shortcut in pool_wtest.py: slack distance
    from R(T) to W_A (same formulation as vB); report min t and any near-zero case.
(2) geometry-free LP/MILP for the cegar_test1 pool (pool_big600 + cols_I3, cols_d334,
    cols_seg0.3083, min size 100 -> 3041 columns) and the exact 1/19 certificate on it.
Numerical (Clarabel, HiGHS) except the certificate check.  Writes only here."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
from fractions import Fraction

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAND)
sys.path.insert(0, OUT)
from fl_common import Setup, NW, bits_to_bool, bool_to_bits, popcount  # noqa
from vB_wretest import slack_solve, word_planes  # noqa
from vA_repro import lp_milp  # noqa


def main():
    t0 = time.time()
    S = Setup(); sym = S.symmetries()
    rep = {}
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    wpl = [word_planes(S, w) for w in A]
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    recs = {}
    for l in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(l); recs[r['i']] = r
    rk = [i for i in range(len(sizes)) if recs[i].get('why') == 'rank<3']
    res = []
    for i in rk:
        T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
        st, t, G = slack_solve(S, S.elig(T), wpl)
        res.append({'i': i, 'size': int(sizes[i]), 'status': st, 't': t,
                    'eig': None if G is None else np.linalg.eigvalsh(G).tolist()})
    with open(os.path.join(OUT, 'vE_rank_slack.jsonl'), 'w') as f:
        for r in res:
            f.write(json.dumps(r) + '\n')
    ts = [r['t'] for r in res if r['t'] is not None]
    rep['rank_lt3'] = {'n': len(rk), 'n_solved': len(ts), 'min_t': min(ts) if ts else None,
                       'n_t_below_1e-5': sum(1 for x in ts if x < 1e-5),
                       'statuses': sorted(set(r['status'] for r in res))}
    print('rank<3', rep['rank_lt3'], '%.0fs' % (time.time() - t0), flush=True)
    # (2) cegar_test1 pool
    base = set()
    for p in [os.path.join(LAND, 'pool_big600.npz')] + [os.path.join(LAND, 'cols', c + '.npz') for c in ('cols_I3', 'cols_d334', 'cols_seg0.3083')]:
        for r in np.load(p)['packed']:
            b = np.unpackbits(r)[:NW].astype(bool)
            if b.sum() >= 100:
                base.add(bool_to_bits(b))
    cols = set()
    for T in base:
        for s in sym:
            cols.add(S.perm_mask(T, s['word_perm']))
    Tl = sorted(cols, key=lambda T: (-popcount(T), T))
    colbool = np.array([bits_to_bool(T) for T in Tl])
    lpv, y, mv, mdb, sel, msg = lp_milp(colbool)
    cert = json.load(open(os.path.join(OUT, 'vD_dual19_certificate.json')))
    wint = np.zeros(NW, dtype=np.int64)
    for w, k in cert['weights_num'].items():
        wint[int(w)] = k
    cs = colbool.astype(np.int64) @ wint
    rep['cegar_test1_pool'] = {'base': len(base), 'closed': len(Tl), 'lp': lpv, 'milp': mv, 'milp_dual_bound': mdb,
                               'cert19_max_column_weight': str(Fraction(int(cs.max()), 19)),
                               'cert19_valid_on_this_pool': bool(cs.max() <= 19)}
    print('test1', rep['cegar_test1_pool'], flush=True)
    rep['time_s'] = round(time.time() - t0, 1)
    json.dump(rep, open(os.path.join(OUT, 'vE_rank_test1.json'), 'w'), indent=1)
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
