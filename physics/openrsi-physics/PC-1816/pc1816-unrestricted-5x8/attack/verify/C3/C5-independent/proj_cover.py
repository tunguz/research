"""Projective-only covers for the real analogue at G=I: LP and ILP over
(i) exact realizable projective masks, (ii) the conservative superset.
ILP checked with HiGHS and k=11 infeasibility re-checked with a SAT solver."""
import json, sys, time
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
import c5lib as L

def matrix(cfg, masks):
    A = np.zeros((cfg.nw, len(masks)))
    for j, mk in enumerate(masks):
        for w in range(cfg.nw):
            if (mk >> w) & 1:
                A[w, j] = 1
    return A

def lp_cover(cfg, masks):
    A = matrix(cfg, masks)
    r = linprog(np.ones(len(masks)), A_ub=-A, b_ub=-np.ones(cfg.nw), bounds=(0, None), method='highs')
    return r.fun, r

def ilp_cover(cfg, masks):
    A = matrix(cfg, masks)
    r = milp(np.ones(len(masks)), constraints=LinearConstraint(A, lb=np.ones(cfg.nw), ub=np.inf),
             integrality=np.ones(len(masks)), bounds=Bounds(0, 1), options={'time_limit': 300})
    sel = [j for j in range(len(masks)) if r.x[j] > 0.5]
    return len(sel), sel, r

def sat_cover_exists(cfg, masks, k):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    n = len(masks)
    cls = []
    for w in range(cfg.nw):
        cl = [j+1 for j in range(n) if (masks[j] >> w) & 1]
        if not cl:
            return False
        cls.append(cl)
    card = CardEnc.atmost(lits=list(range(1, n+1)), bound=k, top_id=n, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=cls + card.clauses) as s:
        return s.solve()

if __name__ == '__main__':
    cfg = L.Cfg(L.real_analogue())
    out = {}
    for tag, cons in (('exact', False), ('conservative', True)):
        pm = L.projective_masks(cfg, conservative=cons)
        mx = L.maximal_masks(pm)
        lp, _ = lp_cover(cfg, mx)
        k, sel, _ = ilp_cover(cfg, mx)
        # verify the cover exactly
        u = 0
        for j in sel:
            u |= mx[j]
        assert u == cfg.FULL
        t = time.time()
        sat_km1 = sat_cover_exists(cfg, mx, k-1)
        out[tag] = {'n_masks': len(pm), 'n_maximal': len(mx), 'max_size': max(map(L.popcount, pm)),
                    'lp': lp, 'ilp': k, 'sat_cover_with_k_minus_1': sat_km1, 'sat_time': round(time.time()-t, 1),
                    'ilp_sizes': sorted([L.popcount(mx[j]) for j in sel], reverse=True),
                    'ilp_cover': [[str(x) for x in pm[mx[j]]] for j in sel]}
        print(tag, {kk: vv for kk, vv in out[tag].items() if kk != 'ilp_cover'}, flush=True)
    json.dump(out, open('proj_cover_results.json', 'w'), indent=1)
