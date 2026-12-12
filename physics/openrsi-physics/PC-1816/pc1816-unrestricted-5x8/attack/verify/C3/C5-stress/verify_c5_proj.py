#!/usr/bin/env python3
"""C5 stress test, part P: independent EXACT (integer) enumeration of projective Bob
bases for the real analogue at the maximally entangled state, then LP / MILP covers.

Bob basis {b1,b2,b3} (complex allowed); excluded set = X(b1)&X(b2)&X(b3), where
X(b) = words with a letter orthogonal to b.  Up to domination every useful basis is
  (A) two orthogonal special lines s,t and cross(s,t);
  (B) a special line s, an Alice ray a (not parallel to s): b2 = s x a, b3 = s x b2;
  (C) an Alice ray a (itself a special line) with b2,b3 generic in a^perp:
      X(a) & contains(a);
  (D) no special vector: contains(a1)&contains(a2)&contains(a3) for three distinct
      rays (conservative: all triples kept, realizable or not).
All orthogonality tests are exact integer dot products.  The LP value is certified
exactly with rational primal and dual solutions; the MILP is solved by HiGHS.
Also includes the negative control for part W (the full 5-basis configuration must
NOT admit a W-empty certificate since G = I works).
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_c5_wcert import bases_S5, prim, dot, cross, certify   # noqa: E402

OUT = os.path.join(HERE, 'c5_proj.json')


def main():
    B = bases_S5()
    R = [a for b in B for a in b]
    m = 5
    words = list(itertools.product(range(3), repeat=m))
    nb = len(words)

    def X(v):
        return sum(1 << i for i, w in enumerate(words) if any(dot(v, B[x][w[x]]) == 0 for x in range(m)))

    def contains(a):
        return sum(1 << i for i, w in enumerate(words) if any(B[x][w[x]] == a for x in range(m)))

    lines = sorted({prim(cross(a, b)) for a, b in itertools.combinations(R, 2)})
    assert len(lines) == 69
    Xl = {s: X(s) for s in lines}
    masks = set()
    kinds = {}

    def add(mk, kind):
        if mk:
            masks.add(mk)
            kinds.setdefault(mk, kind)
    for s, t in itertools.combinations(lines, 2):
        if dot(s, t) == 0:
            add(Xl[s] & Xl[t] & X(prim(cross(s, t))), 'A')
    for s in lines:
        for a in R:
            c = cross(s, a)
            if not any(c):
                continue
            b2 = prim(c)
            b3 = prim(cross(s, b2))
            add(Xl[s] & X(b2) & X(b3), 'B')
    for a in R:
        add(X(a) & contains(a), 'C')
    cont = {a: contains(a) for a in R}
    for a1, a2, a3 in itertools.combinations(R, 3):
        add(cont[a1] & cont[a2] & cont[a3], 'D')
    # maximal masks
    ms = sorted(masks, key=lambda x: -bin(x).count('1'))
    maxm = []
    for mk in ms:
        if not any((mk | o) == o for o in maxm):
            maxm.append(mk)
    sizes = sorted((bin(x).count('1') for x in maxm), reverse=True)
    print('projective masks', len(masks), 'maximal', len(maxm), 'largest', sizes[:12], flush=True)
    # compare with the pipeline's conservative candidate masks
    try:
        FAM = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'families'))
        sys.path.insert(0, FAM)
        import fam_common as FC
        cfg = json.load(open(os.path.join(FAM, 'data', 'cfg_real_S5.json')))
        spec = [c for c in cfg if c['name'] == 'real3_0:S5'][0]['alice']
        al = FC.distinct_bases([[np.array([complex(*z) for z in v]) for v in Bb] for Bb in spec])
        C = FC.Config(al)
        # map pipeline word index -> my word index (same slot order and product order)
        ray_pipe = [prim(np.rint(np.real(v) * 3).astype(int)) for Bb in al for v in Bb]
        same_order = ray_pipe == [prim(a) for a in R]
        pm = FC.maximal_masks(list(C.candidate_masks(include_free=True)))
        print('pipeline ray order identical:', same_order, ' pipeline maximal masks:', len(pm),
              ' identical mask sets:', set(pm) == set(maxm), flush=True)
        pipe_cmp = {'same_ray_order': same_order, 'pipeline_maximal': len(pm), 'identical': set(pm) == set(maxm)}
    except Exception as e:
        pipe_cmp = {'error': repr(e)}
    A = np.zeros((nb, len(maxm)))
    for j, mk in enumerate(maxm):
        for i in range(nb):
            if (mk >> i) & 1:
                A[i, j] = 1
    res = linprog(np.ones(len(maxm)), A_ub=-A, b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    lp = res.fun
    xr = [Fr(float(v)).limit_denominator(1000) for v in res.x]
    y = -res.ineqlin.marginals
    yr = [max(Fr(float(v)).limit_denominator(1000), Fr(0)) for v in y]
    primal_ok = all(sum(xr[j] for j in range(len(maxm)) if (maxm[j] >> i) & 1) >= 1 for i in range(nb)) and all(v >= 0 for v in xr)
    dual_ok = all(sum(yr[i] for i in range(nb) if (mk >> i) & 1) <= 1 for mk in maxm)
    print('LP', lp, 'exact primal', sum(xr), primal_ok, 'exact dual', sum(yr), dual_ok, flush=True)
    # MILP
    res2 = milp(np.ones(len(maxm)), constraints=[LinearConstraint(A, lb=np.ones(nb), ub=np.inf)],
                integrality=np.ones(len(maxm)), bounds=Bounds(0, 1), options={'time_limit': 120})
    k = int(round(res2.fun)) if res2.x is not None else None
    # explicit infeasibility of k-1
    res3 = milp(np.zeros(len(maxm)), constraints=[LinearConstraint(A, lb=np.ones(nb), ub=np.inf),
                                                   LinearConstraint(np.ones((1, len(maxm))), lb=0, ub=(k - 1) if k else 11)],
                integrality=np.ones(len(maxm)), bounds=Bounds(0, 1), options={'time_limit': 120})
    print('MILP min projective cover', k, res2.message, '| with <=', (k - 1) if k else 11, 'masks:', res3.status, res3.message, flush=True)
    sol_kinds = [kinds[maxm[j]] for j in range(len(maxm)) if res2.x is not None and res2.x[j] > 0.5]
    print('MILP solution kinds', sol_kinds, flush=True)
    # negative control for the W certificates: the full configuration must fail
    neg = certify(B)
    print('negative control (full 5 bases, W contains I): certificate found =', neg['exact'], neg.get('sdp_status'), flush=True)
    json.dump({'n_masks': len(masks), 'n_maximal': len(maxm), 'largest': sizes[:12], 'pipeline_compare': pipe_cmp,
               'lp': lp, 'lp_exact_primal': str(sum(xr)), 'lp_primal_ok': primal_ok,
               'lp_exact_dual': str(sum(yr)), 'lp_dual_ok': dual_ok,
               'milp_min': k, 'milp_msg': res2.message, 'milp_k_minus_1_status': int(res3.status), 'milp_k_minus_1_msg': res3.message,
               'milp_solution_kinds': sol_kinds,
               'negative_control_full_config_certificate': neg},
              open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
