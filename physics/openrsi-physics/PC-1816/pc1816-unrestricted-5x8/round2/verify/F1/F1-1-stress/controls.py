#!/usr/bin/env python3
"""Controls for the F1-1 stress check.
 1. Negative controls for dualcert: generator sets whose cone meets W_A (all generators,
    single-word eligibility sets, the I/3 integer cover columns) must NOT be certified.
 2. Exact weights of the I/3 integer-cover sets (closures of their generator sets) and a
    check that they cover all 2187 words; each must have weight <= 1 if the claim holds,
    and the bound is tight only if some excludable set reaches weight 1.
 3. lambda_min over W_A (is every G in W_A positive definite?)  and G33 range.
 4. Membership of I/3 in every word cone (I/3 in W)."""
import json, sys
import numpy as np
from fractions import Fraction
from indep import Conf, LAND
from dualcert import Dual, hv, vh, comp_map
import clarabel
from scipy import sparse


def main():
    C = Conf()
    mp, d = C.map_track_generators()
    Awords = [tuple(w) for w in d['W_A_words']]
    D = Dual(C, Awords)
    out = {}
    muF = {C.widx[tuple(r['word_(std,b0..b5)'])]: Fraction(r['weight']) for r in d['weights']}
    # 1. negative controls
    neg = []
    st, x, chk = D.solve(list(range(C.ng)))
    neg.append({'set': 'ALL', 's_min': float(chk['s']), 'certified': bool(chk['s_repaired'] < -1e-9)})
    for w in [0, 13, 100, 1093, 2186]:
        E = [g for g in range(C.ng) if C.hit[g, w]]
        st, x, chk = D.solve(E)
        neg.append({'set': 'elig(word %d)' % w, 's_min': float(chk['s']), 'certified': bool(chk['s_repaired'] < -1e-9)})
    cg = [json.loads(l) for l in open(LAND + '/cg_I3_final.jsonl')][0]
    cover = []
    covered = np.zeros(len(C.words), dtype=bool)
    for cols in cg['int_cols']:
        E = sorted(mp[g] for g in cols)
        st, x, chk = D.solve(E)
        T = np.ones(len(C.words), dtype=bool)
        for g in E:
            T &= C.hit[g]
        covered |= T
        wt = sum((muF.get(i, Fraction(0)) for i in np.nonzero(T)[0]), Fraction(0))
        # is I in cone(E)?  (min ||I - X||, X in cone(E)) via dual check of a 1-point set: use LP on lines only if no planes
        cover.append({'gens_track': cols, 'size': int(T.sum()), 'weight': str(wt), 's_min': float(chk['s']),
                      'certified_missing': bool(chk['s_repaired'] < -1e-9)})
        neg.append({'set': 'I3 cover column %s' % cols, 's_min': float(chk['s']), 'certified': bool(chk['s_repaired'] < -1e-9)})
    out['negative_controls'] = neg
    out['I3_integer_cover'] = {'columns': cover, 'covers_all_words': bool(covered.all())}
    print(json.dumps(out, indent=1), flush=True)
    # 3. lambda_min and G33 range over W_A (primal SDP with cvxpy+Clarabel)
    import cvxpy as cp
    G = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(G)) == 1]
    for w in Awords:
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(7)]
        acc = 0
        for x_, Y in enumerate(Ys):
            U = C.U[3 * x_ + w[x_]]
            acc = acc + U @ Y @ U.conj().T
        cons += [acc == G] + [Y >> 0 for Y in Ys]
    t = cp.Variable()
    p = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
    p.solve(solver=cp.CLARABEL)
    lmin = p.value
    p2 = cp.Problem(cp.Minimize(cp.lambda_max(G)), cons)
    p2.solve(solver=cp.CLARABEL)
    p3 = cp.Problem(cp.Maximize(cp.real(G[2, 2])), cons); p3.solve(solver=cp.CLARABEL)
    p4 = cp.Problem(cp.Minimize(cp.real(G[2, 2])), cons); p4.solve(solver=cp.CLARABEL)
    p5 = cp.Problem(cp.Maximize(cp.lambda_max(G) if False else cp.real(G[0, 0])), cons); p5.solve(solver=cp.CLARABEL)
    out['W_A'] = {'max_lambda_min': None, 'min over W_A of lambda_min (via max t s.t. G - tI >= 0 gives the LARGEST lambda_min)': lmin}
    # smallest lambda_min over W_A: lambda_min is concave, its minimum is at an extreme point; sample directions
    rng = np.random.default_rng(7)
    lmins = []
    Dv = cp.Parameter((3, 3), hermitian=True)
    pr = cp.Problem(cp.Minimize(cp.real(cp.trace(Dv @ G))), cons)
    for k in range(60):
        M = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Dv.value = (M + M.conj().T) / 2
        pr.solve(solver=cp.CLARABEL)
        Gv = G.value
        lmins.append(float(np.linalg.eigvalsh((Gv + Gv.conj().T) / 2)[0]))
    out['W_A'].update({'G33_max': p3.value, 'G33_min': p4.value, 'G11_max': p5.value,
                       'sampled_extreme_points': 60, 'min_lambda_min_over_samples': min(lmins),
                       'max_lambda_min_over_samples': max(lmins)})
    print(json.dumps(out['W_A'], indent=1), flush=True)
    json.dump(out, open('controls.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
