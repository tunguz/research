#!/usr/bin/env python3
"""Independent NUMERICAL re-check of the side finding of c1a_povm_probe.py, with my
own code and a different SDP formulation (residual minimisation, not feasibility):

For Alice 6-subset S at Phi_3, look for 9 words, one in each library group
{w : library clause of w = {y}} (y = 1..9), such that NO single Bob POVM (any
number of outcomes, any rank) excludes two of them.  Then every game with Alice = S
at Phi_3 needs >= 9 Bob settings, whatever Bob measures.

Bob rank-one element b is killed by word w iff alpha^T b = 0 for some ray alpha of w.
Joint exclusion of (w, w') needs I = sum_P Q_P + sum_l lam_l |l><l|, with planes
P = {b : alpha^T b = 0} for rays alpha common to both words and lines
l = {b : alpha^T b = alpha'^T b = 0}, alpha in w, alpha' in w', alpha != alpha'.
We minimise ||sum - I||_F (CVXPY/Clarabel); residual > THR => not co-excludable.
Usage: python -u -B c1a_povm_pairs.py OUT_JSON PER_GROUP SUBSET [SUBSET ...]
"""
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
import cvxpy as cp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import c1a_verify as V

THR = 1e-4


def null_bil(rows):
    M = np.array(rows)
    _, s, vh = np.linalg.svd(M)
    k = M.shape[0]
    return [vh[i].conj() for i in range(k, 3)]       # vectors b with M b = 0


def coexcl_residual(w1, w2, U):
    common = sorted(set(w1) & set(w2))
    planes = [np.array(null_bil([U[r]])).T for r in common]          # 3x2
    lines = []
    for r1 in w1:
        for r2 in w2:
            if r1 != r2:
                lines.append(null_bil([U[r1], U[r2]])[0])
    lam = cp.Variable(len(lines), nonneg=True) if lines else None
    Qs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = np.zeros((3, 3))
    if lines:
        expr = expr + sum(lam[i] * np.outer(l, l.conj()) for i, l in enumerate(lines))
    for Q, B in zip(Qs, planes):
        expr = expr + B @ Q @ B.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), [Q >> 0 for Q in Qs])
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value)


def main(out, per_group, subsets):
    rays, H, Bz, bases = V.build_library()
    lb = V.map_lib_check_indexing(rays, bases, str(HERE.parents[2] / 'povm' / 'verify' / 'lib_check_results.json'))
    U = [V.cvec(r) / np.linalg.norm(V.cvec(r)) for r in rays]       # measured vectors alpha
    al = V.allowed_table(lb, Bz)
    cyl, ALL = V.make_cyl(6)
    res = {}
    for s in subsets:
        t0 = time.time()
        S = [int(t) for t in s.split(',')]
        ex = V.excluded_sets(S, al, cyl, ALL, 22)
        cl = V.clauses_from(ex, 729)
        mins = V.minimal_clauses(cl)
        groups = {c: [] for c in mins}
        for w in range(729):
            if cl[w] in groups:
                a = [(w // 3 ** i) % 3 for i in range(6)]
                groups[cl[w]].append(tuple(lb[S[i]][a[i]] for i in range(6)))   # ray indices
        cand = {c: groups[c][:per_group] for c in groups}
        words = [(c, w) for c in cand for w in cand[c]]
        ok = {}
        nsdp = 0
        minres_noncoex = 1e9
        maxres_coex = 0.0
        for (c1, w1), (c2, w2) in itertools.combinations(words, 2):
            if c1 & c2:          # a library basis excludes both: co-excludable
                ok[(w1, w2)] = ok[(w2, w1)] = False
                continue
            r = coexcl_residual(w1, w2, U)
            nsdp += 1
            ok[(w1, w2)] = ok[(w2, w1)] = r > THR
            if r > THR:
                minres_noncoex = min(minres_noncoex, r)
            else:
                maxres_coex = max(maxres_coex, r)
        # 9 words, pairwise not co-excludable by any single Bob POVM (clique search)
        sol = None
        W = [w for _, w in words]

        def dfs(start, chosen):
            nonlocal sol
            if sol is not None:
                return
            if len(chosen) == 9:
                sol = list(chosen)
                return
            if len(chosen) + (len(W) - start) < 9:
                return
            for q in range(start, len(W)):
                w = W[q]
                if all(ok[(w, c)] for c in chosen):
                    dfs(q + 1, chosen + [w])
        dfs(0, [])
        groups = {bin(c): v for c, v in groups.items()}
        res[s] = {'minimal_clause_group_sizes': {k: len(v) for k, v in groups.items()}, 'per_group_used': per_group,
                  'n_sdp': nsdp, 'n_coexcludable_pairs': sum(1 for v in ok.values() if not v) // 2,
                  'min_residual_noncoexcludable': minres_noncoex,
                  'max_residual_coexcludable': maxres_coex,
                  'packing9_found': sol is not None,
                  'packing_words_rays': [list(map(int, w)) for w in sol] if sol else None,
                  'seconds': round(time.time() - t0, 1)}
        print(s, res[s], flush=True)
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3:])
