"""Is the 'Bob restricted to the 22 library bases' limitation material?  (supplementary)

For every blocked Alice subset of size k (4 or 5), list the words that survive all 22 library
Bob bases ("library survivors") and ask whether ANY Bob POVM at Phi_3 could exclude them.

A Bob POVM excludes word w iff (after rank-one refinement) every effect lies in the union of the
planes P_x = {b : r_x^T b = 0}; i.e. iff  I = sum_x A_x  with A_x >= 0 supported on P_x.
  * exact rule E1: one distinct ray  -> impossible (all effects in one plane).
  * exact rule E2: two distinct rays -> possible iff r1, r2 Hermitian-orthogonal
    (A_1 n_2 = n_2, A_1 n_1 = 0 forces <n_1,n_2> = 0; conversely the basis
    {conj r1, conj r2, r1 x r2} works).
  * >= 3 distinct rays: SDP feasibility (cvxpy/Clarabel) -- NUMERICAL.
A subset with a survivor that no POVM can exclude is blocked for every Bob measurement
(Alice still restricted to the library, state Phi_3).  A subset all of whose survivors are
excludable by some POVM is one where the library restriction on Bob might matter.
Also: exact example of a library survivor excluded by a NON-library projective basis.
"""
from itertools import combinations, product
import json
import sys
import time

import numpy as np

from scope_exact import (build_library, bil, herm, iszero, canon, cross, conj, to_complex)


def sdp_excludable(vecs, cache):
    key = tuple(sorted(vecs))
    if key in cache:
        return cache[key]
    import cvxpy as cp
    mats, cons = [], []
    total = 0
    for r in key:
        n = np.conj(to_complex(RAYS[r]))  # Hermitian normal: n^dag b = r^T b
        n = n / np.linalg.norm(n)
        # orthonormal basis of n-perp
        u, s, vh = np.linalg.svd(n.reshape(1, 3))
        Q = vh.conj().T[:, 1:]
        M = cp.Variable((2, 2), hermitian=True)
        cons.append(M >> 0)
        total = total + Q @ M @ Q.conj().T
        mats.append(M)
    cons.append(total == np.eye(3))
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
        st = prob.status
    except Exception as e:  # pragma: no cover
        st = "error:" + str(e)[:60]
    res = (st == "optimal")
    cache[key] = (res, st)
    return cache[key]


def main(kmax, out):
    global RAYS
    t0 = time.time()
    rays, bases = build_library()
    RAYS = rays
    n, nb = len(rays), len(bases)
    Zb = [[iszero(bil(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    Hz = [[iszero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    orth = [sum(1 << s for s in range(n) if Zb[r][s]) for r in range(n)]
    bobm = [[orth[b] for b in B] for B in bases]

    def survives_all(word):
        wm = 0
        for r in word:
            wm |= 1 << r
        return all((wm & B[0]) == 0 or (wm & B[1]) == 0 or (wm & B[2]) == 0 for B in bobm)

    cache = {}
    report = {"note": "E1/E2 exact; >=3 distinct rays decided by SDP (numerical, Clarabel)"}
    example_nonlib = None
    rayset = set(rays)
    for k in range(1, kmax + 1):
        cnt = {"subsets": 0, "blocked": 0,
               "blocked_with_universal_survivor_exact": 0,       # E1 or E2-negative survivor
               "blocked_with_universal_survivor_sdp": 0,         # needs SDP infeasible
               "blocked_all_survivors_povm_excludable": 0,
               "sdp_status_counts": {}}
        examples_material = []
        for S in combinations(range(nb), k):
            cnt["subsets"] += 1
            surv = [w for w in product(*[bases[z] for z in S]) if survives_all(w)]
            if not surv:
                continue
            cnt["blocked"] += 1
            universal_exact = False
            universal_sdp = False
            for w in surv:
                d = sorted(set(w))
                if len(d) == 1 or (len(d) == 2 and not Hz[d[0]][d[1]]):
                    universal_exact = True
                    break
            if not universal_exact:
                for w in surv:
                    d = sorted(set(w))
                    if len(d) == 2:
                        # excludable (E2); record non-library basis example once
                        if example_nonlib is None:
                            r1, r2 = rays[d[0]], rays[d[1]]
                            m = canon(cross(r1, r2))
                            if m not in rayset:
                                b1 = canon(tuple(conj(c) for c in r1))
                                b2 = canon(tuple(conj(c) for c in r2))
                                # exact checks: orthonormal (Hermitian) basis and exclusion
                                assert iszero(herm(b1, b2)) and iszero(herm(b1, m)) and iszero(herm(b2, m))
                                assert all(any(iszero(bil(rays[r], b)) for r in w) for b in (b1, b2, m))
                                example_nonlib = {"alice_subset": list(S), "word": list(w),
                                                  "word_rays_float": [[str(z) for z in np.round(to_complex(rays[r]), 4)] for r in d],
                                                  "bob_basis_float": [[str(z) for z in np.round(to_complex(v) / np.linalg.norm(to_complex(v)), 4)] for v in (b1, b2, m)],
                                                  "third_vector_in_library": False}
                        continue
                    res, st = sdp_excludable(d, cache)
                    cnt["sdp_status_counts"][st] = cnt["sdp_status_counts"].get(st, 0) + 1
                    if not res:
                        universal_sdp = True
                        break
            if universal_exact:
                cnt["blocked_with_universal_survivor_exact"] += 1
            elif universal_sdp:
                cnt["blocked_with_universal_survivor_sdp"] += 1
            else:
                cnt["blocked_all_survivors_povm_excludable"] += 1
                if len(examples_material) < 5:
                    examples_material.append({"alice_subset": list(S), "n_survivors": len(surv),
                                              "distinct_ray_counts": sorted({len(set(w)) for w in surv})})
        cnt["examples_all_survivors_excludable"] = examples_material
        report["k=%d" % k] = cnt
        print(k, json.dumps(cnt), flush=True)
    report["example_survivor_excluded_by_nonlibrary_basis"] = example_nonlib
    report["sdp_cache_size"] = len(cache)
    report["seconds"] = round(time.time() - t0, 1)
    json.dump(report, open(out, "w"), indent=1)
    print(json.dumps(report["example_survivor_excluded_by_nonlibrary_basis"], indent=1))
    print("seconds", report["seconds"])


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
