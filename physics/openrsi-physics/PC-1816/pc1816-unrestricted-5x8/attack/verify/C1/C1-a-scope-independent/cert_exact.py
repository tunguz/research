"""Exact upgrade of materiality_probe.py for small Alice sets (supplementary).

For each Alice subset (k <= KMAX) look for a library survivor that NO Bob POVM at Phi_3 can
exclude, with an EXACT proof:
  E1  one distinct ray;
  E2  two distinct rays that are not Hermitian-orthogonal;
  E3  a Hermitian H with entries in Q(sqrt-3), tr H < 0, and B_x^dag H B_x >= 0 (2x2, checked by
      exact diagonal and determinant) for an exact basis B_x of every plane
      P_x = {b : r_x^T b = 0}.  Then tr(H) = sum_x tr(H A_x) >= 0 for any decomposition
      I = sum A_x (A_x >= 0 on P_x) -- contradiction, so no POVM excludes the word.
H is found by an SDP (maximize margin), rounded to Q(sqrt-3), and then verified exactly; the SDP
is only a search heuristic.  Subsets with no exactly-certified universal survivor are listed.
Also: exact examples of library survivors excluded by a NON-library orthonormal basis.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json
import sys
import time

import numpy as np

from scope_exact import (build_library, bil, herm, iszero, canon, cross, conj, mul, add, sub,
                         to_complex, Z0)

S3 = 3 ** 0.5


def plane_basis(r):
    e = [((F(1), F(0)), Z0, Z0), (Z0, (F(1), F(0)), Z0), (Z0, Z0, (F(1), F(0)))]
    cand = [cross(r, ei) for ei in e]
    cand = [c for c in cand if not all(iszero(x) for x in c)]
    for i in range(len(cand)):
        for j in range(i + 1, len(cand)):
            if not all(iszero(x) for x in cross(cand[i], cand[j])):
                for v in (cand[i], cand[j]):
                    assert iszero(bil(r, v))
                return cand[i], cand[j]
    raise RuntimeError


def herm_form(H, u, v):
    """u^dag H v, exact."""
    t = Z0
    for i in range(3):
        for j in range(3):
            t = add(t, mul(mul(conj(u[i]), H[i][j]), v[j]))
    return t


def to_q3(z, den):
    p = F(z.real).limit_denominator(den)
    q = F(z.imag / S3).limit_denominator(den)
    return (p, q)


def exact_check(H, planes):
    tr = add(add(H[0][0], H[1][1]), H[2][2])
    assert tr[1] == 0
    if not tr[0] < 0:
        return False
    for (u, v) in planes:
        a = herm_form(H, u, u)
        d = herm_form(H, v, v)
        b = herm_form(H, u, v)
        assert a[1] == 0 and d[1] == 0
        det = a[0] * d[0] - (b[0] * b[0] + 3 * b[1] * b[1])
        if a[0] < 0 or d[0] < 0 or det < 0:
            return False
    return True


def certificate(rays_idx, RAYS, cache):
    key = tuple(sorted(rays_idx))
    if key in cache:
        return cache[key]
    import cvxpy as cp
    planes = [plane_basis(RAYS[r]) for r in key]
    H = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [cp.real(cp.trace(H)) == -1, cp.abs(H) <= 20]
    for (u, v) in planes:
        B = np.stack([to_complex(u), to_complex(v)], axis=1)
        B = B / np.linalg.norm(B, axis=0)
        cons.append(B.conj().T @ H @ B - t * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(t), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        cache[key] = (False, "solver_error", None)
        return cache[key]
    if prob.status not in ("optimal", "optimal_inaccurate") or t.value is None or t.value < 1e-7:
        cache[key] = (False, "no_strict_margin(t=%s,%s)" % (None if t.value is None else float(t.value), prob.status), None)
        return cache[key]
    Hn = H.value
    for den in (10 ** 4, 10 ** 6, 10 ** 9):
        Hq = [[to_q3(Hn[i][j], den) for j in range(3)] for i in range(3)]
        # enforce exact Hermiticity
        for i in range(3):
            Hq[i][i] = (Hq[i][i][0], F(0))
            for j in range(i + 1, 3):
                Hq[j][i] = conj(Hq[i][j])
        if exact_check(Hq, planes):
            cache[key] = (True, "exact_certificate", [[[str(x[0]), str(x[1])] for x in row] for row in Hq])
            return cache[key]
    cache[key] = (False, "rounding_failed(t=%.2e)" % t.value, None)
    return cache[key]


def main(kmax, out):
    t0 = time.time()
    rays, bases = build_library()
    n, nb = len(rays), len(bases)
    Zb = [[iszero(bil(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    Hz = [[iszero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    orth = [sum(1 << s for s in range(n) if Zb[r][s]) for r in range(n)]
    bobm = [[orth[b] for b in B] for B in bases]
    rayset = set(rays)

    def survives_all(word):
        wm = 0
        for r in word:
            wm |= 1 << r
        return all((wm & B[0]) == 0 or (wm & B[1]) == 0 or (wm & B[2]) == 0 for B in bobm)

    # ---- exact examples: two-ray library survivors excluded by a non-library basis ----
    examples = []
    for i, j in combinations(range(n), 2):
        if not Hz[i][j]:
            continue
        if any(i in B and j in B for B in bases):
            continue
        # word (i, j) for some pair of DIFFERENT Alice library bases containing i and j
        Bi = [z for z, B in enumerate(bases) if i in B]
        Bj = [z for z, B in enumerate(bases) if j in B]
        pairs = [(a, b) for a in Bi for b in Bj if a != b]
        if not pairs or not survives_all((i, j)):
            continue
        b1 = canon(tuple(conj(c) for c in rays[i]))
        b2 = canon(tuple(conj(c) for c in rays[j]))
        b3 = canon(cross(rays[i], rays[j]))
        assert iszero(herm(b1, b2)) and iszero(herm(b1, b3)) and iszero(herm(b2, b3))
        assert all(iszero(bil(rays[i], b)) or iszero(bil(rays[j], b)) for b in (b1, b2, b3))
        assert b3 not in rayset  # otherwise it would be a library basis excluding the word
        examples.append({"rays": [i, j], "alice_bases": list(pairs[0]),
                         "rays_float": [[str(z) for z in np.round(to_complex(rays[r]), 4)] for r in (i, j)],
                         "nonlibrary_third_vector": [str(z) for z in np.round(to_complex(b3) / np.linalg.norm(to_complex(b3)), 4)]})
    report = {"two_ray_survivors_excluded_by_nonlibrary_basis": len(examples),
              "examples": examples[:3]}
    print("two-ray examples:", len(examples), flush=True)

    cache = {}
    for k in range(1, kmax + 1):
        row = {"subsets": 0, "blocked": 0, "exact_universal": 0, "by_rule": {"E1": 0, "E2": 0, "E3": 0},
               "no_exact_universal": []}
        for S in combinations(range(nb), k):
            row["subsets"] += 1
            surv = [w for w in product(*[bases[z] for z in S]) if survives_all(w)]
            if not surv:
                continue
            row["blocked"] += 1
            done = None
            for w in surv:
                d = sorted(set(w))
                if len(d) == 1:
                    done = "E1"
                    break
                if len(d) == 2 and not Hz[d[0]][d[1]]:
                    done = "E2"
                    break
            if done is None:
                sets = sorted({tuple(sorted(set(w))) for w in surv if len(set(w)) >= 3}, key=len)
                for d in sets:
                    ok, why, Hq = certificate(d, rays, cache)
                    if ok:
                        done = "E3"
                        break
            if done:
                row["exact_universal"] += 1
                row["by_rule"][done] += 1
            else:
                row["no_exact_universal"].append(list(S))
        report["k=%d" % k] = row
        print(k, json.dumps({kk: (v if kk != "no_exact_universal" else v[:10]) for kk, v in row.items()}), flush=True)
        json.dump(report, open(out, "w"), indent=1)
    fails = {}
    for key, (ok, why, _) in cache.items():
        if not ok:
            fails[why.split("(")[0]] = fails.get(why.split("(")[0], 0) + 1
    report["certificate_cache"] = {"sets": len(cache), "certified": sum(1 for v in cache.values() if v[0]),
                                   "failures_by_reason": fails}
    report["sample_certificates"] = [{"rays": list(k_), "H_as_(p,q)_meaning_p+q*sqrt(-3)": v[2]}
                                     for k_, v in list(cache.items()) if v[0]][:3]
    report["seconds"] = round(time.time() - t0, 1)
    json.dump(report, open(out, "w"), indent=1)
    print(json.dumps(report["certificate_cache"]), "seconds", report["seconds"])


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
