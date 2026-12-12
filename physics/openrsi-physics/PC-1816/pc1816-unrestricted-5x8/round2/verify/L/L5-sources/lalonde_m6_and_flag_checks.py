"""Two small consistency checks for claim L5.

(1) Fidelity check of the family replay (lalonde_family_check_fast.py): Lalonde's search
    reportedly succeeded at m = 6 with S = diag(1,1,2,2,2,2) (arXiv:2608.05378v1, Sec. 4.1,
    Eq. (2)). With ALL real orthogonal bases of R^6 whose columns lie in {-1,0,1}^6 as inputs
    for both players, the inner product game must then be classically infeasible. Exact
    integer zero tests, ray-level SAT encoding (cadical195).

(2) Mancinska arXiv:2610.06512v1, Sec. 1.1: the CK-31 vectors quoted there,
    v0=(2,-1,0)/sqrt5, v1=(0,2,1)/sqrt5, w0=(1,0,2)/sqrt5, w1=(1,0,-2)/sqrt5, should satisfy
    <v_x|w_y> = c (-1)^{xy} with c = 2/5, and the flagged state (c|bot,bot> + sum_j |jj>)
    /sqrt(c^2+3) then has Schmidt coefficients proportional to (2,5,5,5): local dimension 4.
    Exact rational arithmetic (sympy).
"""
import itertools
import json
import time

import sympy as sp
from pysat.solvers import Solver


def rays(m):
    out = []
    for v in itertools.product((-1, 0, 1), repeat=m):
        nz = [x for x in v if x != 0]
        if nz and nz[0] == 1:
            out.append(v)
    return out


def bases(m, R):
    idx = {c: i for i, c in enumerate(R)}
    adj = {c: set(d for d in R if d != c and sum(a * b for a, b in zip(c, d)) == 0) for c in R}
    found = set()

    def extend(cur, cand):
        if len(cur) == m:
            found.add(tuple(sorted(idx[c] for c in cur)))
            return
        for d in cand:
            if idx[d] > idx[cur[-1]]:
                extend(cur + [d], cand & adj[d])

    for c in R:
        extend([c], adj[c])
    return sorted(found)


def check_m6(s):
    t0 = time.time()
    m = len(s)
    R = rays(m)
    Bs = bases(m, R)
    nR = len(R)
    orth = [(i, j) for i in range(nR) for j in range(nR)
            if sum(R[i][k] * s[k] * R[j][k] for k in range(m)) == 0]
    sol = Solver(name="cadical195")
    for b in Bs:
        sol.add_clause([1 + r for r in b])
        sol.add_clause([1 + nR + r for r in b])
    for (i, j) in orth:
        sol.add_clause([-(1 + i), -(1 + nR + j)])
    feas = sol.solve()
    sol.delete()
    return {"m": m, "s": list(s), "num_rays": nR, "num_bases": len(Bs), "num_S_orthogonal_ray_pairs": len(orth),
            "classically_feasible": bool(feas), "seconds": round(time.time() - t0, 1)}


def check_flag():
    r5 = sp.sqrt(5)
    v = [sp.Matrix([2, -1, 0]) / r5, sp.Matrix([0, 2, 1]) / r5]
    w = [sp.Matrix([1, 0, 2]) / r5, sp.Matrix([1, 0, -2]) / r5]
    c = sp.Rational(2, 5)
    ok = all(sp.simplify((v[x].T * w[y])[0] - c * (-1) ** (x * y)) == 0 for x in range(2) for y in range(2))
    norms = [sp.simplify((u.T * u)[0]) for u in v + w]
    coeffs = [c, 1, 1, 1]
    ratio = [sp.nsimplify(x / c * 2) for x in coeffs]  # scale so that the flag entry is 2
    return {"inner_products_match_c_times_sign": bool(ok), "unit_norms": [str(n) for n in norms],
            "c": str(c), "schmidt_coefficients_proportional_to": [str(r) for r in ratio],
            "local_dimension": len(coeffs)}


if __name__ == "__main__":
    out = {"flag_ck31": check_flag()}
    print(json.dumps(out["flag_ck31"]), flush=True)
    out["lalonde_m6"] = check_m6((1, 1, 2, 2, 2, 2))
    print(json.dumps(out["lalonde_m6"]), flush=True)
    with open("lalonde_m6_and_flag_checks.json", "w") as f:
        json.dump(out, f, indent=1)
