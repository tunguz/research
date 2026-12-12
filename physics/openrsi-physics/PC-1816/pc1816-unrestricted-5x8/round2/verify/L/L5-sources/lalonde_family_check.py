"""Exact replay of the search family of Lalonde, arXiv:2608.05378v1, Sec. 4.1, for small m.

Family (as described in Sec. 4.1): all unitaries in U(m) whose columns have components in
{-1,0,1} before normalization, up to trivial symmetries (column permutations, column signs);
S a non-scalar diagonal matrix with integral entries. Inner product game (Sec. 3, Eq. (1)):
win iff <a|U_x^dag S V_y|b> != 0. We take ALL enumerated unitaries as inputs for both
parties (if this largest game is classically feasible, so is every subgame).

All arithmetic is integer arithmetic on the unnormalized columns, so zero tests are exact.
The zero pattern of sum_i u_i s_i v_i depends only on which signed sums eps.s (eps in
{-1,0,1}^m) vanish, so it suffices to scan s over a box large enough to meet every face of
that hyperplane arrangement in the nonnegative orthant; we scan s in {0..K}^m, K given,
and report the number of distinct zero patterns found (and that enlarging K adds none).

Classical feasibility: exhaustive over deterministic strategies for m=3 (tiny), and by a
SAT solver (cadical195 via python-sat) for m=4.

Usage: python lalonde_family_check.py m K
"""
import itertools
import json
import sys
import time


def columns(m):
    """Nonzero vectors in {-1,0,1}^m up to overall sign (first nonzero entry +1)."""
    out = []
    for v in itertools.product((-1, 0, 1), repeat=m):
        nz = [x for x in v if x != 0]
        if nz and nz[0] == 1:
            out.append(v)
    return out


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def bases(m):
    """All orthogonal bases of R^m made of {-1,0,1} vectors, as sorted tuples of columns
    (sorting = quotient by column permutations; sign-normalized columns = quotient by signs)."""
    cols = columns(m)
    idx = {c: i for i, c in enumerate(cols)}
    adj = {c: set(d for d in cols if d != c and dot(c, d) == 0) for c in cols}
    found = set()

    def extend(cur, cand):
        if len(cur) == m:
            found.add(tuple(sorted(cur, key=lambda c: idx[c])))
            return
        for d in cand:
            if idx[d] > idx[cur[-1]]:
                extend(cur + [d], cand & adj[d])

    for c in cols:
        extend([c], adj[c])
    return sorted(found)


def zero_pattern(B, s):
    """Frozenset of (x, a, y, b) with <col a of B[x] | S | col b of B[y]> == 0."""
    pat = []
    for x, U in enumerate(B):
        for y, V in enumerate(B):
            for a, u in enumerate(U):
                for b, v in enumerate(V):
                    if sum(u[i] * s[i] * v[i] for i in range(len(s))) == 0:
                        pat.append((x, a, y, b))
    return frozenset(pat)


def classically_feasible_bruteforce(nB, m, zeros):
    """Is there a deterministic strategy a(x), b(y) avoiding all zero (losing) pairs?"""
    zs = set(zeros)
    for A in itertools.product(range(m), repeat=nB):
        # Bob's choice for each y must avoid losing pairs with every x
        ok = True
        for y in range(nB):
            if not any(all((x, A[x], y, b) not in zs for x in range(nB)) for b in range(m)):
                ok = False
                break
        if ok:
            return True, A
    return False, None


def classically_feasible_sat(nB, m, zeros):
    from pysat.solvers import Solver
    va = lambda x, a: 1 + x * m + a
    vb = lambda y, b: 1 + nB * m + y * m + b
    s = Solver(name="cadical195")
    for x in range(nB):
        s.add_clause([va(x, a) for a in range(m)])
    for y in range(nB):
        s.add_clause([vb(y, b) for b in range(m)])
    for (x, a, y, b) in zeros:
        s.add_clause([-va(x, a), -vb(y, b)])
    r = s.solve()
    s.delete()
    return r


def main():
    m = int(sys.argv[1])
    K = int(sys.argv[2])
    t0 = time.time()
    B = bases(m)
    print(f"m={m}: {len(columns(m))} rays with {{-1,0,1}} entries, {len(B)} orthogonal bases "
          f"(up to column permutation and column signs)", flush=True)
    if m == 3:
        for U in B:
            print("  basis:", U, flush=True)
    patterns = {}
    for s in itertools.product(range(K + 1), repeat=m):
        if len(set(s)) == 1:  # scalar S (incl. S = 0) excluded
            continue
        p = zero_pattern(B, s)
        patterns.setdefault(p, s)
    print(f"distinct zero patterns over non-scalar s in {{0..{K}}}^{m}: {len(patterns)}", flush=True)
    results = []
    infeasible = []
    for p, s in sorted(patterns.items(), key=lambda kv: kv[1]):
        if m == 3:
            feas, strat = classically_feasible_bruteforce(len(B), m, p)
        else:
            feas = classically_feasible_sat(len(B), m, p)
        results.append({"s": list(s), "num_losing_tuples": len(p), "classically_feasible": bool(feas)})
        if not feas:
            infeasible.append(list(s))
    # control: scalar S = I (maximally entangled state); expected infeasible for m=4 (Peres 24 rays)
    pI = zero_pattern(B, tuple([1] * m))
    feasI = (classically_feasible_bruteforce(len(B), m, pI)[0] if m == 3
             else classically_feasible_sat(len(B), m, pI))
    out = {
        "m": m, "K": K, "num_rays": len(columns(m)), "num_bases": len(B),
        "num_distinct_patterns_nonscalar": len(patterns),
        "nonscalar_classically_infeasible_representatives": infeasible,
        "control_scalar_S_identity_classically_feasible": bool(feasI),
        "per_pattern": results,
        "seconds": round(time.time() - t0, 2),
    }
    print(f"non-scalar patterns that are classically INFEASIBLE: {len(infeasible)} {infeasible[:10]}", flush=True)
    print(f"control S=I classically feasible: {feasI}", flush=True)
    print(f"time {out['seconds']} s", flush=True)
    with open(f"lalonde_family_m{m}_K{K}.json", "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
