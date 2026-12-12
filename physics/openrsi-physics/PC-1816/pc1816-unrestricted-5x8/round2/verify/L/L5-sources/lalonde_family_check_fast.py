"""Faster exact replay of Lalonde's Sec. 4.1 search family (arXiv:2608.05378v1) for m = 3, 4, 5.

Same family as lalonde_family_check.py: all real orthogonal bases of R^m whose (unnormalized)
columns lie in {-1,0,1}^m, up to column permutations and signs; S = diag(s), s a non-scalar
vector of nonnegative integers. Losing tuples: <u|S|v> = sum_i u_i s_i v_i == 0 (exact
integers). All enumerated bases are inputs for both parties.

Ray-level SAT encoding of classical feasibility (equivalent to the per-basis encoding):
choose a ray set A for Alice and B for Bob such that every basis contains a ray of A and a
ray of B, and no pair (r in A, r' in B) is S-orthogonal. (Given such A, B, pick for each
basis one of its rays in A, resp. B; conversely a deterministic strategy gives such sets.)

The zero pattern for s depends only on Z(s) = {eps in {-1,0,1}^m : eps.s = 0}. Losing sets
are monotone in Z(s), so classical feasibility of the most special patterns implies it for
the more generic ones; we nevertheless test every distinct Z(s) met in the box {0..K}^m.

Usage: python lalonde_family_check_fast.py m K
"""
import itertools
import json
import sys
import time

import numpy as np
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


def feasible(nR, Bs, orth_pairs):
    s = Solver(name="cadical195")
    A = lambda r: 1 + r
    Bv = lambda r: 1 + nR + r
    for b in Bs:
        s.add_clause([A(r) for r in b])
        s.add_clause([Bv(r) for r in b])
    for (r, t) in orth_pairs:
        s.add_clause([-A(r), -Bv(t)])
    ok = s.solve()
    s.delete()
    return ok


def main():
    m, K = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    R = rays(m)
    Bs = bases(m, R)
    used = sorted(set(r for b in Bs for r in b))
    print(f"m={m}: {len(R)} rays, {len(Bs)} bases, {len(used)} rays occur in some basis", flush=True)
    Rm = np.array(R, dtype=np.int64)               # nR x m
    # product vectors eps = u * v for each ray pair
    eps_of_pair = (Rm[:, None, :] * Rm[None, :, :])  # nR x nR x m
    E = np.array(list(itertools.product((-1, 0, 1), repeat=m)), dtype=np.int64)  # 3^m x m
    eps_index = {tuple(e): i for i, e in enumerate(E.tolist())}
    pair_eps = np.zeros((len(R), len(R)), dtype=np.int64)
    for i in range(len(R)):
        for j in range(len(R)):
            pair_eps[i, j] = eps_index[tuple(eps_of_pair[i, j].tolist())]
    # scan s in {0..K}^m (non-scalar), group by vanishing set Z(s)
    patterns = {}
    grid = np.array(list(itertools.product(range(K + 1), repeat=m)), dtype=np.int64)
    nonscalar = grid[(grid != grid[:, :1]).any(axis=1)]
    chunk = 40000
    for st in range(0, len(nonscalar), chunk):
        S = nonscalar[st:st + chunk]
        Z = (E @ S.T == 0)  # 3^m x chunk booleans
        keys = np.packbits(Z, axis=0).T  # chunk x bytes
        for k, srow in zip(map(bytes, keys), S):
            if k not in patterns:
                patterns[k] = tuple(int(x) for x in srow)
    print(f"distinct vanishing sets over non-scalar s in {{0..{K}}}^{m}: {len(patterns)}  "
          f"({time.time()-t0:.1f}s)", flush=True)
    infeasible = []
    n_checked = 0
    for k, s in sorted(patterns.items(), key=lambda kv: kv[1]):
        svec = np.array(s, dtype=np.int64)
        zero_eps = (E @ svec == 0)
        orth = np.argwhere(zero_eps[pair_eps])
        orth_pairs = [(int(a), int(b)) for a, b in orth]
        ok = feasible(len(R), Bs, orth_pairs)
        n_checked += 1
        if not ok:
            infeasible.append(list(s))
    # control: S = I
    zero_eps = (E @ np.ones(m, dtype=np.int64) == 0)
    orth = np.argwhere(zero_eps[pair_eps])
    okI = feasible(len(R), Bs, [(int(a), int(b)) for a, b in orth])
    out = {"m": m, "K": K, "num_rays": len(R), "num_bases": len(Bs), "rays_in_some_basis": len(used),
           "num_distinct_vanishing_sets_nonscalar": len(patterns), "num_checked": n_checked,
           "nonscalar_classically_infeasible_representatives": infeasible,
           "control_scalar_S_identity_classically_feasible": bool(okI),
           "seconds": round(time.time() - t0, 1)}
    print(json.dumps({k: v for k, v in out.items() if k != 'nonscalar_classically_infeasible_representatives'}), flush=True)
    print(f"non-scalar classically INFEASIBLE representatives ({len(infeasible)}): {infeasible[:20]}", flush=True)
    with open(f"lalonde_family_fast_m{m}_K{K}.json", "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
