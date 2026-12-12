"""Independent exact re-check of claim C1-a-scope (PC-1816, 22-basis Eisenstein library).

Shares no code with followup/ or attack/povm/verify/.  Exact field: Q(sqrt(-3)) with
elements stored as pairs of Fractions (p, q) = p + q*sqrt(-3)  (C1 used the Z-basis {1,w},
Astra used Hermitian tests in the search/ e57 module).

Physical zero test at Phi_3 = (1/sqrt3) sum_i |ii>:
    P(a,b|x,y) = |(<a| x <b|) Phi|^2 = |sum_i a_i b_i|^2 / 3     (bilinear, no conjugation).

Checks
 (1) 57 rays, 22 Hermitian-orthonormal bases.
 (2) For every Alice subset of size 1..6 of the 22 bases: is it "blocked", i.e. does some Alice
     word (one ray per chosen basis) survive all 22 Bob library bases (each Bob basis has an
     outcome bilinear-non-orthogonal to every ray of the word)?  Two methods:
       A: subset-DFS with pruned partial words, numpy boolean (Bob outcome x word) arrays;
       B: per-subset brute force over words with early exit, bitmasks over ALICE rays
          (orthogonality sets of Bob outcomes), no pruning, no reuse between subsets.
 (3) Bilinear common perpendiculars r x s of all pairs of distinct library rays: number of
     distinct rays, how many are library rays; Hermitian version as well.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json
import sys
import time

import numpy as np

# ---------------- exact arithmetic in Q(sqrt(-3)) ----------------
Z0 = (F(0), F(0))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def conj(x):
    return (x[0], -x[1])


def inv(x):
    n = x[0] * x[0] + 3 * x[1] * x[1]
    assert n != 0
    return (x[0] / n, -x[1] / n)


def iszero(x):
    return x[0] == 0 and x[1] == 0


# e^{i pi k/3} = cos + i sin, and i*sqrt(3) = sqrt(-3)
ROOTS = [(F(1), F(0)), (F(1, 2), F(1, 2)), (F(-1, 2), F(1, 2)),
         (F(-1), F(0)), (F(-1, 2), F(-1, 2)), (F(1, 2), F(-1, 2))]
for k in range(6):
    assert ROOTS[(k + 1) % 6] == mul(ROOTS[k], ROOTS[1])


def canon(v):
    """Canonical representative of the ray C*v: first nonzero coordinate = 1."""
    for c in v:
        if not iszero(c):
            s = inv(c)
            return tuple(mul(s, d) for d in v)
    raise ValueError("zero vector")


def bil(u, v):
    t = Z0
    for a, b in zip(u, v):
        t = add(t, mul(a, b))
    return t


def herm(u, v):
    t = Z0
    for a, b in zip(u, v):
        t = add(t, mul(conj(a), b))
    return t


def cross(u, v):
    """Bilinear cross product: (u x v)^T u = (u x v)^T v = 0 without conjugation."""
    return (sub(mul(u[1], v[2]), mul(u[2], v[1])),
            sub(mul(u[2], v[0]), mul(u[0], v[2])),
            sub(mul(u[0], v[1]), mul(u[1], v[0])))


def to_complex(v):
    s3 = 3 ** 0.5
    return np.array([float(c[0]) + 1j * float(c[1]) * s3 for c in v])


def build_library():
    alphabet = [Z0] + ROOTS
    rays = sorted({canon(v) for v in product(alphabet, repeat=3)
                   if any(not iszero(c) for c in v)})
    n = len(rays)
    H = [[iszero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = [t for t in combinations(range(n), 3)
             if H[t[0]][t[1]] and H[t[0]][t[2]] and H[t[1]][t[2]]]
    return rays, bases


def match_c1_order(rays, bases, path):
    """Map C1's basis order (exponent tuples) onto ours, for comparison only."""
    d = json.load(open(path))
    index = {r: i for i, r in enumerate(rays)}
    order = []
    for B in d["bases_as_exponent_tuples"]:
        rs = []
        for e in B:
            v = tuple(Z0 if k is None else ROOTS[k] for k in e)
            rs.append(index[canon(v)])
        order.append(bases.index(tuple(sorted(rs))))
    return order  # order[c1_index] = our index


# ---------------- method A: DFS over subsets, pruned partial words ----------------
def method_A(nz_by_basis, nb, kmax):
    """nz_by_basis[z] : bool array (3, nb, 3): ray i of basis z vs Bob basis y outcome j."""
    status = {}

    def rec(last, chosen, state):
        for z in range(last + 1, nb):
            new = (state[:, None, :, :] & nz_by_basis[z][None, :, :, :]).reshape(-1, nb, 3)
            if new.shape[0]:
                keep = new.any(axis=2).all(axis=1)
                new = new[keep]
                if new.shape[0] > 1:
                    new = np.unique(new.reshape(new.shape[0], -1), axis=0).reshape(-1, nb, 3)
            sub_ = chosen + (z,)
            status[sub_] = bool(new.shape[0] > 0)  # True = blocked
            if len(sub_) < kmax:
                rec(z, sub_, new)

    rec(-1, (), np.ones((1, nb, 3), dtype=bool))
    return status


# ---------------- method B: brute force per subset over Alice-ray bitmasks ----------------
def method_B(bases, orth_mask, subsets):
    """orth_mask[r] = bitmask (over the 57 rays) of rays bilinear-orthogonal to ray r."""
    bob = [[orth_mask[b] for b in B] for B in bases]
    res = {}
    for S in subsets:
        blocked = False
        for word in product(*[bases[z] for z in S]):
            wm = 0
            for r in word:
                wm |= 1 << r
            ok = True
            for Bm in bob:
                if not ((wm & Bm[0]) == 0 or (wm & Bm[1]) == 0 or (wm & Bm[2]) == 0):
                    ok = False
                    break
            if ok:
                blocked = True
                break
        res[S] = blocked
    return res


def main(out_path, c1_results_path=None, run_B_upto=6):
    t0 = time.time()
    rays, bases = build_library()
    n, nb = len(rays), len(bases)
    report = {"rays": n, "bases": nb}
    assert (n, nb) == (57, 22), (n, nb)
    # every ray lies in at least one basis; count multiplicities
    mult = [sum(r in B for B in bases) for r in range(n)]
    report["ray_basis_multiplicity_histogram"] = {str(k): mult.count(k) for k in sorted(set(mult))}
    # closure of the library under complex conjugation (needed for convention independence)
    rayset = set(rays)
    assert all(canon(tuple(conj(c) for c in r)) in rayset for r in rays)
    report["library_closed_under_conjugation"] = True

    Zb = [[iszero(bil(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    # float sanity check of the bilinear zero relation (labelled numerical)
    cv = [to_complex(r) for r in rays]
    mism = sum((abs(cv[i] @ cv[j]) < 1e-9) != Zb[i][j] for i in range(n) for j in range(n))
    report["float_sanity_bilinear_mismatches"] = int(mism)
    assert mism == 0

    nz = np.array([[[not Zb[r][b] for b in B] for B in bases] for r in range(n)], dtype=bool)
    nz_by_basis = [np.stack([nz[r] for r in B]) for B in bases]
    tA = time.time()
    statA = method_A(nz_by_basis, nb, 6)
    report["method_A_seconds"] = round(time.time() - tA, 2)

    orth_mask = [sum(1 << s for s in range(n) if Zb[r][s]) for r in range(n)]
    shapes = []
    unblocked = {}
    for k in range(1, 7):
        subs = list(combinations(range(nb), k))
        a_unb = [S for S in subs if not statA[S]]
        row = {"alice_size": k, "subsets": len(subs),
               "blocked_A": len(subs) - len(a_unb), "unblocked_A": len(a_unb)}
        if k <= run_B_upto:
            tB = time.time()
            resB = method_B(bases, orth_mask, subs)
            b_unb = [S for S in subs if not resB[S]]
            row["blocked_B"] = len(subs) - len(b_unb)
            row["unblocked_B"] = len(b_unb)
            row["A_equals_B_subsetwise"] = (a_unb == b_unb)
            row["method_B_seconds"] = round(time.time() - tB, 2)
            assert a_unb == b_unb
        unblocked[k] = a_unb
        shapes.append(row)
        print(json.dumps(row), flush=True)
    report["shapes"] = shapes
    # upward closure sanity: every superset of an unblocked set is unblocked
    for k in range(1, 6):
        for S in unblocked[k]:
            for z in range(nb):
                if z not in S:
                    T = tuple(sorted(S + (z,)))
                    assert not statA[T]
    report["unblocked_upward_closed"] = True
    u5 = set(unblocked[5])
    contain = [S for S in unblocked[6] if any(tuple(x for x in S if x != z) in u5 for z in S)]
    report["unblocked6_containing_unblocked5"] = len(contain)

    # ---------------- (3) special lines ----------------
    pairs = list(combinations(range(n), 2))
    lines_bil = {}
    for i, j in pairs:
        c = canon(cross(rays[i], rays[j]))
        lines_bil.setdefault(c, []).append((i, j))
    lines_her = {canon(tuple(conj(x) for x in c)) for c in lines_bil}
    lib_bil = sum(c in rayset for c in lines_bil)
    lib_her = sum(c in rayset for c in lines_her)
    # check perpendicularity exactly
    for c, prs in lines_bil.items():
        for i, j in prs:
            assert iszero(bil(c, rays[i])) and iszero(bil(c, rays[j]))
    same_basis_pairs = sum(1 for i, j in pairs if any(i in B and j in B for B in bases))
    bil_orth_pairs = sum(1 for i, j in pairs if Zb[i][j])
    nonlib = [c for c in lines_bil if c not in rayset]
    # multiplicity of pairs per line
    mult_lines = [len(v) for v in lines_bil.values()]
    report["special_lines"] = {
        "pairs_of_distinct_rays": len(pairs),
        "distinct_bilinear_common_perpendiculars": len(lines_bil),
        "of_which_library_rays": lib_bil,
        "distinct_hermitian_common_perpendiculars": len(lines_her),
        "hermitian_of_which_library_rays": lib_her,
        "pairs_in_a_common_library_basis": same_basis_pairs,
        "pairs_bilinear_orthogonal": bil_orth_pairs,
        "pairs_per_line_histogram": {str(k): mult_lines.count(k) for k in sorted(set(mult_lines))},
        "nonlibrary_lines": len(nonlib),
    }
    # restricted to pairs that are NOT in a common basis (Alice rays from different settings)
    lines_cross = {}
    for i, j in pairs:
        if not any(i in B and j in B for B in bases):
            lines_cross.setdefault(canon(cross(rays[i], rays[j])), []).append((i, j))
    report["special_lines"]["distinct_from_pairs_not_in_common_basis"] = len(lines_cross)
    report["special_lines"]["of_which_library_rays_not_common_basis"] = sum(c in rayset for c in lines_cross)

    # ---------------- comparison with C1's indexing (reads their JSON only) ----------------
    if c1_results_path:
        order = match_c1_order(rays, bases, c1_results_path)
        inv_order = {o: c for c, o in enumerate(order)}
        report["c1_basis_order_to_ours"] = order
        report["unblocked5_in_c1_indices"] = sorted(sorted(inv_order[z] for z in S) for S in unblocked[5])
        report["unblocked6_in_c1_indices"] = sorted(sorted(inv_order[z] for z in S) for S in unblocked[6])
    report["unblocked5_our_indices"] = [list(S) for S in unblocked[5]]
    report["unblocked6_our_indices"] = [list(S) for S in unblocked[6]]
    report["rays_float"] = [[[round(z.real, 6), round(z.imag, 6)] for z in to_complex(r)] for r in rays]
    report["bases_our_indices"] = [list(B) for B in bases]
    report["total_seconds"] = round(time.time() - t0, 2)
    json.dump(report, open(out_path, "w"), indent=1)
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("unblocked6_our_indices", "unblocked6_in_c1_indices",
                                   "rays_float", "bases_our_indices", "c1_basis_order_to_ours")},
                     indent=1))


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else "scope_exact_results.json"
    c1 = sys.argv[2] if len(sys.argv) > 2 else None
    upto = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    main(out, c1, upto)
