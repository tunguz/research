#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, zero repo imports,
exact integer arithmetic in Z[sqrt(-3)]) for `certs/cert_e57_8of9_clique6.json`.

Proves: EVERY eight-basis subset of Cabello's nine bases (9 configurations in E57,
all in a single orbit of the order-432 monomial + complex-conjugation group G432)
requires AT LEAST 6 arbitrary finite complex POVMs over ALL shared two-qutrit
states (pure or mixed, including rank-deficient marginals), ruling out 8x5 = 40.

Mechanism (zero tree branching — a 6-word pairwise-incompatible clique!):
  1. Rebuilds E57 (57 distinct rays, 22 orthonormal bases) from scratch in Z[sqrt(-3)]
     via 2 * zeta_6^k = {(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)}.
  2. Verifies exact transitivity of G432 on all 9 eight-basis subsets of NINE=[1..9].
  3. Verifies the antiunitary swap g: (r0, r1, r2) -> (r0*, r2*, r1*) preserves
     idx = [1..8] and maps G -> P G* P^T, swapping G_11 <-> G_22 while preserving
     PSD-ness, trace 1, and all game exclusions. Hence WLOG G_11 >= G_22, i.e.,
     Tr(H_sym G) >= 0 with H_sym = diag(0, 1, -1).
  4. Verifies all 17 single-word cuts L_j in Z[sqrt(-3)]^{3x3}: each is Hermitian
     and PSD on a^perp for every ray a of its valid 8-word w_j, so Tr(L_j G) >= 0.
  5. Verifies 6 distinct valid 8-words w_0..w_5 such that for EVERY unordered pair
     0 <= i < j < 6 (all 15 pairs), there exist Hermitian H_{ij} (nonnegative on
     every special line hitting both w_i and w_j, PSD on a^perp for every ray a
     shared by w_i and w_j), strictly positive integers c_k > 0, and nonnegative
     integer s >= 0 such that
       M = -(H_{ij} + sum c_k L_k + s H_sym)
     is strictly positive definite (exact Sylvester's criterion in Z[sqrt(-3)]).
     Since G >= 0 and Tr(G) = 1 (nonzero), Tr(M G) > 0 contradicts Tr(M G) <= 0.
     Thus no single POVM can exclude >= 2 of the 6 words, so >= 6 settings are needed.

Run with assertions enabled (omit -O):
  python3 verify_e57_8of9.py [--selftest] certs/cert_e57_8of9_clique6.json
"""
import copy
import itertools
import json
import sys
import time
from pathlib import Path

ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))  # 2 * e^{i pi k / 3}


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int


# Exact arithmetic in Z[sqrt(-3)]: (a, b) represents a + b * sqrt(-3)
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def cj(x):
    return (x[0], -x[1])


def norm2(x):
    return x[0]*x[0] + 3*x[1]*x[1]


def vconj(v):
    return (cj(v[0]), cj(v[1]), cj(v[2]))


def vdot(u, v):
    # u^dag v = sum cj(u_k) * v_k
    return add(add(mul(cj(u[0]), v[0]), mul(cj(u[1]), v[1])), mul(cj(u[2]), v[2]))


def cross(u, v):
    return (
        sub(mul(u[1], v[2]), mul(u[2], v[1])),
        sub(mul(u[2], v[0]), mul(u[0], v[2])),
        sub(mul(u[0], v[1]), mul(u[1], v[0])),
    )


def parallel(u, v):
    return cross(u, v) == (ZERO, ZERO, ZERO)


def is_nonzero(v):
    return v != (ZERO, ZERO, ZERO)


def hermitian_from_9(hi):
    req(isinstance(hi, list) and len(hi) == 9 and all(is_int(x) for x in hi), "H must be 9 ints")
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    return (
        ((h00, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h11, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h22, 0)),
    )


def quad(H, u, v):
    """Exact u^dag H v in Z[sqrt(-3)]."""
    hv = tuple(add(add(mul(H[r][0], v[0]), mul(H[r][1], v[1])), mul(H[r][2], v[2])) for r in range(3))
    return vdot(u, hv)


def psd_on_plane(H, uv):
    u, v = uv
    a = quad(H, u, u)
    b = quad(H, v, v)
    c = quad(H, u, v)
    req(a[1] == 0 and b[1] == 0, "diagonal Hermitian form not real")
    if a[0] < 0 or b[0] < 0:
        return False
    return a[0] * b[0] >= norm2(c)


def is_strictly_pd(hi):
    req(isinstance(hi, list) and len(hi) == 9 and all(is_int(x) for x in hi), "M must be 9 ints")
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    if h00 <= 0:
        return False
    n01 = x01*x01 + 3*y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + 3*y02*y02
    n12 = x12*x12 + 3*y12*y12
    pr = x01*x12 - 3*y01*y12
    pi = x01*y12 + y01*x12
    cross_re = pr*x02 + 3*pi*y02
    det = h00*h11*h22 + 2*cross_re - h00*n12 - h11*n02 - h22*n01
    return det > 0


def build_e57_standalone():
    """Rebuild E57 (57 rays, 22 orthonormal bases) from scratch with ZERO repo
    imports, matching search/e57_search.e57() ordering exactly.
    Entries lie in {0} u {zeta_6^k}; a + b*omega maps to 2*(a + b*omega) =
    (2a - b) + b*sqrt(-3) in Z[sqrt(-3)]."""
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zw_mul(x, y):
        a, b = x; c, d = y
        return (a*c - b*d, a*d + b*c - b*d)
    def zw_canon(v):
        best = None
        for u in units:
            w = (zw_mul(u, v[0]), zw_mul(u, v[1]), zw_mul(u, v[2]))
            k = 0 if w[0] != z0 else (1 if w[1] != z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    vals = (z0,) + units
    lib = {}
    for v in itertools.product(vals, repeat=3):
        if v == (z0, z0, z0):
            continue
        lib[zw_canon(v)] = True
    rays = [tuple((2*a - b, b) for a, b in v) for v in lib]
    req(len(rays) == 57, f"expected 57 E57 rays, got {len(rays)}")
    # Independent check of all 57 rays: entries in {0} u TWO_ZETA, pairwise non-parallel
    allowed = set(TWO_ZETA) | {ZERO}
    for r in rays:
        req(is_nonzero(r) and all(c in allowed for c in r), "ray outside E57 alphabet")
    for i, j in itertools.combinations(range(57), 2):
        req(not parallel(rays[i], rays[j]), "duplicate E57 ray")
    triples = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if vdot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 57) if vdot(rays[i], rays[k]) == ZERO and vdot(rays[j], rays[k]) == ZERO
    ]
    req(len(triples) == 22, f"expected 22 E57 bases, got {len(triples)}")
    # Verify NINE = [1..9] are all [1, 2, 2]-support bases
    wts = [sum(c != ZERO for c in r) for r in rays]
    nine = [bi for bi, b in enumerate(triples) if sorted(wts[r] for r in b) == [1, 2, 2]]
    req(nine == list(range(1, 10)), f"unexpected NINE: {nine}")
    return rays, triples


def verify_transitivity_on_8of9(rays, triples, idx):
    bmap = {frozenset(b): bi for bi, b in enumerate(triples)}
    def find_r(v):
        for k, r in enumerate(rays):
            if parallel(v, r):
                return k
        raise ValueError("left E57")
    nine_set = set(range(1, 10))
    idx_set = set(idx)
    req(idx_set < nine_set and len(idx_set) == 8, "idx must be 8-subset of NINE")
    orb = set()
    n_g = 0
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cj_flag in (False, True):
                    rmap = [find_r(tuple(mul(diag[perm[j]], cj(r[perm[j]]) if cj_flag else r[perm[j]]) for j in range(3))) for r in rays]
                    bp = tuple(bmap[frozenset(rmap[ri] for ri in bas)] for bas in triples)
                    req({bp[x] for x in nine_set} == nine_set, "element left NINE")
                    orb.add(frozenset(bp[x] for x in idx_set))
                    n_g += 1
    req(n_g == 432 and len(orb) == 9, f"expected G432 order 432 & orbit 9, got {n_g}, {len(orb)}")


def verify_cert(cert, rays, triples, check_group=True):
    t0 = time.time()
    req(cert["kind"] == "e57_8of9_all_state_6clique", "unexpected kind")
    idx = cert["idx"]
    req(isinstance(idx, list) and len(idx) == 8 and len(set(idx)) == 8
        and all(is_int(x) and 0 <= x < 22 for x in idx), "bad idx")
    if check_group:
        verify_transitivity_on_8of9(rays, triples, idx)

    # Check antiunitary involution swap_g preserves idx and swaps G11 <-> G22
    perm, ai, bi, cj_flag = cert["swap_g"]
    req(perm == [0, 2, 1] and ai == 0 and bi == 0 and cj_flag is True, "unexpected swap_g")
    req(cert["sym_H"] == [0, 1, -1, 0, 0, 0, 0, 0, 0], "sym_H must be diag(0, 1, -1)")
    bmap = {frozenset(b): b_id for b_id, b in enumerate(triples)}
    idx_set = set(idx)
    for b_id in idx:
        img = []
        for ri in triples[b_id]:
            r = rays[ri]
            t = (cj(r[0]), cj(r[2]), cj(r[1]))
            hit = next((k for k, rk in enumerate(rays) if parallel(t, rk)), None)
            req(hit is not None, "swap_g left E57")
            img.append(hit)
        req(bmap[frozenset(img)] in idx_set, "swap_g failed to preserve idx")

    # Build exact generators and plane bases for idx
    axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    dr = sorted(set().union(*(triples[b] for b in idx)))
    planes = {}
    for r in dr:
        cands = [vconj(cross(rays[r], ax)) for ax in axes]
        u, v = next((u, v) for u, v in itertools.combinations(cands, 2) if not parallel(u, v))
        req(vdot(rays[r], u) == ZERO and vdot(rays[r], v) == ZERO and not parallel(u, v), "bad plane")
        planes[r] = (u, v)
    lines = []
    for i, j in itertools.combinations(dr, 2):
        u = vconj(cross(rays[i], rays[j]))
        req(is_nonzero(u), "zero cross")
        if not any(parallel(u, v) for v in lines):
            lines.append(u)
    line_inc = [frozenset(a for a in dr if vdot(u, rays[a]) == ZERO) for u in lines]

    # Single-word cuts
    cuts = cert["cuts"]
    req(isinstance(cuts, list), "cuts must be list")
    cut_H = []
    for ci, c in enumerate(cuts):
        w, h = c["word"], c["H"]
        req(isinstance(w, list) and len(w) == 8 and all(is_int(o) and o in (0, 1, 2) for o in w), f"bad cut word {ci}")
        Hm = hermitian_from_9(h)
        for b, o in zip(idx, w):
            req(psd_on_plane(Hm, planes[triples[b][o]]), f"cut {ci} not PSD on plane")
        cut_H.append(h)

    # 6 distinct words
    words = cert["words"]
    req(isinstance(words, list) and len(words) == 6, "need 6 clique words")
    seen_w = set()
    rs6 = []
    for wi, w in enumerate(words):
        req(isinstance(w, list) and len(w) == 8 and all(is_int(o) and o in (0, 1, 2) for o in w), f"bad word {wi}")
        tw = tuple(w)
        req(tw not in seen_w, "duplicate clique word")
        seen_w.add(tw)
        rs6.append({triples[b][o] for b, o in zip(idx, tw)})

    # All 15 pairs
    pairs = cert["pairs"]
    req(isinstance(pairs, list) and len(pairs) == 15, "need 15 pairs")
    sym_H = cert["sym_H"]
    seen_p = set()
    for p in pairs:
        i, j, h, cp, sc = p["i"], p["j"], p["H"], p["cuts"], p["sym_coeff"]
        req(is_int(i) and is_int(j) and 0 <= i < j < 6 and (i, j) not in seen_p, "bad pair idx")
        seen_p.add((i, j))
        req(is_int(sc) and sc >= 0, f"pair ({i},{j}) bad sym_coeff")
        Hm = hermitian_from_9(h)
        for lv, inc in zip(lines, line_inc):
            if (inc & rs6[i]) and (inc & rs6[j]):
                qv = quad(Hm, lv, lv)
                req(qv[1] == 0 and qv[0] >= 0, f"pair ({i},{j}) line < 0")
        for r in rs6[i] & rs6[j]:
            req(psd_on_plane(Hm, planes[r]), f"pair ({i},{j}) plane not PSD")
        M = [-h[k] - sc * sym_H[k] for k in range(9)]
        seen_ci = set()
        for pair_c in cp:
            req(isinstance(pair_c, list) and len(pair_c) == 2, "bad cut pair")
            ci, coeff = pair_c
            req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in seen_ci, "bad cut ref")
            seen_ci.add(ci)
            req(is_int(coeff) and coeff > 0, "non-positive cut coeff")
            ch = cut_H[ci]
            for k in range(9):
                M[k] -= coeff * ch[k]
        req(is_strictly_pd(M), f"pair ({i},{j}) M not strictly PD")
    req(len(seen_p) == 15, "missing pair")
    return {"idx": idx, "orbit_size": 9, "min_cover_lb": 6, "n_words": 6, "n_pairs": 15,
            "n_cuts": len(cuts), "n_lines": len(lines), "sec": round(time.time() - t0, 3)}


def selftest(cert, rays, triples):
    muts = []
    c1 = copy.deepcopy(cert); c1["cuts"][0]["H"][0] -= 10**9; muts.append(("cut_not_psd", c1))
    c2 = copy.deepcopy(cert); c2["pairs"][0]["H"][0] -= 10**12; muts.append(("pair_H_invalid", c2))
    c3 = copy.deepcopy(cert); c3["pairs"][0]["H"][0] += 10**15; muts.append(("pair_M_not_pd", c3))
    c4 = copy.deepcopy(cert); c4["pairs"][0]["cuts"][0][1] = 0; muts.append(("cut_coeff_zero", c4))
    c5 = copy.deepcopy(cert); c5["pairs"][0]["sym_coeff"] = -1; muts.append(("sym_coeff_neg", c5))
    c6 = copy.deepcopy(cert); c6["sym_H"] = [1, 0, -1, 0, 0, 0, 0, 0, 0]; muts.append(("wrong_sym_H", c6))
    c7 = copy.deepcopy(cert); c7["words"][1] = list(c7["words"][0]); muts.append(("dup_word", c7))
    c8 = copy.deepcopy(cert); c8["pairs"].pop(); muts.append(("missing_pair", c8))
    c9 = copy.deepcopy(cert); c9["pairs"][0]["H"][0] = True; muts.append(("bool_in_H", c9))
    c10 = copy.deepcopy(cert); c10["pairs"][0]["H"][0] = float(c10["pairs"][0]["H"][0]); muts.append(("float_in_H", c10))
    c11 = copy.deepcopy(cert); c11["pairs"][0]["cuts"].append(list(c11["pairs"][0]["cuts"][0])); muts.append(("dup_cut_ref", c11))
    c12 = copy.deepcopy(cert); c12["swap_g"] = [[1, 0, 2], 0, 0, True]; muts.append(("bad_swap_g", c12))
    c13 = copy.deepcopy(cert); c13["idx"][0] = True; muts.append(("bool_in_idx", c13))
    for nm, bad in muts:
        try:
            verify_cert(bad, rays, triples, check_group=False)
        except ValueError:
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: accepted {nm}")
    # Direct boundary checks on exact Sylvester criterion in Z[sqrt(-3)]
    singular_cases = [
        ("m1_zero", [0, 1, 1, 0, 0, 0, 0, 0, 0]),
        ("m2_zero_real", [1, 1, 1, 1, 0, 0, 0, 0, 0]),
        ("m2_zero_complex", [2, 2, 1, 1, 1, 0, 0, 0, 0]),      # 4 - (1 + 3) = 0
        ("det_zero_diag", [1, 1, 0, 0, 0, 0, 0, 0, 0]),        # m1=1, m2=1, det=0
        ("det_zero_complex", [4, 2, 2, 2, 0, 1, 1, 0, 0]),     # m1=4, m2=4, det=16-0-8-8=0
    ]
    for nm, mat in singular_cases:
        if is_strictly_pd(mat):
            raise AssertionError(f"BOUNDARY CONTROL FAILED: accepted {nm}")
    assert is_strictly_pd([4, 2, 3, 2, 0, 1, 1, 0, 0])  # positive control: det = 4 > 0
    return len(muts) + len(singular_cases)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    rays, triples = build_e57_standalone()
    for p in paths:
        cert = json.loads(Path(p).read_text())
        res = verify_cert(cert, rays, triples, check_group=True)
        if do_st:
            n_rej = selftest(cert, rays, triples)
            res["selftest_rejected"] = f"{n_rej}/{n_rej}"
        print(f"OK {Path(p).name}: {json.dumps(res)}")


if __name__ == "__main__":
    main()
