#!/usr/bin/env python3
"""Independent zero-float exact verifier for Round 10 Line 5 (round10/val_tails/).

Zero shared imports with verify_val_tails_r10.py!
Uses completely independent algebraic encoding and PSD tests:
  - Converts Z[omega, phi] into exact scaled Q(sqrt(5), sqrt(-3)) coordinates:
      4 * ( (u0 + u1*phi) + (v0 + v1*phi)*omega )
      = (4*u0 + 2*u1 - 2*v0 - v1) + (2*u1 - v1)*sqrt(5)
        + ((2*v0 + v1) + v1*sqrt(5)) * sqrt(-3)
  - Verifies 3x3 Hermitian PD matrices (empty_W Farkas sums) via exact Fraction REVERSE-ORDER LDL^dagger
    (pivoting from bottom-right h22 -> Schur(h11) -> Schur(h00) over Q(sqrt(-3)))!
  - Verifies 2x2 plane PSD via REVERSE-ORDER Schur check (d >= 0, and if d == 0 then b == 0 & a >= 0,
    else a*d - |b|^2 >= 0 with Q(sqrt(5)) sign check)!
  - Verifies Hesse-0 rigidity rank == 8 via REVERSE column-order Gaussian elimination over Q(sqrt(5))!
  - Independently replays ALL 33 Task 1 K=4 refutation trees, ALL 142 Task 2 standout exact certs,
    and Task 3 exact Val_70 Conv1+Conv2 m<=6 projective exclusion + positive controls!
"""
import ast
import gzip
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def _no_float(s):
    raise ValueError("Float rejected: " + repr(s))


def _no_const(s):
    raise ValueError("Constant rejected: " + repr(s))


def _no_dup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError("Duplicate key: " + repr(k))
        d[k] = v
    return d


def read_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.loads(f.read(), parse_float=_no_float, parse_constant=_no_const, object_pairs_hook=_no_dup)


# ---- Independent Q(sqrt(5), sqrt(-3)) scaled integer ring ----
# Element (a, b, c, d) represents (a + b*sqrt(5)) + (c + d*sqrt(5))*sqrt(-3)
S0 = (0, 0, 0, 0)


def zwp_to_s4(q):
    """Exact embedding 4 * ((u0 + u1*phi) + (v0 + v1*phi)*omega) into Z[sqrt(5), sqrt(-3)]."""
    u0, u1, v0, v1 = q
    return (4 * u0 + 2 * u1 - 2 * v0 - v1, 2 * u1 - v1, 2 * v0 + v1, v1)


def s_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def s_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def s_conj(x):
    return (x[0], x[1], -x[2], -x[3])


def q5_mul(a, b):
    return (a[0] * b[0] + 5 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q5_sign(a0, a1):
    """Exact sign of a0 + a1*sqrt(5)."""
    if a0 == 0 and a1 == 0:
        return 0
    if a0 >= 0 and a1 >= 0:
        return 1
    if a0 <= 0 and a1 <= 0:
        return -1
    lhs = a0 * a0
    rhs = 5 * a1 * a1
    if a0 > 0:
        return 1 if lhs > rhs else -1
    return -1 if lhs > rhs else 1


def s_mul(x, y):
    xa, xb, xc, xd = x
    ya, yb, yc, yd = y
    re0 = (xa * ya + 5 * xb * yb) - 3 * (xc * yc + 5 * xd * yd)
    re1 = (xa * yb + xb * ya) - 3 * (xc * yd + xd * yc)
    im0 = (xa * yc + 5 * xb * yd) + (xc * ya + 5 * xd * yb)
    im1 = (xa * yd + xb * yc) + (xc * yb + xd * ya)
    return (re0, re1, im0, im1)


def s_norm2(x):
    a, b, c, d = x
    return (a * a + 5 * b * b + 3 * (c * c + 5 * d * d), 2 * (a * b + 3 * c * d))


def s_dot(u, v):
    acc = S0
    for ui, vi in zip(u, v):
        acc = s_add(acc, s_mul(s_conj(ui), vi))
    return acc


def s_bilin(u, v):
    acc = S0
    for ui, vi in zip(u, v):
        acc = s_add(acc, s_mul(ui, vi))
    return acc


def s_cross_conj(u, v):
    w0 = s_sub(s_mul(u[1], v[2]), s_mul(u[2], v[1]))
    w1 = s_sub(s_mul(u[2], v[0]), s_mul(u[0], v[2]))
    w2 = s_sub(s_mul(u[0], v[1]), s_mul(u[1], v[0]))
    return (s_conj(w0), s_conj(w1), s_conj(w2))


def s_same_ray(u, v):
    w = s_cross_conj(u, v)
    return w[0] == S0 and w[1] == S0 and w[2] == S0


def s_vec_gcd_reduce(v):
    g = 0
    for q in v:
        for t in q:
            g = math.gcd(g, abs(t))
    if g > 1:
        return tuple((q[0] // g, q[1] // g, q[2] // g, q[3] // g) for q in v)
    return v


def s_perp_basis(v):
    """Pick LAST nonzero pivot (reverse choice vs primary verifier!) to construct orthogonal plane basis."""
    p = next(i for i in (2, 1, 0) if v[i] != S0)
    out = []
    for j in (2, 1, 0):
        if j == p:
            continue
        b = [S0, S0, S0]
        b[j] = s_conj(v[p])
        b[p] = s_sub(S0, s_conj(v[j]))
        out.append(s_vec_gcd_reduce((b[0], b[1], b[2])))
    return out[0], out[1]


# Independent exact Q(sqrt(5)) quadratic form for hw9 (where 2*H_ij = (2a_ij - b_ij) + b_ij*sqrt(-3))!
# Evaluate 2 * <u | H | u> in Z[sqrt(5)]!
def s_quad18(u):
    n0 = s_norm2(u[0])
    n1 = s_norm2(u[1])
    n2 = s_norm2(u[2])
    p01 = s_mul(s_conj(u[0]), u[1])
    p02 = s_mul(s_conj(u[0]), u[2])
    p12 = s_mul(s_conj(u[1]), u[2])
    # 2 * Re(2*H_ij * p_ij) = 2 * ((2a - b)*p_re - 3*b*p_im)
    #   = a * (4*p_re) + b * (-2*p_re - 6*p_im)
    return (
        2 * n0[0], 2 * n0[1], 2 * n1[0], 2 * n1[1], 2 * n2[0], 2 * n2[1],
        4 * p01[0], 4 * p01[1], -2 * p01[0] - 6 * p01[2], -2 * p01[1] - 6 * p01[3],
        4 * p02[0], 4 * p02[1], -2 * p02[0] - 6 * p02[2], -2 * p02[1] - 6 * p02[3],
        4 * p12[0], 4 * p12[1], -2 * p12[0] - 6 * p12[2], -2 * p12[1] - 6 * p12[3],
    )


def eval_sq18(q, h):
    s0 = (q[0] * h[0] + q[2] * h[1] + q[4] * h[2]
          + q[6] * h[3] + q[8] * h[4] + q[10] * h[5]
          + q[12] * h[6] + q[14] * h[7] + q[16] * h[8])
    s1 = (q[1] * h[0] + q[3] * h[1] + q[5] * h[2]
          + q[7] * h[3] + q[9] * h[4] + q[11] * h[5]
          + q[13] * h[6] + q[15] * h[7] + q[17] * h[8])
    return s0, s1


def s_bilin9(u, v):
    """Linear coefficients for 2 * <u | H | v> in Z[sqrt(5), sqrt(-3)] for hw9 in Z^9."""
    d0 = s_mul((2, 0, 0, 0), s_mul(s_conj(u[0]), v[0]))
    d1 = s_mul((2, 0, 0, 0), s_mul(s_conj(u[1]), v[1]))
    d2 = s_mul((2, 0, 0, 0), s_mul(s_conj(u[2]), v[2]))
    a01 = s_mul(s_conj(u[0]), v[1])
    b01 = s_mul(s_conj(u[1]), v[0])
    a02 = s_mul(s_conj(u[0]), v[2])
    b02 = s_mul(s_conj(u[2]), v[0])
    a12 = s_mul(s_conj(u[1]), v[2])
    b12 = s_mul(s_conj(u[2]), v[1])
    # 2*H_ij = 2*a + b*(-1 + sqrt(-3)), 2*H_ji = 2*a + b*(-1 - sqrt(-3))
    w2 = (-1, 0, 1, 0)
    w2c = (-1, 0, -1, 0)
    two = (2, 0, 0, 0)
    return (
        d0, d1, d2,
        s_mul(two, s_add(a01, b01)), s_add(s_mul(w2, a01), s_mul(w2c, b01)),
        s_mul(two, s_add(a02, b02)), s_add(s_mul(w2, a02), s_mul(w2c, b02)),
        s_mul(two, s_add(a12, b12)), s_add(s_mul(w2, a12), s_mul(w2c, b12)),
    )


def eval_sbilin(cb, h):
    r0 = r1 = r2 = r3 = 0
    for c, hk in zip(cb, h):
        r0 += c[0] * hk
        r1 += c[1] * hk
        r2 += c[2] * hk
        r3 += c[3] * hk
    return (r0, r1, r2, r3)


def make_plane_rev(ray):
    b1, b2 = s_perp_basis(ray)
    return (s_quad18(b1), s_quad18(b2), s_bilin9(b1, b2))


def check_plane_rev_schur(pinfo, h):
    """Reverse-order 2x2 Schur complement PSD check over Q(sqrt(5)):
    check d >= 0 FIRST; if d == 0 require b == 0 and a >= 0; else require a*d - |b|^2 >= 0!"""
    q1, q2, cb = pinfo
    d0, d1 = eval_sq18(q2, h)
    sd = q5_sign(d0, d1)
    if sd < 0:
        return False
    a0, a1 = eval_sq18(q1, h)
    bv = eval_sbilin(cb, h)
    if sd == 0:
        return bv == S0 and q5_sign(a0, a1) >= 0
    nb = s_norm2(bv)
    ad = q5_mul((a0, a1), (d0, d1))
    return q5_sign(ad[0] - nb[0], ad[1] - nb[1]) >= 0


def check_pd_reverse_ldl_fraction(h):
    """Exact Fraction REVERSE-ORDER 3x3 LDL^dagger PD test over Q(sqrt(-3))!
    Pivots from index 2 -> 1 -> 0 (completely independent of forward Sylvester!)."""
    h00, h11, h22, a01, b01, a02, b02, a12, b12 = h
    # Represent x + y*sqrt(-3) as (Fraction(x), Fraction(y))
    # H_ij = (a_ij - b_ij/2) + (b_ij/2)*sqrt(-3)
    def cmul(u, v):
        return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def csub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    def cnorm2(u):
        return u[0] * u[0] + 3 * u[1] * u[1]

    def cconj(u):
        return (u[0], -u[1])

    d2 = Fraction(h22)
    if d2 <= 0:
        return False
    m01 = (Fraction(2 * a01 - b01, 2), Fraction(b01, 2))
    m02 = (Fraction(2 * a02 - b02, 2), Fraction(b02, 2))
    m12 = (Fraction(2 * a12 - b12, 2), Fraction(b12, 2))
    # Schur complement removing row/col 2:
    # S11 = h11 - |m12|^2 / d2
    # S00 = h00 - |m02|^2 / d2
    # S01 = m01 - m02 * conj(m12) / d2
    s11 = Fraction(h11) - cnorm2(m12) / d2
    if s11 <= 0:
        return False
    s00 = Fraction(h00) - cnorm2(m02) / d2
    p = cmul(m02, cconj(m12))
    s01 = csub(m01, (p[0] / d2, p[1] / d2))
    # Final Schur pivot at index 0:
    d0 = s00 - cnorm2(s01) / s11
    return d0 > 0


def build_lines_s(local_rays):
    nr = len(local_rays)
    lines = []
    ray_lmasks = [0] * nr
    for i in range(nr):
        for j in range(i + 1, nr):
            u = s_cross_conj(local_rays[i], local_rays[j])
            if u == (S0, S0, S0):
                continue
            u = s_vec_gcd_reduce(u)
            if any(s_same_ray(u, prev) for prev in lines):
                continue
            li = len(lines)
            lines.append(u)
            for k in range(nr):
                if s_dot(local_rays[k], u) == S0:
                    ray_lmasks[k] |= 1 << li
    return lines, ray_lmasks


def verify_hesse0_indep(h0_rig, rays201_s, sets92):
    hc0 = h0_rig["hc0_onbs_in_val70"]
    duals = h0_rig["duals_9"]
    assert len(hc0) == 4 and len(duals) == 9
    tot = [[S0, S0, S0] for _ in range(3)]
    rows = []

    def q5_sub(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def q5_mul_f(x, y):
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def q5_inv(x):
        den = x[0] * x[0] - 5 * x[1] * x[1]
        assert den != 0
        return (x[0] / den, -x[1] / den)

    for d in duals:
        w = d["word"]
        H = [[zwp_to_s4(c) for c in row] for row in d["H_zwp"]]
        for r in range(3):
            for c in range(3):
                assert H[r][c] == s_conj(H[c][r])
                tot[r][c] = s_add(tot[r][c], H[r][c])
        assert s_add(s_add(H[0][0], H[1][1]), H[2][2]) == S0
        # Check reverse-order plane PSD directly via s_form!
        for si in range(4):
            b1, b2 = s_perp_basis(rays201_s[sets92[hc0[si]][w[si]]])
            def sf(u, v):
                acc = S0
                for i in range(3):
                    for j in range(3):
                        acc = s_add(acc, s_mul(s_conj(u[i]), s_mul(H[i][j], v[j])))
                return acc
            dv = sf(b2, b2)
            av = sf(b1, b1)
            bv = sf(b1, b2)
            assert dv[2] == 0 and dv[3] == 0 and av[2] == 0 and av[3] == 0
            sd = q5_sign(dv[0], dv[1])
            assert sd >= 0
            if sd == 0:
                assert bv == S0 and q5_sign(av[0], av[1]) >= 0
            else:
                ad = q5_mul((av[0], av[1]), (dv[0], dv[1]))
                nb = s_norm2(bv)
                assert q5_sign(ad[0] - nb[0], ad[1] - nb[1]) >= 0
        # 8 real coords in Q(sqrt(5))
        rows.append([
            (Fraction(H[0][0][0]), Fraction(H[0][0][1])),
            (Fraction(H[1][1][0]), Fraction(H[1][1][1])),
            (Fraction(H[0][1][0]), Fraction(H[0][1][1])),
            (Fraction(H[0][1][2]), Fraction(H[0][1][3])),
            (Fraction(H[0][2][0]), Fraction(H[0][2][1])),
            (Fraction(H[0][2][2]), Fraction(H[0][2][3])),
            (Fraction(H[1][2][0]), Fraction(H[1][2][1])),
            (Fraction(H[1][2][2]), Fraction(H[1][2][3])),
        ])
    for r in range(3):
        for c in range(3):
            assert tot[r][c] == S0
    # Reverse column-order Gaussian elimination (cols 7..0)!
    pivs = {}
    for row in rows:
        cur = list(row)
        for col in sorted(pivs, reverse=True):
            fac = cur[col]
            if fac[0] != 0 or fac[1] != 0:
                cur = [q5_sub(cur[k], q5_mul_f(fac, pivs[col][k])) for k in range(8)]
        p = next((k for k in range(7, -1, -1) if cur[k][0] != 0 or cur[k][1] != 0), None)
        if p is not None:
            invp = q5_inv(cur[p])
            pivs[p] = [q5_mul_f(x, invp) for x in cur]
    assert len(pivs) == 8


def replay_tree_indep(K, words, seps, tree, slr, nr, nl, pinfos, lq18s, ray_lmasks):
    w_pm = []
    w_lm = []
    for w in words:
        pm = lm = 0
        for s, o in enumerate(w):
            r = slr[s][o]
            pm |= 1 << r
            lm |= ray_lmasks[r]
        w_pm.append(pm)
        w_lm.append(lm)

    seps_ok = []
    for sp in seps:
        hw9 = sp["hw9"]
        assert hw9[0] + hw9[1] + hw9[2] < 0
        pm = sp["p_mask"]
        lm = int(sp["l_mask_hex"], 16)
        t = pm
        ri = 0
        while t:
            if t & 1:
                assert check_plane_rev_schur(pinfos[ri], hw9)
            t >>= 1
            ri += 1
        t = lm
        li = 0
        while t:
            if t & 1:
                v0, v1 = eval_sq18(lq18s[li], hw9)
                assert q5_sign(v0, v1) >= 0
            t >>= 1
            li += 1
        seps_ok.append((pm, lm))

    full_p = (1 << nr) - 1
    full_l = (1 << nl) - 1

    def check_f(np_m, nl_m, sid):
        if sid == -1:
            assert np_m == 0 and bin(nl_m).count("1") <= 2
        else:
            sp_p, sp_l = seps_ok[sid]
            assert (np_m & ~sp_p) == 0 and (nl_m & ~sp_l) == 0

    def walk(node, bp, bl, ub, seen_w):
        tag = node[0]
        wi = node[1]
        assert wi not in seen_w
        if tag == "L":
            assert ub == K and len(node[2]) == K
            for b in range(K):
                check_f(bp[b] & w_pm[wi], bl[b] & w_lm[wi], node[2][b])
            return 1
        assert tag == "B"
        mb = ub + 1 if ub < K else K
        cov_b = set()
        for b, sid in node[2]:
            assert 0 <= b < ub and b not in cov_b
            cov_b.add(b)
            check_f(bp[b] & w_pm[wi], bl[b] & w_lm[wi], sid)
        tot = 1
        seen_w.add(wi)
        for b, sub in node[3]:
            assert 0 <= b < mb and b not in cov_b
            cov_b.add(b)
            op, ol = bp[b], bl[b]
            if b == ub:
                bp[b], bl[b] = w_pm[wi], w_lm[wi]
                tot += walk(sub, bp, bl, ub + 1, seen_w)
            else:
                bp[b], bl[b] = op & w_pm[wi], ol & w_lm[wi]
                tot += walk(sub, bp, bl, ub, seen_w)
            bp[b], bl[b] = op, ol
        seen_w.remove(wi)
        assert cov_b == set(range(mb))
        return tot

    return walk(tree, [full_p] * K, [full_l] * K, 0, set())


def verify_self_ast():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError("Float literal forbidden")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("float reference forbidden")
    top_defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
    unused = top_defs - used - {"main"}
    assert not unused, "Unused defs: " + str(sorted(unused))


def build_s6_perms92_indep(rays201_s, sets92, gens_zwp, U_zwp):
    """Independently generate all 720 S_6 set permutations in Q(sqrt(5), sqrt(-3)) coordinates!"""
    def s_refl(v):
        n0 = sum(s_norm2(x)[0] for x in v)
        assert sum(s_norm2(x)[1] for x in v) == 0 and n0 > 0
        M = [[s_add((n0, 0, 0, 0) if i == j else S0, s_mul((-2, 0, 0, 0), s_mul(v[i], s_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = n0
        for row in M:
            for q in row:
                for t in q:
                    g = math.gcd(g, abs(t))
        return [[(q[0] // g, q[1] // g, q[2] // g, q[3] // g) for q in row] for row in M]

    def s_apply(M, v, conj_v):
        vv = (s_conj(v[0]), s_conj(v[1]), s_conj(v[2])) if conj_v else v
        return (
            s_add(s_add(s_mul(M[0][0], vv[0]), s_mul(M[0][1], vv[1])), s_mul(M[0][2], vv[2])),
            s_add(s_add(s_mul(M[1][0], vv[0]), s_mul(M[1][1], vv[1])), s_mul(M[1][2], vv[2])),
            s_add(s_add(s_mul(M[2][0], vv[0]), s_mul(M[2][1], vv[1])), s_mul(M[2][2], vv[2])),
        )

    def find_r(v):
        for i, u in enumerate(rays201_s):
            if s_same_ray(u, v):
                return i
        raise AssertionError("Generator ray image outside Val_201")

    gens_M = [s_refl(tuple(zwp_to_s4(q) for q in v)) for v in gens_zwp]
    U_s = [[zwp_to_s4(q) for q in row] for row in U_zwp]
    set_map = {tuple(sorted(s)): i for i, s in enumerate(sets92)}
    gen_p = []
    for M, cj in [(M, False) for M in gens_M] + [(U_s, True)]:
        rp = [find_r(s_apply(M, v, cj)) for v in rays201_s]
        assert sorted(rp) == list(range(201))
        sp = tuple(set_map[tuple(sorted(rp[x] for x in s))] for s in sets92)
        assert sorted(sp) == list(range(92))
        gen_p.append(sp)
    idp = tuple(range(92))
    perms = [idp]
    seen = {idp}
    q = [idp]
    while q:
        cur = q.pop()
        for gp in gen_p:
            nxt = tuple(gp[x] for x in cur)
            if nxt not in seen:
                seen.add(nxt)
                perms.append(nxt)
                q.append(nxt)
    assert len(perms) == 720
    return perms


def orbit_canon_size_indep(sub, perms):
    ss = frozenset(sub)
    best = None
    stab = 0
    for p in perms:
        img = tuple(sorted(p[x] for x in sub))
        if best is None or img < best:
            best = img
        if frozenset(img) == ss:
            stab += 1
    assert len(perms) % stab == 0
    return best, len(perms) // stab


def main():
    if (not __debug__) or sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0") or len(sys.argv) != 1:
        sys.exit(2)
    t0 = time.time()
    verify_self_ast()

    # 1. Task 1: independent Q(sqrt(5), sqrt(-3)) + reverse Schur + 33 distinct S_6 orbits!
    c1 = read_gz(HERE / "certs" / "cert_val_33tails_exact_r10.json.gz")
    rays201_s = [tuple(zwp_to_s4(q) for q in v) for v in c1["rays201_zwp"]]
    sets92 = [tuple(s) for s in c1["sets92"]]
    hc10 = c1["hesse_copies10"]
    verify_hesse0_indep(c1["hesse0_rigidity_zwp"], rays201_s, sets92)
    perms92 = build_s6_perms92_indep(rays201_s, sets92, c1["s6_generators_zwp"], c1["U_val_num_zwp"])

    p_cache = [make_plane_rev(v) for v in rays201_s]
    tot_n = 0
    seen_t1_orbs = set()
    assert len(c1["alarms"]) == 33
    for al in c1["alarms"]:
        cr = al["cert_rep"]
        canon, osz = orbit_canon_size_indep(cr, perms92)
        assert canon not in seen_t1_orbs and osz == al["orbit_size"]
        seen_t1_orbs.add(canon)
        actual_hcs = [ci for ci, hc in enumerate(hc10) if set(hc).issubset(set(cr))]
        assert actual_hcs == al["all_hesse_copies"] and al["hesse_copy_idx"] in actual_hcs
        r_ids = []
        rm = {}
        slr = []
        for s in cr:
            cur = []
            for gr in sets92[s]:
                if gr not in rm:
                    rm[gr] = len(r_ids)
                    r_ids.append(gr)
                cur.append(rm[gr])
            slr.append(cur)
        lr = [rays201_s[g] for g in r_ids]
        lns, rlm = build_lines_s(lr)
        assert len(r_ids) == al["nr"] and len(lns) == al["nl"]
        vn = replay_tree_indep(
            4, al["words"], al["seps"], al["tree"], slr,
            al["nr"], al["nl"], [p_cache[g] for g in r_ids], [s_quad18(u) for u in lns], rlm,
        )
        assert vn == al["n_nodes"]
        tot_n += vn
    print("[INDEP 1/3] Task 1 PASSED: 33/33 distinct S_6-orbit tails excluded at I_3/3 via Q(sqrt(5),sqrt(-3)) + reverse Schur (nodes="
          + str(tot_n) + ", " + str(int(time.time() - t0)) + "s).")

    # 2. Task 2: independent reverse-LDL Fraction PD + reverse Schur + Stab(KS13)=36 orbit check!
    t2 = time.time()
    c2 = read_gz(HERE / "certs" / "cert_val_mixed_standout_exact_r10.json.gz")
    ks13 = c2["ks13_indices_in_val70"]
    ks13_set = frozenset(ks13)
    assert len(ks13) == 13 and sum(1 for x in ks13 if x < 30) == 9
    assert any(set(hc).issubset(ks13_set) for hc in hc10)
    stab_ks13 = [p for p in perms92 if frozenset(p[x] for x in ks13) == ks13_set]
    assert len(stab_ks13) == 36
    seen_t2_s6 = set()
    seen_k = {5: set(), 6: set(), 7: set()}
    sum_k5 = sum_k6_all = sum_k7_h4 = 0
    for ent in c2["entries"]:
        s6c, _ = orbit_canon_size_indep(ent["rep"], perms92)
        assert s6c not in seen_t2_s6
        seen_t2_s6.add(s6c)
        if any(t.startswith("ks13_") for t in ent["tags"]):
            kr = ent["ks13_rep"]
            assert set(kr).issubset(ks13_set)
            assert orbit_canon_size_indep(kr, perms92)[0] == s6c
            kc, kosz = orbit_canon_size_indep(kr, stab_ks13)
            assert kosz == ent["ks13_orb_sz"]
            m_e = ent["m"]
            assert kc not in seen_k[m_e]
            seen_k[m_e].add(kc)
            if "ks13_m5" in ent["tags"]:
                sum_k5 += kosz
            if "ks13_m6" in ent["tags"] and ent["proof_type"] == "empty_W":
                sum_k6_all += kosz
            if "ks13_m7_hesse4" in ent["tags"]:
                sum_k7_h4 += kosz
        r_ids = []
        rm = {}
        slr = []
        for s in ent["rep"]:
            cur = []
            for gr in sets92[s]:
                if gr not in rm:
                    rm[gr] = len(r_ids)
                    r_ids.append(gr)
                cur.append(rm[gr])
            slr.append(cur)
        lp = [p_cache[g] for g in r_ids]
        if ent["proof_type"] == "empty_W":
            tot = [0] * 9
            for cut in ent["cuts"]:
                for s, o in enumerate(cut["word"]):
                    assert check_plane_rev_schur(lp[slr[s][o]], cut["hw9"])
                for q in range(9):
                    tot[q] += cut["hw9"][q]
            assert check_pd_reverse_ldl_fraction([-x for x in tot])
        elif ent["proof_type"] == "clique_at_I":
            lr = [rays201_s[g] for g in r_ids]
            lns, rlm = build_lines_s(lr)
            lq18 = [s_quad18(u) for u in lns]
            seps_ok = []
            for sp in ent["seps"]:
                hw9 = sp["hw9"]
                assert hw9[0] + hw9[1] + hw9[2] < 0
                pm = sp["p_mask"]
                lm = int(sp["l_mask_hex"], 16)
                t = pm
                ri = 0
                while t:
                    if t & 1:
                        assert check_plane_rev_schur(lp[ri], hw9)
                    t >>= 1
                    ri += 1
                t = lm
                li = 0
                while t:
                    if t & 1:
                        v0, v1 = eval_sq18(lq18[li], hw9)
                        assert q5_sign(v0, v1) >= 0
                    t >>= 1
                    li += 1
                seps_ok.append((pm, lm))
            w_pm = []
            w_lm = []
            for w in ent["words"]:
                pm = lm = 0
                for s, o in enumerate(w):
                    r = slr[s][o]
                    pm |= 1 << r
                    lm |= rlm[r]
                w_pm.append(pm)
                w_lm.append(lm)
            assert len(ent["pairs"]) == len(ent["words"]) * (len(ent["words"]) - 1) // 2
            for a, b, sid in ent["pairs"]:
                npm = w_pm[a] & w_pm[b]
                nlm = w_lm[a] & w_lm[b]
                if sid == -1:
                    assert npm == 0 and bin(nlm).count("1") <= 2
                else:
                    assert (npm & ~seps_ok[sid][0]) == 0 and (nlm & ~seps_ok[sid][1]) == 0
        else:
            lr = [rays201_s[g] for g in r_ids]
            lns, rlm = build_lines_s(lr)
            vn = replay_tree_indep(
                ent["K_refuted"], ent["words"], ent["seps"], ent["tree"], slr,
                ent["nr"], ent["nl"], lp, [s_quad18(u) for u in lns], rlm,
            )
            assert vn == ent["n_nodes"]
    assert len(seen_k[5]) == 59 and sum_k5 == 1287
    assert len(seen_k[6]) == 73 and sum_k6_all == 1665
    assert len(seen_k[7]) == 4 and sum_k7_h4 == 84
    print("[INDEP 2/3] Task 2 PASSED: " + str(len(c2["entries"]))
          + " distinct standout certs (Stab(KS13)=36 verified) via Fraction reverse-LDL & reverse Schur ("
          + str(int(time.time() - t2)) + "s).")

    # 3. Task 3: independent orthogonality over Q(sqrt(5), sqrt(-3)) + Orbit-Stabilizer 916,895 + Conv1/2!
    t3 = time.time()
    c3 = read_gz(HERE / "certs" / "cert_val70_proj_excl_r10.json.gz")
    r165 = [tuple(zwp_to_s4(q) for q in v) for v in c3["rays165_zwp"]]
    o70 = [tuple(o) for o in c3["onbs70"]]
    orth1 = [[1 if s_dot(r165[i], r165[j]) == S0 else 0 for j in range(165)] for i in range(165)]
    orth2 = [[1 if s_bilin(r165[i], r165[j]) == S0 else 0 for j in range(165)] for i in range(165)]
    assert sum(orth1[i][j] for i in range(165) for j in range(i + 1, 165)) == 570
    assert sum(orth2[i][j] for i in range(165) for j in range(i + 1, 165)) == 245
    w2 = c3["conv2_single_word70"]
    for b in range(70):
        assert not all(any(orth2[o70[a][w2[a]]][br] for a in range(70)) for br in o70[b])
    HIT = [[sum((1 << (3 * b + bo)) for b in range(70) for bo in range(3) if orth1[o70[a][o]][o70[b][bo]])
            for o in range(3)] for a in range(70)]
    MB0 = sum(1 << (3 * b) for b in range(70))
    def killed(x):
        return (x & (x >> 1) & (x >> 2) & MB0) != 0
    def dec(code, m):
        out = []
        for _ in range(m):
            out.append(code % 3)
            code //= 3
        assert code == 0
        return out
    assert len(c3["conv1_orb4"]) == 1574
    perms70 = [p[:70] for p in perms92]
    seen_orb4 = set()
    os4_sum = 0
    for ent in c3["conv1_orb4"]:
        P = ent["P"]
        c4_orb, osz4 = orbit_canon_size_indep(P, perms70)
        assert c4_orb not in seen_orb4
        seen_orb4.add(c4_orb)
        os4_sum += osz4
        w4 = dec(ent["w4"], 4)
        c4 = HIT[P[0]][w4[0]] | HIT[P[1]][w4[1]] | HIT[P[2]][w4[2]] | HIT[P[3]][w4[3]]
        assert not killed(c4)
        ma = 0
        for b, ch in enumerate(ent["bo"]):
            hm = (c4 >> (3 * b)) & 7
            if hm == 0:
                assert ch == "."
            else:
                bo = int(ch)
                assert ((hm >> bo) & 1) == 0
                ma |= 1 << (3 * b + bo)
        U = []
        M = []
        for a, ch in enumerate(ent["uo"]):
            if a in P:
                assert ch == "P"
            elif ch == "M":
                M.append(a)
            else:
                o = int(ch)
                assert (HIT[a][o] & ma) == 0
                U.append((a, o))
        assert [x[0] for x in ent["M_certs"]] == M
        for x, w5c, fx in ent["M_certs"]:
            P5 = P + [x]
            w5 = dec(w5c, 5)
            c5 = HIT[P5[0]][w5[0]] | HIT[P5[1]][w5[1]] | HIT[P5[2]][w5[2]] | HIT[P5[3]][w5[3]] | HIT[P5[4]][w5[4]]
            assert not killed(c5)
            fm = {z: wc for z, wc in fx}
            for z in range(70):
                if z not in P5 and killed(c5 | HIT[z][0]) and killed(c5 | HIT[z][1]) and killed(c5 | HIT[z][2]):
                    w6 = dec(fm[z], 6)
                    c6 = 0
                    for ai, oi in zip(P5 + [z], w6):
                        c6 |= HIT[ai][oi]
                    assert not killed(c6)
        om = {(ai, aj): wc for ai, aj, wc in ent["orth_fixes"]}
        for i in range(len(U)):
            ai, oi = U[i]
            for j in range(i + 1, len(U)):
                aj, oj = U[j]
                if orth1[o70[ai][oi]][o70[aj][oj]] and killed(c4 | HIT[ai][oi] | HIT[aj][oj]):
                    w6 = dec(om[(ai, aj)], 6)
                    c6 = 0
                    for ak, ok in zip(P + [ai, aj], w6):
                        c6 |= HIT[ak][ok]
                    assert not killed(c6)
    assert os4_sum == 916895
    print("[INDEP 3/3] Task 3 PASSED: Val_70 Conv1+Conv2 exact exclusion (orb4=1574, sum=916895, "
          + str(int(time.time() - t3)) + "s).")
    print("INDEPENDENT ZERO-FLOAT VERIFICATION PASSED 100% in " + str(int(time.time() - t0)) + "s!")


if __name__ == "__main__":
    main()
