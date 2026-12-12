#!/usr/bin/env python3
"""Independent ZERO-SHARED-IMPORT exact skeptic verifier (Python 3.9+ standard
library ONLY, ZERO floats) operating in the Eisenstein ring Z[omega] and field
Q(omega) (omega = exp(2 pi i / 3), omega^2 = -1 - omega, sqrt(-3) = 1 + 2*omega).

Cross-checks verify_e57_allstate_zsqrt3.py with completely separate algebra & PD tests:
  - Ring isomorphism: p + q*sqrt(-3) -> (p + q) + (2*q)*omega in Z[omega].
  - Explicit 3x3 Hermitian Eisenstein matrix arithmetic (no precomputed quad_vec9).
  - Reverse-axis orthogonal plane bases + Schur-complement exact Fraction PSD test.
  - Exact rational Hermitian L D L^dag diagonal pivot check (d0 > 0, d1 > 0, d2 > 0)
    over Q(omega) instead of Sylvester's closed-form determinant formula.
  - Independent construction of E57 (57 rays, 22 bases, 489 lines), exact Q(omega)
    completeness of all 12 Titov 4-outcome Hesse POVMs, G432 (order 432), and
    Stab(Titov-12) (order 108), plus explicit 3x3 matrix conjugation U^dag F U
    for optional Voronoi stabilizer cuts.
  - Rejects python3 -O; runs built-in LDL^T boundary sanity checks on startup.

Run:
  python3 -B independent_verify_zw.py bundle1.json.gz [...]
"""
import gzip
import itertools
import json
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

E0 = (0, 0)
E1 = (1, 0)
# Units of Z[omega]: 1, -w^2=1+w, w, -1, w^2=-1-w, -w  (zeta_6^k, k=0..5)
ZETA6 = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def chk(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int


# ---- Exact Eisenstein arithmetic: (a, b) <-> a + b*omega ----
def ea(x, y):
    return (x[0] + y[0], x[1] + y[1])


def es(x, y):
    return (x[0] - y[0], x[1] - y[1])


def em(x, y):
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c - b*d)


def ec(x):
    return (x[0] - x[1], -x[1])


def en(x):
    # |a + b*w|^2 = a^2 - a*b + b^2
    return x[0]*x[0] - x[0]*x[1] + x[1]*x[1]


def z3_to_zw(p, q):
    """p + q*sqrt(-3) = p + q*(1 + 2*omega) = (p + q) + (2*q)*omega."""
    return (p + q, 2 * q)


def hdot(u, v):
    return ea(ea(em(ec(u[0]), v[0]), em(ec(u[1]), v[1])), em(ec(u[2]), v[2]))


def perp_c(u, v):
    c0 = es(em(u[1], v[2]), em(u[2], v[1]))
    c1 = es(em(u[2], v[0]), em(u[0], v[2]))
    c2 = es(em(u[0], v[1]), em(u[1], v[0]))
    return (ec(c0), ec(c1), ec(c2))


def same_ray(u, v):
    return perp_c(u, v) == (E0, E0, E0)


def mat_from_z9(hi):
    chk(isinstance(hi, list) and len(hi) == 9 and all(is_int(x) for x in hi), "not Z^9")
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    e01 = z3_to_zw(x01, y01)
    e02 = z3_to_zw(x02, y02)
    e12 = z3_to_zw(x12, y12)
    return (
        ((h0, 0), e01, e02),
        (ec(e01), (h1, 0), e12),
        (ec(e02), ec(e12), (h2, 0)),
    )


def sesq_zw(u, M, v):
    """Exact u^dag M v in Z[omega] (explicit 3x3 Hermitian matrix arithmetic, inlined)."""
    (u0a, u0b), (u1a, u1b), (u2a, u2b) = u
    (v0a, v0b), (v1a, v1b), (v2a, v2b) = v
    ((m00a, m00b), (m01a, m01b), (m02a, m02b)), \
    ((m10a, m10b), (m11a, m11b), (m12a, m12b)), \
    ((m20a, m20b), (m21a, m21b), (m22a, m22b)) = M
    p0a = m00a*v0a - m00b*v0b + m01a*v1a - m01b*v1b + m02a*v2a - m02b*v2b
    p0b = m00a*v0b + m00b*(v0a - v0b) + m01a*v1b + m01b*(v1a - v1b) + m02a*v2b + m02b*(v2a - v2b)
    p1a = m10a*v0a - m10b*v0b + m11a*v1a - m11b*v1b + m12a*v2a - m12b*v2b
    p1b = m10a*v0b + m10b*(v0a - v0b) + m11a*v1b + m11b*(v1a - v1b) + m12a*v2b + m12b*(v2a - v2b)
    p2a = m20a*v0a - m20b*v0b + m21a*v1a - m21b*v1b + m22a*v2a - m22b*v2b
    p2b = m20a*v0b + m20b*(v0a - v0b) + m21a*v1b + m21b*(v1a - v1b) + m22a*v2b + m22b*(v2a - v2b)
    c0a = u0a - u0b; c0b = -u0b
    c1a = u1a - u1b; c1b = -u1b
    c2a = u2a - u2b; c2b = -u2b
    sa = c0a*p0a - c0b*p0b + c1a*p1a - c1b*p1b + c2a*p2a - c2b*p2b
    sb = c0a*p0b + c0b*(p0a - p0b) + c1a*p1b + c1b*(p1a - p1b) + c2a*p2b + c2b*(p2a - p2b)
    return (sa, sb)


def quad_zw_real(u, M):
    """Exact real u^dag M u in Z (checks imaginary omega-coeff == 0)."""
    (u0a, u0b), (u1a, u1b), (u2a, u2b) = u
    ((m00a, m00b), (m01a, m01b), (m02a, m02b)), \
    ((m10a, m10b), (m11a, m11b), (m12a, m12b)), \
    ((m20a, m20b), (m21a, m21b), (m22a, m22b)) = M
    d0 = u0a - u0b; d1 = u1a - u1b; d2 = u2a - u2b
    p0a = m00a*u0a - m00b*u0b + m01a*u1a - m01b*u1b + m02a*u2a - m02b*u2b
    p0b = m00a*u0b + m00b*d0 + m01a*u1b + m01b*d1 + m02a*u2b + m02b*d2
    p1a = m10a*u0a - m10b*u0b + m11a*u1a - m11b*u1b + m12a*u2a - m12b*u2b
    p1b = m10a*u0b + m10b*d0 + m11a*u1b + m11b*d1 + m12a*u2b + m12b*d2
    p2a = m20a*u0a - m20b*u0b + m21a*u1a - m21b*u1b + m22a*u2a - m22b*u2b
    p2b = m20a*u0b + m20b*d0 + m21a*u1b + m21b*d1 + m22a*u2b + m22b*d2
    sb = d0*p0b - u0b*(p0a - p0b) + d1*p1b - u1b*(p1a - p1b) + d2*p2b - u2b*(p2a - p2b)
    if sb != 0:
        raise ValueError("non-real Hermitian quadratic form")
    return d0*p0a + u0b*p0b + d1*p1a + u1b*p1b + d2*p2a + u2b*p2b


def plane_psd_zw(M, uv):
    u, v = uv
    a = quad_zw_real(u, M)
    if a < 0:
        return False
    b = quad_zw_real(v, M)
    if b < 0:
        return False
    ca, cb = sesq_zw(u, M, v)
    return a * b >= ca*ca - ca*cb + cb*cb


def ldlt_pd_qomega(M):
    """Exact 3x3 Hermitian L D L^dag factorization over Q(omega) using Fractions."""
    # Verify Hermiticity explicitly
    for i in range(3):
        chk(M[i][i][1] == 0, "non-real diag")
        for j in range(i + 1, 3):
            chk(M[j][i] == ec(M[i][j]), "not Hermitian")
    d0 = Fraction(M[0][0][0])
    if d0 <= 0:
        return False
    l10 = (Fraction(M[1][0][0]) / d0, Fraction(M[1][0][1]) / d0)
    l20 = (Fraction(M[2][0][0]) / d0, Fraction(M[2][0][1]) / d0)
    def fn(z):
        return z[0]*z[0] - z[0]*z[1] + z[1]*z[1]
    d1 = Fraction(M[1][1][0]) - d0 * fn(l10)
    if d1 <= 0:
        return False
    # l20 * conj(l10) in Q(omega)
    c10 = (l10[0] - l10[1], -l10[1])
    prod = (l20[0]*c10[0] - l20[1]*c10[1], l20[0]*c10[1] + l20[1]*c10[0] - l20[1]*c10[1])
    num21 = (Fraction(M[2][1][0]) - d0 * prod[0], Fraction(M[2][1][1]) - d0 * prod[1])
    l21 = (num21[0] / d1, num21[1] / d1)
    d2 = Fraction(M[2][2][0]) - d0 * fn(l20) - d1 * fn(l21)
    return d2 > 0


def mm_zw(A, B):
    return tuple(
        tuple(ea(ea(em(A[i][0], B[0][j]), em(A[i][1], B[1][j])), em(A[i][2], B[2][j])) for j in range(3))
        for i in range(3)
    )


def adj_zw(A):
    return tuple(tuple(ec(A[j][i]) for j in range(3)) for i in range(3))


def build_e57_zw():
    # Verify ring isomorphism sanity
    s3 = z3_to_zw(0, 1)
    chk(em(s3, s3) == (-3, 0), "sqrt(-3)^2 != -3")
    chk(em(ZETA6[2], ZETA6[2]) == ZETA6[4] and ea(E1, ea(ZETA6[2], ZETA6[4])) == E0, "bad omega")

    # Canonical insertion order matching search/e57_search.py
    def canon(v):
        best = None
        for u in ZETA6:
            w = (em(u, v[0]), em(u, v[1]), em(u, v[2]))
            k = 0 if w[0] != E0 else (1 if w[1] != E0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    rays, seen = [], set()
    for v in itertools.product((E0,) + ZETA6, repeat=3):
        if v == (E0, E0, E0):
            continue
        cv = canon(v)
        if cv not in seen:
            seen.add(cv)
            rays.append(cv)
    chk(len(rays) == 57, "rays != 57")

    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if hdot(rays[i], rays[j]) == E0
        for k in range(j + 1, 57) if hdot(rays[i], rays[k]) == E0 and hdot(rays[j], rays[k]) == E0
    ]
    chk(len(bases) == 22, "bases != 22")

    # Orthogonal plane bases using DIFFERENT construction (explicit pivot elimination, not cross with axes)
    planes = []
    for r in rays:
        piv = next(i for i in range(3) if r[i] != E0)
        bvs = []
        for i in range(3):
            if i == piv:
                continue
            vv = [E0, E0, E0]
            vv[i] = ec(r[piv])
            vv[piv] = (-ec(r[i])[0], -ec(r[i])[1])
            bvs.append(tuple(vv))
        u, v = bvs
        chk(hdot(r, u) == E0 and hdot(r, v) == E0 and not same_ray(u, v), "bad plane")
        planes.append((u, v))

    lines, lines_inc = [], []
    for i in range(57):
        for j in range(i + 1, 57):
            u = perp_c(rays[i], rays[j])
            chk(u != (E0, E0, E0), "zero perp")
            if not any(same_ray(u, prev) for prev in lines):
                lines.append(u)
                bm = 0
                for k, rk in enumerate(rays):
                    if hdot(u, rk) == E0:
                        bm |= 1 << k
                lines_inc.append(bm)
    chk(len(lines) == 489, "lines != 489")

    def find_r(v):
        for k, rk in enumerate(rays):
            if same_ray(v, rk):
                return k
        raise ValueError("left E57")

    # Titov-12 POVMs in Z[omega] + exact Q(omega) completeness
    roots3 = (E1, ZETA6[2], ZETA6[4])  # 1, w, w^2
    hlines = [(E1, E0, E0), (E0, E1, E0), (E0, E0, E1)]
    for b in range(3):
        for j in range(3):
            hlines.append((E1, roots3[j], roots3[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [E0, E0, E0]
                vv[i] = E1
                vv[j] = (-roots3[k][0], -roots3[k][1])
                sic.append(tuple(vv))
    hl_idx = [find_r(v) for v in hlines]
    sic_idx = [find_r(v) for v in sic]
    titov = []
    for ly in hl_idx:
        ps = [p for p in sic_idx if hdot(rays[ly], rays[p]) == E0]
        chk(len(ps) == 3, "bad Titov")
        tp = (ly, ps[0], ps[1], ps[2])
        for ri in range(3):
            for ci in range(3):
                sa = Fraction(0); sb = Fraction(0)
                for oi, r_id in enumerate(tp):
                    wt = Fraction(1) if oi == 0 else Fraction(2, 3)
                    rv = rays[r_id]
                    n2 = hdot(rv, rv)[0]
                    pr = em(rv[ri], ec(rv[ci]))
                    sa += wt * Fraction(pr[0], n2)
                    sb += wt * Fraction(pr[1], n2)
                chk(sa == (1 if ri == ci else 0) and sb == 0, "Titov incomplete in Q(w)")
        titov.append(tp)

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    g_mats, g_rperms, g_bperms, t_group = [], [], [], []
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                diag = (E1, ZETA6[ai], ZETA6[bi])
                for cjf in (False, True):
                    U = tuple(tuple(diag[c] if c == perm[r] else E0 for c in range(3)) for r in range(3))
                    chk(mm_zw(adj_zw(U), U) == ((E1, E0, E0), (E0, E1, E0), (E0, E0, E1)), "U not unitary")
                    rp = tuple(
                        find_r(tuple(em(diag[perm[j]], ec(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g_mats.append((U, cjf))
                    g_rperms.append(rp)
                    g_bperms.append(bp)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        t_group.append((bp, tuple(ti)))
    chk(len(set(g_bperms)) == 432 and len(t_group) == 108, "bad group sizes")
    return rays, bases, titov, planes, lines, lines_inc, g_mats, g_rperms, g_bperms, t_group


def verify_voronoi_zw(g_mats, g_rperms, sgr, proof):
    hf, hs = "voronoi_F" in proof, "sym_cuts" in proof
    chk(hf == hs, "voronoi key mismatch")
    if not hs:
        return []
    Fm = mat_from_z9(proof["voronoi_F"])
    scuts = proof["sym_cuts"]
    chk(isinstance(scuts, list) and len(scuts) >= 1, "bad sym_cuts")
    sset = {frozenset(s) for s in sgr}
    out = []
    for item in scuts:
        chk(isinstance(item, list) and len(item) == 3, "bad sym item")
        gi, div, hi = item
        chk(is_int(gi) and 0 <= gi < 432 and is_int(div) and div > 0, "bad gi/div")
        rp = g_rperms[gi]
        chk(all(frozenset(rp[r] for r in s) in sset for s in sgr), "g not in Stab")
        U, cjf = g_mats[gi]
        # Exact conjugation U^dag F U in Z[omega] (entrywise conjugate if antiunitary)
        A = mm_zw(adj_zw(U), mm_zw(Fm, U))
        if cjf:
            A = tuple(tuple(ec(A[r][c]) for c in range(3)) for r in range(3))
        Hm = mat_from_z9(hi)
        for r in range(3):
            for c in range(3):
                lhs = (div * Hm[r][c][0], div * Hm[r][c][1])
                rhs = (4 * Fm[r][c][0] - 4 * A[r][c][0], 4 * Fm[r][c][1] - 4 * A[r][c][1])
                chk(lhs == rhs, "Voronoi matrix mismatch in Z[omega]")
        out.append(hi)
    return out


def can_match_perm(pms, bins):
    k = len(pms)
    nb = len(bins)
    if k > nb:
        return False
    if k == 1:
        p0 = pms[0]
        for b in bins:
            if (b & ~p0) == 0:
                return True
        return False
    if k == 2:
        p0, p1 = pms
        for i in range(nb):
            if (bins[i] & ~p0) == 0:
                for j in range(nb):
                    if j != i and (bins[j] & ~p1) == 0:
                        return True
        return False
    for perm in itertools.permutations(range(nb), k):
        if all((bins[perm[i]] & ~pms[i]) == 0 for i in range(k)):
            return True
    return False


def verify_proof_zw(ctx, sgr, expected_K, proof):
    rays, bases, titov, planes, lines, lines_inc, g_mats, g_rperms, _, _ = ctx
    chk(isinstance(proof, dict) and "type" in proof, "bad proof")
    pt = proof["type"]

    def chk_w(w):
        chk(isinstance(w, list) and len(w) == len(sgr)
            and all(is_int(o) and 0 <= o < len(s) for o, s in zip(w, sgr)), "bad word")

    if pt == "empty_W":
        chk(set(proof.keys()) == {"type", "cuts"}, "bad empty_W keys")
        cuts = proof["cuts"]
        chk(isinstance(cuts, list) and len(cuts) >= 1, "empty cuts")
        M9 = [0] * 9
        for item in cuts:
            chk(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            chk_w(w)
            Hm = mat_from_z9(hi)
            for o, s in zip(w, sgr):
                chk(plane_psd_zw(Hm, planes[s[o]]), "empty_W plane fail")
            for k in range(9):
                M9[k] -= hi[k]
        chk(ldlt_pd_qomega(mat_from_z9(M9)), "empty_W LDL^T fail")
        return "empty_W", 0, 0

    elif pt == "clique":
        ak = {"type", "K", "words", "cuts", "pairs"}
        chk(set(proof.keys()) in (ak, ak | {"voronoi_F", "sym_cuts"}), "bad clique keys")
        K = proof["K"]
        chk(is_int(K) and K == expected_K, "bad K")
        used = sorted({r for s in sgr for r in s})
        umask = sum(1 << r for r in used)
        loc_l = [(lines[gi], lines_inc[gi] & umask) for gi in range(489) if bin(lines_inc[gi] & umask).count("1") >= 2]
        words = proof["words"]
        chk(isinstance(words, list) and len(words) == K + 1, "bad clique words")
        for w in words:
            chk_w(w)
        chk(len({tuple(w) for w in words}) == K + 1, "dup clique word")
        rmasks = []
        for w in words:
            rm = 0
            for o, s in zip(w, sgr):
                rm |= 1 << s[o]
            rmasks.append(rm)
        cut_his = []
        chk(isinstance(proof["cuts"], list), "bad clique cuts")
        for item in proof["cuts"]:
            chk(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            chk_w(w)
            Hm = mat_from_z9(hi)
            for o, s in zip(w, sgr):
                chk(plane_psd_zw(Hm, planes[s[o]]), "cut plane fail")
            cut_his.append(hi)
        cut_his.extend(verify_voronoi_zw(g_mats, g_rperms, sgr, proof))
        pairs = proof["pairs"]
        chk(isinstance(pairs, list) and len(pairs) == (K + 1) * K // 2, "bad pairs len")
        seen_p = set()
        for pitem in pairs:
            chk(isinstance(pitem, list) and len(pitem) == 4, "bad pair item")
            i, j, hi, cp = pitem
            chk(is_int(i) and is_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p and isinstance(cp, list), "bad pair")
            seen_p.add((i, j))
            Hm = mat_from_z9(hi)
            ri, rj = rmasks[i], rmasks[j]
            for lv, inc in loc_l:
                if (inc & ri) and (inc & rj):
                    chk(quad_zw_real(lv, Hm) >= 0, "pair line < 0")
            for r in used:
                if ((ri & rj) >> r) & 1:
                    chk(plane_psd_zw(Hm, planes[r]), "pair plane fail")
            M9 = [-x for x in hi]
            used_c = set()
            for citem in cp:
                chk(isinstance(citem, list) and len(citem) == 2, "bad cut ref item")
                ci, cc = citem
                chk(is_int(ci) and 0 <= ci < len(cut_his) and ci not in used_c and is_int(cc) and cc > 0, "bad cut ref")
                used_c.add(ci)
                ch = cut_his[ci]
                for k in range(9):
                    M9[k] -= cc * ch[k]
            chk(ldlt_pd_qomega(mat_from_z9(M9)), "pair LDL^T fail")
        return "clique", 0, 0

    elif pt == "tree":
        ak = {"type", "K", "words", "cuts", "prunes", "tree"}
        chk(set(proof.keys()) in (ak, ak | {"voronoi_F", "sym_cuts"}), "bad tree keys")
        K = proof["K"]
        chk(is_int(K) and K == expected_K, "bad K")
        used = sorted({r for s in sgr for r in s})
        nr = len(used)
        g2l = {r: i for i, r in enumerate(used)}
        umask = sum(1 << r for r in used)
        loc_g = [gi for gi in range(489) if bin(lines_inc[gi] & umask).count("1") >= 2]
        nl = len(loc_g)
        loc_lv = [lines[gi] for gi in loc_g]
        loc_inc = []
        for gi in loc_g:
            lm = 0; x = lines_inc[gi] & umask
            while x:
                lb = x & -x; lm |= 1 << g2l[lb.bit_length() - 1]; x ^= lb
            loc_inc.append(lm)
        loc_pl = [planes[r] for r in used]
        words = proof["words"]
        chk(isinstance(words, list) and len(words) >= 1, "empty words")
        for w in words:
            chk_w(w)
        chk(len({tuple(w) for w in words}) == len(words), "dup word")
        w_elig = []
        for w in words:
            rm = 0
            for o, s in zip(w, sgr):
                rm |= 1 << g2l[s[o]]
            em = rm << nl
            for li, inc in enumerate(loc_inc):
                if inc & rm:
                    em |= 1 << li
            w_elig.append(em)
        cut_his = []
        chk(isinstance(proof["cuts"], list), "bad tree cuts")
        for item in proof["cuts"]:
            chk(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            chk_w(w)
            Hm = mat_from_z9(hi)
            for o, s in zip(w, sgr):
                chk(plane_psd_zw(Hm, planes[s[o]]), "cut plane fail")
            cut_his.append(hi)
        cut_his.extend(verify_voronoi_zw(g_mats, g_rperms, sgr, proof))
        full_r = 1 << (nl + nr)
        l_full = (1 << nl) - 1
        pmasks = []
        base_M = []
        base_pd_ok = {}
        h_ok_mask = {}
        chk(isinstance(proof["prunes"], list) and len(proof["prunes"]) >= 1, "bad prunes")
        for pritem in proof["prunes"]:
            chk(isinstance(pritem, list) and len(pritem) == 3, "bad prune item")
            masks, Hs, cp = pritem
            chk(isinstance(masks, list) and 0 <= len(masks) <= K and isinstance(Hs, list) and len(Hs) == len(masks) and isinstance(cp, list), "bad prune")
            M9 = [0] * 9
            for mk, hi in zip(masks, Hs):
                chk(is_int(mk) and 0 <= mk < full_r, "mask range")
                chk(isinstance(hi, list) and len(hi) == 9 and all(type(z) is int for z in hi), "not Z^9")
                ht = tuple(hi)
                prev = h_ok_mask.get(ht, 0)
                todo_m = mk & ~prev
                if todo_m:
                    Hm = mat_from_z9(hi)
                    x = todo_m & l_full
                    if x:
                        ((m00a, m00b), (m01a, m01b), (m02a, m02b)), \
                        ((m10a, m10b), (m11a, m11b), (m12a, m12b)), \
                        ((m20a, m20b), (m21a, m21b), (m22a, m22b)) = Hm
                        while x:
                            lb = x & -x
                            (u0a, u0b), (u1a, u1b), (u2a, u2b) = loc_lv[lb.bit_length() - 1]
                            d0 = u0a - u0b; d1 = u1a - u1b; d2 = u2a - u2b
                            p0a = m00a*u0a - m00b*u0b + m01a*u1a - m01b*u1b + m02a*u2a - m02b*u2b
                            p0b = m00a*u0b + m00b*d0 + m01a*u1b + m01b*d1 + m02a*u2b + m02b*d2
                            p1a = m10a*u0a - m10b*u0b + m11a*u1a - m11b*u1b + m12a*u2a - m12b*u2b
                            p1b = m10a*u0b + m10b*d0 + m11a*u1b + m11b*d1 + m12a*u2b + m12b*d2
                            p2a = m20a*u0a - m20b*u0b + m21a*u1a - m21b*u1b + m22a*u2a - m22b*u2b
                            p2b = m20a*u0b + m20b*d0 + m21a*u1b + m21b*d1 + m22a*u2b + m22b*d2
                            if d0*p0b - u0b*(p0a - p0b) + d1*p1b - u1b*(p1a - p1b) + d2*p2b - u2b*(p2a - p2b) != 0:
                                raise ValueError("non-real Hermitian quadratic form")
                            if d0*p0a + u0b*p0b + d1*p1a + u1b*p1b + d2*p2a + u2b*p2b < 0:
                                raise ValueError("prune line < 0")
                            x ^= lb
                    x = todo_m >> nl
                    while x:
                        lb = x & -x
                        if not plane_psd_zw(Hm, loc_pl[lb.bit_length() - 1]):
                            raise ValueError("prune plane fail")
                        x ^= lb
                    h_ok_mask[ht] = prev | todo_m
                for k in range(9):
                    M9[k] -= hi[k]
            used_c = set()
            for citem in cp:
                chk(isinstance(citem, list) and len(citem) == 2, "bad cut ref item")
                ci, cc = citem
                chk(is_int(ci) and 0 <= ci < len(cut_his) and ci not in used_c and is_int(cc) and cc > 0, "bad cut ref")
                used_c.add(ci)
                ch = cut_his[ci]
                for k in range(9):
                    M9[k] -= cc * ch[k]
            pmasks.append(masks)
            base_M.append(M9)
        nw = len(words)
        stk = [(proof["tree"], 0, (), ())]
        cnt = 0; ng_cnt = 0
        used_pids = set()
        while stk:
            node, pl, bins, g_stack = stk.pop()
            chk(isinstance(node, list) and len(node) >= 2, "bad node")
            cnt += 1
            tg = node[0]
            if tg == "P":
                chk(len(node) in (2, 3) and is_int(node[1]) and 0 <= node[1] < len(pmasks), "bad P")
                pid = node[1]
                used_pids.add(pid)
                pm = pmasks[pid]
                if pm:
                    chk(len(bins) >= 1 and can_match_perm(pm, bins), "P fail")
                if len(node) == 2:
                    if pid not in base_pd_ok:
                        chk(ldlt_pd_qomega(mat_from_z9(base_M[pid])), "prune LDL^T fail")
                        base_pd_ok[pid] = True
                else:
                    gp = node[2]
                    chk(isinstance(gp, list) and len(gp) >= 1, "bad gp")
                    M9 = list(base_M[pid])
                    seen_g = set()
                    for gitem in gp:
                        chk(isinstance(gitem, list) and len(gitem) == 2, "bad gp item")
                        gi, gc = gitem
                        chk(is_int(gi) and 0 <= gi < len(g_stack) and gi not in seen_g and is_int(gc) and gc > 0, "bad gp ref")
                        seen_g.add(gi)
                        gh = g_stack[gi]
                        for k in range(9):
                            M9[k] -= gc * gh[k]
                    chk(ldlt_pd_qomega(mat_from_z9(M9)), "P g_cut LDL^T fail")
            elif tg == "G":
                chk(len(node) == 4, "bad G len")
                _, L_z9, left_sub, right_sub = node
                chk(isinstance(L_z9, list) and len(L_z9) == 9 and all(is_int(x) for x in L_z9) and any(x != 0 for x in L_z9), "bad G L_z9")
                neg_L = [-x for x in L_z9]
                ng_cnt += 1
                stk.append((right_sub, pl, bins, g_stack + (neg_L,)))
                stk.append((left_sub, pl, bins, g_stack + (L_z9,)))
            elif tg == "F":
                chk(len(node) == 4, "bad F")
                _, wi, r, sub = node
                chk(is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1) and is_int(r) and 0 <= r < len(bins), "bad F idx")
                chk((bins[r] & ~w_elig[wi]) == 0, "F subset fail")
                stk.append((sub, pl | (1 << wi), bins, g_stack))
            elif tg == "B":
                chk(len(node) == 3 and isinstance(node[2], list), "bad B")
                _, wi, subs = node
                chk(is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad B wi")
                nb = len(bins)
                chk(len(subs) == nb + (1 if nb < K else 0), "bad B kids")
                ew = w_elig[wi]
                np_s = pl | (1 << wi)
                for r in range(nb):
                    stk.append((subs[r], np_s, bins[:r] + (bins[r] & ew,) + bins[r+1:], g_stack))
                if nb < K:
                    stk.append((subs[nb], np_s, bins + (ew,), g_stack))
            else:
                raise ValueError(f"bad tag {tg}")
        chk(len(used_pids) == len(pmasks), "unreferenced prune")
        return "tree", cnt, ng_cnt
    else:
        raise ValueError(f"unknown proof type {pt}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    # Exact Q(omega) LDL^T boundary sanity checks
    chk(not ldlt_pd_qomega(mat_from_z9([0, 1, 1, 0, 0, 0, 0, 0, 0])), "d0=0")
    chk(not ldlt_pd_qomega(mat_from_z9([2, 2, 1, 1, 1, 0, 0, 0, 0])), "d1=0")
    chk(not ldlt_pd_qomega(mat_from_z9([4, 2, 2, 2, 0, 1, 1, 0, 0])), "d2=0")
    chk(ldlt_pd_qomega(mat_from_z9([4, 2, 3, 2, 0, 1, 1, 0, 0])), "PD fail")

    chk(len(sys.argv) >= 2, "usage: independent_verify_zw.py <bundle.json[.gz]> ...")
    t_all = time.time()
    ctx = build_e57_zw()
    bases, titov, g_bperms, t_group = ctx[1], ctx[2], ctx[8], ctx[9]
    for path in sys.argv[1:]:
        t0 = time.time()
        p = Path(path)
        if p.suffix == ".gz":
            with gzip.open(p, "rt", encoding="utf-8") as f:
                data = json.load(f)
        else:
            data = json.loads(p.read_text(encoding="utf-8"))
        chk(isinstance(data, dict) and "kind" in data, "bad top-level object")
        kind = data["kind"]
        tc = Counter(); tot_cfgs = 0; tot_nd = 0; tot_ng = 0; seen = set()
        if kind == "e57_all_state_bundle_zsqrt3":
            chk(set(data.keys()) == {"kind", "m", "K", "tier", "entries"}, "bad keys")
            m, K = data["m"], data["K"]
            chk(is_int(m) and 1 <= m <= 22 and is_int(K) and K >= 1 and isinstance(data["tier"], str) and isinstance(data["entries"], list), "bad header")
            if 7 <= m <= 11:
                chk(K == 44 // m, f"K={K} != T({m})")
            for ent in data["entries"]:
                chk(isinstance(ent, dict) and set(ent.keys()) == {"idx", "orbit_size", "proof"}, "bad entry keys")
                idx, sz = ent["idx"], ent["orbit_size"]
                chk(isinstance(idx, list) and len(idx) == m and idx == sorted(set(idx)) and all(is_int(b) and 0 <= b < 22 for b in idx), "bad idx")
                orb = {tuple(sorted(bp[b] for b in idx)) for bp in g_bperms}
                chk(is_int(sz) and sz == len(orb) and min(orb) not in seen, "bad/dup orbit")
                seen.add(min(orb))
                pt, nd, ng = verify_proof_zw(ctx, [bases[b] for b in idx], K, ent["proof"])
                tc[pt] += 1; tot_cfgs += sz; tot_nd += nd; tot_ng += ng
        elif kind == "e57_titov_hybrid_bundle_zsqrt3":
            chk(set(data.keys()) == {"kind", "entries"}, "bad keys")
            chk(isinstance(data["entries"], list), "bad entries")
            for ent in data["entries"]:
                chk(isinstance(ent, dict) and set(ent.keys()) == {"tag", "bases", "titov", "orbit_size", "K", "proof"}, "bad h entry")
                bt, tt, sz, K = ent["bases"], ent["titov"], ent["orbit_size"], ent["K"]
                chk(isinstance(ent["tag"], str) and is_int(K) and K >= 1, "bad tag/K")
                chk(isinstance(bt, list) and bt == sorted(set(bt)) and all(is_int(b) and 0 <= b < 22 for b in bt), "bad bases")
                chk(isinstance(tt, list) and tt == sorted(set(tt)) and all(is_int(t) and 0 <= t < 12 for t in tt), "bad titov")
                hm = len(bt) + len(tt)
                chk(hm >= 1, "empty hybrid")
                if 7 <= hm <= 11:
                    chk(K == 44 // hm, f"hybrid K={K} != T({hm})")
                orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in t_group}
                chk(is_int(sz) and sz == len(orb) and min(orb) not in seen, "bad/dup h orbit")
                seen.add(min(orb))
                sgr = [bases[b] for b in bt] + [titov[t] for t in tt]
                pt, nd, ng = verify_proof_zw(ctx, sgr, K, ent["proof"])
                tc[pt] += 1; tot_cfgs += sz; tot_nd += nd; tot_ng += ng
        else:
            raise ValueError(f"unknown kind {kind}")
        print(f"INDEP Z[w] OK {p.name}: orbits={len(data['entries'])} cfgs={tot_cfgs} types={dict(tc)} nodes={tot_nd} G_splits={tot_ng} ({time.time()-t0:.2f}s)")
    print(f"ALL {len(sys.argv)-1} BUNDLES INDEPENDENTLY VERIFIED IN Z[omega]/Q(omega) LDL^T ({time.time()-t_all:.2f}s)")


if __name__ == "__main__":
    main()
