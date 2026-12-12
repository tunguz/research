#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier for `round8/c2_sos/` (PC-1816).

Runs on stock macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib ONLY, zero
shared or repository imports). Rejects `-O` and `PYTHONOPTIMIZE=1`.

Independent verification paths distinct from `verify_c2_sos_r8.py`:
  1. Reverse-order exact Fraction LDL^T (pivoting index n-1 down to 0) on EVERY
     block of all 8 SOS certificates (2 all-C^d + 6 C^3 deg-4) plus read-only
     SHA-256-pinned Round 6 `cert_c2_exact_t1.json.gz` (345 SPD blocks total).
  2. Direct forward-scattering exact Z identity replay on all 81x81 entries of
     the 2 all-C^d certs, all 35 deg-4 monomials of all 6 d4 certs (215,040 eqs),
     and all 56 deg-5 monomials of R6 `cert_c2_exact_t1` (57,344 eqs).
  3. Independent BFS-queue exact Fraction 3D water-filling B&B (evaluating pure
     endpoints + pairwise line intersections without Graham-style hull code) for
     all 5 C^3 inequalities (alt34<=0, lam53<=0, pure28<=2/5, exact31_noS<=3/20,
     exact31<=7/8) plus direct Bernstein & exact substitution cross-checks.
  4. Direct algebraic bracket & subsumption cross-check against archived receipt
     `results/c2_sos_exact_summary_r8.json`.
  5. Independent exact Q / Q(i, sqrt(3)) replay of Part B: Hesse B0 (81 words,
     9 interior + 72 exposed boundary), B1a (19 invs + H), B1b (33/33 invs + 5 H),
     and B2 (20 complex invs incl. t3_im^2 + H).
  6. 15 built-in independent tamper controls (incl. reverse-corner PD break,
     cert swap bypass, zip-length mismatch, and bool-in-H rejection).
"""
from collections import deque
import copy
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time

if not __debug__:
    raise RuntimeError("Must run with assertions enabled (no -O / PYTHONOPTIMIZE).")

BASE = os.path.dirname(os.path.abspath(__file__))
CDIR = os.path.join(BASE, "certs")
RDIR = os.path.join(BASE, "results")
R6_PATH = os.path.normpath(os.path.join(BASE, "..", "..", "round6", "rigidity_c2", "certs", "cert_c2_exact_t1.json.gz"))
R6_PIN = "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8"

Z0 = Fraction(0)
Z1 = Fraction(1)


class IndepFail(RuntimeError):
    pass


def must(ok, msg):
    if not ok:
        raise IndepFail(msg)


def strict_int(x, tag):
    if type(x) is not int:
        raise IndepFail(f"{tag}: expected int, got {type(x).__name__}")
    return x


def _no_dups(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise IndepFail(f"duplicate JSON key {k!r}")
        d[k] = v
    return d


def _bad_const(s):
    raise IndepFail(f"forbidden JSON constant {s!r}")


def load_json_strict_str(txt):
    return json.loads(txt, object_pairs_hook=_no_dups, parse_constant=_bad_const)


def load_gz_strict(path):
    raw_gz = open(path, "rb").read()
    sha = hashlib.sha256(raw_gz).hexdigest()
    return load_json_strict_str(gzip.decompress(raw_gz).decode("utf-8")), sha


def reverse_ldlt_strict_pd(mat_int):
    """Exact Fraction LDL^T in REVERSE pivot order (bottom-right n-1 down to top-left 0).

    Equivalently factors P M P^T = L D L^T where (P v)_i = v_{n-1-i}.
    Returns (is_pd, min_pivot_fraction).
    """
    n = len(mat_int)
    must(n >= 1, "empty matrix")
    # Build reversed index list
    d_arr = [Z0] * n
    l_arr = [[Z0] * n for _ in range(n)]
    mp = None
    for j in range(n):
        rj = n - 1 - j
        s = Fraction(mat_int[rj][rj])
        lj = l_arr[j]
        for k in range(j):
            lk = lj[k]
            if lk:
                s -= lk * lk * d_arr[k]
        if s <= 0:
            return False, s
        d_arr[j] = s
        if mp is None or s < mp:
            mp = s
        lj[j] = Z1
        inv_s = Z1 / s
        for i in range(j + 1, n):
            ri = n - 1 - i
            t = Fraction(mat_int[ri][rj])
            li = l_arr[i]
            for k in range(j):
                if li[k] and lj[k]:
                    t -= li[k] * lj[k] * d_arr[k]
            li[j] = t * inv_s
    return True, mp


def ceil_q(fr):
    return -((-fr.numerator) // fr.denominator)


def lcm2(a, b):
    return abs(a // math.gcd(a, b) * b)


def check_allcd_indep(c_obj, exp_name, exp_rn, exp_rd, kind):
    must(type(c_obj) is dict and set(c_obj.keys()) == {"schema", "name", "rhs_num", "rhs_den", "scale_D", "use_dnn", "n_orb_nonneg", "blocks"}
         and c_obj["schema"] == "pc1816_allcd_cs81_exact_sos_v1", "bad allcd schema")
    must(c_obj.get("name") == exp_name, "bad allcd name")
    rn = strict_int(c_obj["rhs_num"], "rhs_num")
    rd = strict_int(c_obj["rhs_den"], "rhs_den")
    sd = strict_int(c_obj["scale_D"], "scale_D")
    must((rn, rd) == (exp_rn, exp_rd) and sd > 0, "allcd params")
    must(c_obj["use_dnn"] is False, "allcd use_dnn must be False")
    must(type(c_obj["n_orb_nonneg"]) is list and len(c_obj["n_orb_nonneg"]) == 15
         and all(type(x) is int and x == 0 for x in c_obj["n_orb_nonneg"]), "allcd n_orb nonzero")

    # Build 81 labels independently
    labs = [(a, b, c, d) for a in (1, 2, 3) for b in (0, 2, 3) for c in (0, 1, 3) for d in (0, 1, 2)]
    l2i = {l: i for i, l in enumerate(labs)}
    p_buckets = {}
    for i, l in enumerate(labs):
        par = (l.count(0) & 1, l.count(1) & 1, l.count(2) & 1, l.count(3) & 1)
        p_buckets.setdefault(par, []).append(i)

    # Assemble raw Y_full from blocks after reverse-LDL^T check
    y = [[0] * 81 for _ in range(81)]
    blk_cnt = 0
    must(type(c_obj["blocks"]) is dict and len(c_obj["blocks"]) >= 1, "allcd blocks")
    for bk, bv in c_obj["blocks"].items():
        must(bk in ("0000", "1100", "1111") and type(bv) is dict
             and set(bv.keys()) == {"parity", "dim", "rank", "K_int", "W_upper_int"}
             and type(bv["parity"]) is list and len(bv["parity"]) == 4, f"bad blk {bk}")
        pt = tuple(strict_int(z, "par") for z in bv["parity"])
        must("".join(str(z) for z in pt) == bk, "key vs parity mismatch")
        idxs = p_buckets[pt]
        dim = strict_int(bv["dim"], "dim")
        rk = strict_int(bv["rank"], "rank")
        must(dim == len(idxs) and 1 <= rk <= dim, "dim/rank")
        k_m = [[strict_int(z, "K") for z in row] for row in bv["K_int"]]
        w_u = [strict_int(z, "W") for z in bv["W_upper_int"]]
        must(len(k_m) == dim and all(len(r) == rk for r in k_m) and len(w_u) == rk * (rk + 1) // 2, "shapes")
        wm = [[0] * rk for _ in range(rk)]
        p = 0
        for i in range(rk):
            for j in range(i, rk):
                wm[i][j] = wm[j][i] = w_u[p]; p += 1
        ok, _ = reverse_ldlt_strict_pd(wm)
        must(ok, f"allcd {bk} failed reverse LDL^T")
        blk_cnt += 1
        for i in range(dim):
            for j in range(dim):
                acc = 0
                for a in range(rk):
                    kia = k_m[i][a]
                    if not kia:
                        continue
                    for b in range(rk):
                        kjb = k_m[j][b]
                        if kjb:
                            acc += kia * wm[a][b] * kjb
                y[idxs[i]][idxs[j]] += acc

    # Forward-scatter 384 group elements (S_4 outer, PT_16 inner — reversed order vs primary verifier!)
    def scatter384(mat):
        s_s4 = [[0] * 81 for _ in range(81)]
        for pi in itertools.permutations(range(4)):
            pm = [l2i[tuple(pi[l[pi.index(q)]] for q in range(4))] for l in labs]
            for r in range(81):
                mr = mat[r]
                pr = pm[r]
                for c in range(81):
                    v = mr[c]
                    if v:
                        s_s4[pr][pm[c]] += v
        out = [[0] * 81 for _ in range(81)]
        for r in range(81):
            lr = labs[r]; sr = s_s4[r]
            for c in range(81):
                v = sr[c]
                if not v:
                    continue
                lc = labs[c]
                for m in range(16):
                    nr = l2i[(lc[0] if m & 1 else lr[0], lc[1] if m & 2 else lr[1],
                              lc[2] if m & 4 else lr[2], lc[3] if m & 8 else lr[3])]
                    nc = l2i[(lr[0] if m & 1 else lc[0], lr[1] if m & 2 else lc[1],
                              lr[2] if m & 4 else lc[2], lr[3] if m & 8 else lc[3])]
                    out[nr][nc] += v
        return out

    # Build target operator directly via polynomial expansion <s0 s1 s2 s3 | O | s0 s1 s2 s3>
    o_mat = [[0] * 81 for _ in range(81)]
    if kind == "A1":
        oden = 1
        # sr2: sum_{i<j} (sum_{k!=i,j} s_ik s_jk)^2
        for i in range(4):
            for j in range(i + 1, 4):
                for r, lr in enumerate(labs):
                    if lr[i] == lr[j]:
                        for k2 in range(4):
                            if k2 != i and k2 != j:
                                lc = list(lr); lc[i] = k2; lc[j] = k2
                                o_mat[r][l2i[tuple(lc)]] += 1
        # + 2*sp2
        for (i, j), (k, l) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            for r, lr in enumerate(labs):
                if lr[i] == lr[j] and lr[k] == lr[l]:
                    for c, lc in enumerate(labs):
                        if lc[i] == lc[j] and lc[k] == lc[l]:
                            o_mat[r][c] += 2
    elif kind == "A2":
        oden = 2
        # 2*sp2
        for (i, j), (k, l) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            for r, lr in enumerate(labs):
                if lr[i] == lr[j] and lr[k] == lr[l]:
                    for c, lc in enumerate(labs):
                        if lc[i] == lc[j] and lc[k] == lc[l]:
                            o_mat[r][c] += 2
        # + 2*sab = sum_{3 4-cycles} (C + C^T)
        for p, q, r_, s_ in ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)):
            for ri, lr in enumerate(labs):
                if lr[p] == lr[q] and lr[r_] == lr[s_]:
                    for ci, lc in enumerate(labs):
                        if lc[q] == lc[r_] and lc[s_] == lc[p]:
                            o_mat[ri][ci] += 1
                            o_mat[ci][ri] += 1
    else:
        raise IndepFail("unknown kind")

    lhs = scatter384(y)
    o_sc = scatter384(o_mat)
    md = lcm2(rd, oden)
    for r in range(81):
        for c in range(81):
            lv = md * lhs[r][c]
            rv = (sd * (md // rd) * rn * 384 if r == c else 0) - sd * (md // oden) * o_sc[r][c]
            must(lv == rv, f"allcd {kind} mismatch at ({r},{c})")
    return blk_cnt


def build_c3_indep():
    af = (
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    )
    b16 = tuple(((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1) for x in range(16))

    def m_ij(i, j, k):
        return ((af[i][k][0] * af[j][k][0], af[i][k][0] * af[j][k][1]),
                (af[i][k][1] * af[j][k][0], af[i][k][1] * af[j][k][1]))

    def add_mat(dst, k, r, c, v):
        if not v:
            return
        m = dst.get(k)
        if m is None:
            m = [[0] * 16 for _ in range(16)]
            dst[k] = m
        m[r][c] += v

    def mk_mon(ks):
        t = [0, 0, 0, 0]
        for x in ks:
            t[x] += 1
        return tuple(t)

    gt = {}; od = {}; sr = {}; cs = ({}, {}, {})
    for k0 in range(4):
        for k1 in range(4):
            for k2 in range(4):
                for k3 in range(4):
                    mon = mk_mon((k0, k1, k2, k3))
                    g0, g1, g2, g3 = m_ij(0, 0, k0), m_ij(1, 1, k1), m_ij(2, 2, k2), m_ij(3, 3, k3)
                    for r in range(16):
                        rb = b16[r]
                        for c in range(16):
                            cb = b16[c]
                            v = g0[rb[0]][cb[0]] * g1[rb[1]][cb[1]] * g2[rb[2]][cb[2]] * g3[rb[3]][cb[3]]
                            if v:
                                add_mat(gt, mon, r, c, v)
                    for (i, j), (kk, l) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
                        a0, a1, a2, a3 = m_ij(i, j, k0), m_ij(i, j, k1), m_ij(kk, l, k2), m_ij(kk, l, k3)
                        if not (any(any(x) for x in a0) and any(any(x) for x in a1) and any(any(x) for x in a2) and any(any(x) for x in a3)):
                            continue
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = a0[rb[i]][cb[j]] * a1[cb[i]][rb[j]] * a2[rb[kk]][cb[l]] * a3[cb[kk]][rb[l]]
                                if v:
                                    add_mat(od, mon, r, c, v)
                    for i, j in itertools.combinations(range(4), 2):
                        kk, l = [q for q in range(4) if q != i and q != j]
                        a0, a1, a2, a3 = m_ij(i, j, k0), m_ij(i, j, k1), m_ij(kk, kk, k2), m_ij(l, l, k3)
                        if not (any(any(x) for x in a0) and any(any(x) for x in a1) and any(any(x) for x in a2) and any(any(x) for x in a3)):
                            continue
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = a0[rb[i]][cb[j]] * a1[cb[i]][rb[j]] * a2[rb[kk]][cb[kk]] * a3[rb[l]][cb[l]]
                                if v:
                                    add_mat(sr, mon, r, c, v)
                    for ri, (p, q, s, t) in enumerate(((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3))):
                        a0, a1, a2, a3 = m_ij(p, q, k0), m_ij(q, s, k1), m_ij(s, t, k2), m_ij(t, p, k3)
                        if not (any(any(x) for x in a0) and any(any(x) for x in a1) and any(any(x) for x in a2) and any(any(x) for x in a3)):
                            continue
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = a0[rb[p]][cb[q]] * a1[rb[q]][cb[s]] * a2[rb[s]][cb[t]] * a3[rb[t]][cb[p]]
                                if v:
                                    add_mat(cs[ri], mon, r, c, v)

    def elev(d):
        o = {}
        for k, m in d.items():
            for t in range(4):
                k2 = list(k); k2[t] += 1; k2 = tuple(k2)
                dst = o.setdefault(k2, [[0] * 16 for _ in range(16)])
                for r in range(16):
                    for c in range(16):
                        dst[r][c] += m[r][c]
        return {k: m for k, m in o.items() if any(any(row) for row in m)}

    def inv_perm(pi):
        inv = [0] * 4
        for i, p in enumerate(pi):
            inv[p] = i
        return tuple(inv)

    def conj(ucols, mat):
        tmp = [[sum(mat[r][rw] * vl for rw, vl in ucols[j]) for j in range(16)] for r in range(16)]
        return [[sum(vl * tmp[rw][j] for rw, vl in ucols[i]) for j in range(16)] for i in range(16)]

    # Build 24 S_4 elements directly via inverse permutation mapping (forward scatter: pk -> inv_perm(pk)!)
    rep = []
    for pi in itertools.permutations(range(4)):
        ls = []
        for i in range(4):
            src = [None] * 4
            for k in range(4):
                src[pi[k]] = af[i][k]
            dst = af[pi[i]]
            lm = None
            for r1 in range(4):
                for r2 in range(r1 + 1, 4):
                    det = dst[r1][0] * dst[r2][1] - dst[r1][1] * dst[r2][0]
                    if abs(det) == 1:
                        cand = (
                            ((dst[r2][1] * src[r1][0] - dst[r1][1] * src[r2][0]) // det,
                             (dst[r2][1] * src[r1][1] - dst[r1][1] * src[r2][1]) // det),
                            ((-dst[r2][0] * src[r1][0] + dst[r1][0] * src[r2][0]) // det,
                             (-dst[r2][0] * src[r1][1] + dst[r1][0] * src[r2][1]) // det),
                        )
                        if all(dst[rr][0] * cand[0][cc] + dst[rr][1] * cand[1][cc] == src[rr][cc]
                               for rr in range(4) for cc in (0, 1)):
                            lm = cand; break
                if lm is not None:
                    break
            must(lm is not None, "no L")
            ls.append(lm)
        um = [[0] * 16 for _ in range(16)]
        for r in range(16):
            rb = b16[r]; nb = [0] * 4
            for q in range(4):
                nb[pi[q]] = rb[q]
            nr = (nb[0] << 3) | (nb[1] << 2) | (nb[2] << 1) | nb[3]
            for c in range(16):
                cb = b16[c]
                um[nr][c] = ls[0][rb[0]][cb[0]] * ls[1][rb[1]][cb[1]] * ls[2][rb[2]][cb[2]] * ls[3][rb[3]][cb[3]]
        ucols = tuple(tuple((r, um[r][j]) for r in range(16) if um[r][j]) for j in range(16))
        ipi = inv_perm(pi)
        inv_cm = {}
        for r_in in range(3):
            for r_out in range(3):
                for tr in (False, True):
                    ok = True
                    for k in gt:
                        pk = tuple(k[ipi[t]] for t in range(4))
                        mi = cs[r_in].get(k); mo = cs[r_out].get(pk)
                        if (mi is None) != (mo is None):
                            ok = False; break
                        if mi is not None:
                            mc = conj(ucols, mo)
                            if tr:
                                mc = [[mc[c][r] for c in range(16)] for r in range(16)]
                            if mc != mi:
                                ok = False; break
                    if ok:
                        inv_cm[r_out] = (r_in, tr); break
                if len(inv_cm) > r_in:
                    break
        must(len(inv_cm) == 3, "inv_cm")
        rep.append((pi, ipi, ucols, inv_cm))
    return gt, od, sr, cs, elev(gt), elev(od), tuple(elev(c) for c in cs), rep, conj


def pt16_indep(mat, mask):
    out = [[0] * 16 for _ in range(16)]
    for r in range(16):
        rb = [(r >> (3 - q)) & 1 for q in range(4)]
        for c in range(16):
            v = mat[r][c]
            if not v:
                continue
            cb = [(c >> (3 - q)) & 1 for q in range(4)]
            nr = 0; nc = 0
            for q in range(4):
                bit_r = cb[q] if (mask >> q) & 1 else rb[q]
                bit_c = rb[q] if (mask >> q) & 1 else cb[q]
                nr = (nr << 1) | bit_r; nc = (nc << 1) | bit_c
            out[nr][nc] = v
    return out


def check_matrix_sos_indep(cert, is_r6, setup, exp_spec=None):
    gt, od, sr, cs, g5, od5, cs5, rep, conj = setup
    d4_fams = {
        "g00_d2": ((0, 0, 0, 0), ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1))),
        "g20_d1": ((2, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
        "g11_d1": ((1, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
        "m22":    ((2, 2, 0, 0), ((0, 0, 0, 0),)),
        "m211":   ((2, 1, 1, 0), ((0, 0, 0, 0),)),
        "m1111":  ((1, 1, 1, 1), ((0, 0, 0, 0),)),
    }
    r6_fams = {
        "g001":  ((2, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
        "g012":  ((1, 1, 1, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
        "m3200": ((3, 2, 0, 0), ((0, 0, 0, 0),)),
        "m2111": ((2, 1, 1, 1), ((0, 0, 0, 0),)),
    }
    must(type(cert) is dict, "cert must be dict")
    if is_r6:
        must(set(cert.keys()) == {"schema", "bound_num", "bound_den", "degree", "scale_D", "s4_group_order", "slot_bases", "blocks"}, "r6 keys")
        must(cert["schema"] == "pc1816_c2_exact_t1_deg5_s4_v1", "r6 schema")
        deg = 5; g_d = g5; rn = strict_int(cert["bound_num"], "bn"); rd = strict_int(cert["bound_den"], "bd")
        csp, csab, csr = 1, 1, 0; sd = strict_int(cert["scale_D"], "sd")
        must((rn, rd) == (1, 1) and strict_int(cert["degree"], "deg") == 5 and sd > 0 and strict_int(cert["s4_group_order"], "s4") == 24, "r6 hdr")
        must(type(cert["slot_bases"]) is dict and len(cert["slot_bases"]) == len(g_d), "r6 sb len")
        slots = {}
        for ks, en in cert["slot_bases"].items():
            must(type(en) is dict and set(en.keys()) == {"monom", "cols"} and type(en["monom"]) is list and len(en["monom"]) == 4, "r6 sb entry")
            mon = tuple(strict_int(x, "m") for x in en["monom"])
            must(f"{mon[0]},{mon[1]},{mon[2]},{mon[3]}" == ks and mon in g_d, "r6 sb key")
            must(type(en["cols"]) is list and len(en["cols"]) >= 1, "r6 cols")
            cols = [[strict_int(x, "c") for x in col] for col in en["cols"] if type(col) is list and len(col) == 16]
            must(len(cols) == len(en["cols"]), "r6 col len")
            slots[mon] = [[cols[c][r] for c in range(len(cols))] for r in range(16)]
        must(type(cert["blocks"]) is dict and len(cert["blocks"]) == 40, "r6 blk count")
    else:
        must(set(cert.keys()) == {"schema", "name", "coeffs", "rhs_num", "rhs_den", "scale_D", "slot_bases", "blocks"}, "d4 keys")
        must(cert["schema"] == "pc1816_c3_d4_pf_s4_v1", "d4 schema")
        must(type(cert["name"]) is str, "d4 name str")
        deg = 4; g_d = gt; rn = strict_int(cert["rhs_num"], "rn"); rd = strict_int(cert["rhs_den"], "rd")
        co = cert["coeffs"]
        must(type(co) is dict and set(co.keys()) == {"c_sp", "c_sab", "c_sr"}, "d4 coeff keys")
        csp = strict_int(co["c_sp"], "sp"); csab = strict_int(co["c_sab"], "sab"); csr = strict_int(co["c_sr"], "sr")
        sd = strict_int(cert["scale_D"], "sd")
        must(csp >= csab >= 0 and csr >= 0 and rd > 0 and sd > 0 and sd % rd == 0, "d4 hdr")
        if exp_spec is not None:
            e_nm, e_sp, e_sab, e_sr, e_rn, e_rd = exp_spec
            must((cert["name"], csp, csab, csr, rn, rd) == (e_nm, e_sp, e_sab, e_sr, e_rn, e_rd),
                 f"d4 spec mismatch: got {(cert['name'], csp, csab, csr, rn, rd)} vs {exp_spec}")
        must(type(cert["slot_bases"]) is dict and len(cert["slot_bases"]) == len(g_d), "d4 sb len")
        slots = {}
        for ks, en in cert["slot_bases"].items():
            must(type(en) is dict and set(en.keys()) == {"monom", "basis"} and type(en["monom"]) is list and len(en["monom"]) == 4, "d4 sb entry")
            mon = tuple(strict_int(x, "m") for x in en["monom"])
            must(f"{mon[0]},{mon[1]},{mon[2]},{mon[3]}" == ks and mon in g_d, "d4 sb key")
            must(type(en["basis"]) is list and len(en["basis"]) == 16 and type(en["basis"][0]) is list and len(en["basis"][0]) >= 1, "d4 basis")
            rk_b = len(en["basis"][0])
            must(all(type(row) is list and len(row) == rk_b for row in en["basis"]), "d4 basis row len")
            slots[mon] = [[strict_int(x, "b") for x in row] for row in en["basis"]]
        must(type(cert["blocks"]) is dict and len(cert["blocks"]) == 50, "d4 blk count")

    fams_allow = r6_fams if is_r6 else d4_fams
    lcm_d = 1
    parsed = []
    for bk, bv in cert["blocks"].items():
        must(type(bv) is dict, f"blk {bk} not dict")
        exp_bk = ({"tag", "family", "g_monom", "vec_monoms", "r_idx", "mask", "rank", "K_rows", "K_int", "W_upper_int", "W_corr_frac"}
                  if is_r6 else
                  {"family", "g_monom", "v_monoms", "r_idx", "ppt_mask", "dim", "W_upper_int", "W_corr_sparse"})
        must(set(bv.keys()) == exp_bk, f"blk {bk} keys mismatch")
        fn = bv["family"]
        must(type(fn) is str and fn in fams_allow, f"blk {bk} unknown family {fn!r}")
        ri = strict_int(bv["r_idx"], "ri")
        pm = strict_int(bv["mask" if is_r6 else "ppt_mask"], "pm")
        must(ri in (0, 1, 2) and pm in (0, 1, 2, 3, 4, 5, 6, 8) and bk == f"{fn}_r{ri}_m{pm}", f"tag {bk}")
        must(type(bv["g_monom"]) is list and len(bv["g_monom"]) == 4, "gm list")
        gm = tuple(strict_int(x, "gm") for x in bv["g_monom"])
        vm_raw = bv["vec_monoms" if is_r6 else "v_monoms"]
        must(type(vm_raw) is list and all(type(v) is list and len(v) == 4 for v in vm_raw), "vm list")
        vms = tuple(tuple(strict_int(x, "vm") for x in v) for v in vm_raw)
        must((gm, vms) == fams_allow[fn], f"blk {bk} family monoms mismatch")
        bl = [slots[tuple(gm[t] + 2 * v[t] for t in range(4))] for v in vms]
        dh = sum(len(b[0]) for b in bl)
        rk = strict_int(bv["rank" if is_r6 else "dim"], "dim")
        if is_r6:
            must(strict_int(bv["K_rows"], "kr") == 2 * dh and bv["tag"] == bk and 1 <= rk <= 2 * dh, "r6 kr/tag")
            must(type(bv["K_int"]) is list and len(bv["K_int"]) == 2 * dh and all(type(r) is list and len(r) == rk for r in bv["K_int"]), "r6 K")
            km = [[strict_int(x, "K") for x in row] for row in bv["K_int"]]
        else:
            must(rk == 2 * dh, "d4 dim")
            km = None
        must(type(bv["W_upper_int"]) is list, "wu list")
        wu = [strict_int(x, "W") for x in bv["W_upper_int"]]
        must(len(wu) == rk * (rk + 1) // 2, "wu len")
        wi = [[0] * rk for _ in range(rk)]
        p = 0
        for i in range(rk):
            for j in range(i, rk):
                wi[i][j] = wi[j][i] = wu[p]; p += 1
        seen = set(); corr = []; rabs = [Z0] * rk
        c_raw = bv["W_corr_frac" if is_r6 else "W_corr_sparse"]
        must(type(c_raw) is list, "corr list")
        for ent in c_raw:
            must(type(ent) is list and len(ent) == 4, "corr entry")
            i, j, num, den = strict_int(ent[0], "ci"), strict_int(ent[1], "cj"), strict_int(ent[2], "cn"), strict_int(ent[3], "cd")
            must(0 <= i <= j < rk and (i, j) not in seen and den > 1 and num != 0 and math.gcd(abs(num), den) == 1, "corr")
            seen.add((i, j)); corr.append((i, j, num, den))
            lcm_d = lcm2(lcm_d, den)
            af = Fraction(abs(num), den)
            rabs[i] += af
            if i != j:
                rabs[j] += af
        wsh = [row[:] for row in wi]
        for i in range(rk):
            wsh[i][i] -= ceil_q(rabs[i])
        ok, _ = reverse_ldlt_strict_pd(wsh)
        must(ok, f"{bk}: FAILED reverse-order Fraction LDL^T!")
        parsed.append((gm, vms, bl, dh, ri, pm, km, rk, wi, corr))

    # Accumulate pre-S_4 tensors & forward-scatter via S_4 inverse permutation!
    td = {}; tq = ({}, {}, {})
    for gm, vms, bl, dh, ri, pm, km, rk, wi, corr in parsed:
        ws = [[v * lcm_d for v in row] for row in wi]
        for i, j, num, den in corr:
            dv = num * (lcm_d // den)
            ws[i][j] += dv
            if i != j:
                ws[j][i] += dv
        if is_r6:
            knz = [[(t, km[i][t]) for t in range(rk) if km[i][t]] for i in range(2 * dh)]
            kw = [[sum(vk * ws[tk][j] for tk, vk in knz[i]) for j in range(rk)] for i in range(2 * dh)]
            zm = [[sum(kw[i][tk] * vk for tk, vk in knz[j]) for j in range(2 * dh)] for i in range(2 * dh)]
        else:
            zm = ws
        offs = [0]
        for b in bl:
            offs.append(offs[-1] + len(b[0]))
        for a in range(len(vms)):
            ba = bl[a]; oa = offs[a]; ra = len(ba[0])
            anz_l = [[(c, ba[r][c]) for c in range(ra) if ba[r][c]] for r in range(16)]
            for b in range(len(vms)):
                bb = bl[b]; ob = offs[b]; rb = len(bb[0])
                bnz_l = [[(c, bb[r][c]) for c in range(rb) if bb[r][c]] for r in range(16)]
                mk = tuple(gm[t] + vms[a][t] + vms[b][t] for t in range(4))
                zd = [[zm[oa + i][ob + j] + zm[dh + oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
                zq = [[zm[oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
                md = [[0] * 16 for _ in range(16)]; mq = [[0] * 16 for _ in range(16)]
                for r in range(16):
                    if not anz_l[r]:
                        continue
                    vd = [sum(va * zd[ia][jb] for ia, va in anz_l[r]) for jb in range(rb)]
                    vq = [sum(va * zq[ia][jb] for ia, va in anz_l[r]) for jb in range(rb)]
                    for c in range(16):
                        if bnz_l[c]:
                            md[r][c] = sum(vd[jb] * vb for jb, vb in bnz_l[c])
                            mq[r][c] = sum(vq[jb] * vb for jb, vb in bnz_l[c])
                if pm:
                    md = pt16_indep(md, pm); mq = pt16_indep(mq, pm)
                dd = td.setdefault(mk, [[0] * 16 for _ in range(16)])
                dq = tq[ri].setdefault(mk, [[0] * 16 for _ in range(16)])
                for r in range(16):
                    for c in range(16):
                        dd[r][c] += md[r][c]; dq[r][c] += mq[r][c]

    # Forward scatter: pk -> k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])!
    out_d = {}; out_c = ({}, {}, {})
    for pi, _, ucols, inv_cm in rep:
        for pk, m in td.items():
            k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
            tc = conj(ucols, m)
            dst = out_d.setdefault(k, [[0] * 16 for _ in range(16)])
            for r in range(16):
                for c in range(16):
                    dst[r][c] += tc[r][c]
        for r_out in range(3):
            r_in, tr = inv_cm[r_out]
            for pk, m in tq[r_out].items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                tc = conj(ucols, m)
                dst = out_c[r_in].setdefault(k, [[0] * 16 for _ in range(16)])
                if tr:
                    for r in range(16):
                        for c in range(16):
                            dst[r][c] += tc[c][r]
                else:
                    for r in range(16):
                        for c in range(16):
                            dst[r][c] += tc[r][c]

    all_m = [(a, b, c, deg - a - b - c) for a in range(deg + 1) for b in range(deg + 1 - a) for c in range(deg + 1 - a - b)]
    rm = 24 * (sd // rd) * rn * lcm_d
    om = 24 * sd * lcm_d
    cm_s = -12 * csab * sd * lcm_d
    z16 = [[0] * 16 for _ in range(16)]
    od_d = od5 if is_r6 else od
    cs_d = cs5 if is_r6 else cs
    for k in all_m:
        ad = out_d.get(k, z16); gk = g_d.get(k, z16); ok_ = od_d.get(k, z16); sk = z16 if is_r6 else sr.get(k, z16)
        for r in range(16):
            for c in range(16):
                must(ad[r][c] == rm * gk[r][c] - om * (csp * ok_[r][c] + csr * sk[r][c]), f"diag {k} ({r},{c})")
        for ri in range(3):
            ac = out_c[ri].get(k, z16); ck = cs_d[ri].get(k, z16)
            for r in range(16):
                for c in range(16):
                    must(ac[r][c] == cm_s * ck[r][c], f"cyc {ri} {k} ({r},{c})")
    return len(parsed), len(all_m) * 4 * 256


def bnb_bfs_indep(c0, csr, csadj, csp, csab, rhs, a1_hi=Z1, cap=65000):
    """Independent FIFO-BFS exact Fraction 3D water-filling B&B (all pairwise line intersections)."""
    R111 = Fraction(3751, 1000); R211 = Fraction(4291, 1000); R522 = Fraction(9201, 1000)
    R432 = Fraction(9001, 1000); R321 = Fraction(5251, 1000); R221 = Fraction(4751, 1000)
    c0, csr, csadj, csp, csab, rhs, a1_hi = map(Fraction, (c0, csr, csadj, csp, csab, rhs, a1_hi))
    q = deque([(Z0, a1_hi, Z0, Fraction(1, 2), Z0, Fraction(1, 2))])
    cnt = 0
    while q:
        l1, h1, l2, h2, l3, h3 = q.popleft()
        l1 = max(l1, l2, l3); l2 = max(l2, l3)
        h1 = min(h1, Z1 - l2); h2 = min(h2, h1, Z1 - l1); h3 = min(h3, h2)
        cnt += 1
        if l1 > h1 or l2 > h2 or l3 > h3 or l1 + l2 > Z1:
            continue
        sp_lo = l1*l1 + l2*l2 + l3*l3
        sa_lo = l1*l2 + l2*l3 + l3*l1
        if sp_lo + sa_lo > Z1:
            continue
        if l1 + l2 > Z0:
            h3 = min(h3, (Z1 - l1*l1 - l2*l2 - l1*l2 - l3*l3) / (l1 + l2))
            if l3 > h3:
                continue
        slo = max(Fraction(2), 2 * (l1 + l2 + l3))
        shi = min(Fraction(3), 4 - 2*sp_lo, R111 - sp_lo - sa_lo, R211 - 2*sp_lo - sa_lo,
                  (R522 - 5*sp_lo - 2*sa_lo) / 2, (R432 - 4*sp_lo - 3*sa_lo) / 2,
                  R321 - 3*sp_lo - 2*sa_lo, R221 - 2*sp_lo - 2*sa_lo)
        if slo > shi:
            continue
        # Clipped vertex upper bounds on (a1, a2)
        vs = [(x, y) for x, y in ((l1, l2), (h1, l2), (l1, h2), (h1, h2), (h1, Z1 - h1), (Z1 - h2, h2), (l1, l1), (h2, h2), (Fraction(1, 2), Fraction(1, 2)))
              if l1 <= x <= h1 and l2 <= y <= h2 and x + y <= Z1 and x >= y]
        if not vs:
            continue
        h_sp = max(x*x + y*y for x, y in vs) + h3*h3
        h_fc = max(x*x + y*y + x*y + (x + y)*h3 for x, y in vs) + h3*h3
        lines = (
            (Z0, min(h_sp, Z1 - sa_lo)),
            (Fraction(1, 2), min(Fraction(2), (R211 - sa_lo) / 2, (R432 - 3*sa_lo) / 4, (R221 - 2*sa_lo) / 2)),
            (Z1, R111 - sa_lo),
            (Fraction(2, 5), (R522 - 2*sa_lo) / 5),
            (Fraction(1, 3), (R321 - 2*sa_lo) / 3),
        )
        # Collect ALL pairwise intersections (no hull code — guaranteed superset of breakpoints!)
        pts = {slo, shi}
        for i in range(len(lines)):
            m1, b1 = lines[i]
            for j in range(i + 1, len(lines)):
                m2, b2 = lines[j]
                sx = (b2 - b1) / (m2 - m1)
                if slo < sx < shi:
                    pts.add(sx)
        if csab != 0:
            fl = ((Z0, min(Z1, h_fc)), (Z1, R111), (Fraction(1, 2), R221 / 2))
            for i in range(3):
                for j in range(i + 1, 3):
                    sx = (fl[j][1] - fl[i][1]) / (fl[j][0] - fl[i][0])
                    if slo < sx < shi:
                        pts.add(sx)
        for bp in (2*l1 + 4*l2, 6*l1):
            if slo < bp < shi:
                pts.add(bp)
        ub = None
        for s in pts:
            spv = min(b - m*s for m, b in lines)
            ta = csp * spv if csab == 0 else (csp - csab) * spv + csab * min(b - m*s for m, b in fl)
            # Independent formula for water-filling sadj: min of all 3 convex quadratics?
            # Recall f1 >= f2 >= f3 everywhere, active region selects exact tightest!
            if s <= 2*l1 + 4*l2:
                sd = 4*l1*l2 + 2*(l1 + l2)*(s - 2*l1 - 2*l2)
            elif s <= 6*l1:
                sd = (s - 2*l1)*(s + 6*l1) / 4
            else:
                sd = s*s / 3
            val = c0 + ta + csr*s + csadj*sd
            if ub is None or val > ub:
                ub = val
        if ub <= rhs:
            continue
        if cnt >= cap:
            return False, cnt
        s1, s2, s3 = (h1 - l1)*(3*h1 + h2 + 1), (h2 - l2)*(h1 + 3*h2 + 1), (h3 - l3)*(h1 + h2 + 2*h3)
        if s1 >= s2 and s1 >= s3:
            m = (l1 + h1) / 2; q.append((l1, m, l2, h2, l3, h3)); q.append((m, h1, l2, h2, l3, h3))
        elif s2 >= s3:
            m = (l2 + h2) / 2; q.append((l1, h1, l2, m, l3, h3)); q.append((l1, h1, m, h2, l3, h3))
        else:
            m = (l3 + h3) / 2; q.append((l1, h1, l2, h2, l3, m)); q.append((l1, h1, l2, h2, m, h3))
    return True, cnt


def check_part_b_indep(fk):
    # Minimal independent Q(i, sqrt(3)) class
    def qa(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
    def qm(x, y):
        a, b, c, d = x; e, f, g, h = y
        return (a*e - b*f + 3*c*g - 3*d*h, a*f + b*e + 3*c*h + 3*d*g,
                a*g - b*h + c*e - d*f, a*h + b*g + c*f + d*e)
    def qc(x): return (x[0], -x[1], x[2], -x[3])
    def qs(c, x): return (c*x[0], c*x[1], c*x[2], c*x[3])
    Q0 = (Z0, Z0, Z0, Z0); Q1 = (Z1, Z0, Z0, Z0)
    OM = (Fraction(-1, 2), Z0, Z0, Fraction(1, 2))
    OM2 = (Fraction(-1, 2), Z0, Z0, Fraction(-1, 2))

    # Direct unordered invariant computation for real Q^3 Gram
    def inv33_real(vs):
        g = [[sum(vs[i][t] * vs[j][t] for t in range(3)) for j in range(4)] for i in range(4)]
        must(all(g[i][i] == Z1 for i in range(4)), "real norm")
        r = [[abs(g[i][j]) for j in range(4)] for i in range(4)]
        r2 = [[g[i][j]**2 for j in range(4)] for i in range(4)]
        r4 = [[r2[i][j]**2 for j in range(4)] for i in range(4)]
        sr1 = sum(r[i][j] for i in range(4) for j in range(i))
        sr2 = sum(r2[i][j] for i in range(4) for j in range(i))
        sr3 = sum(r[i][j]*r2[i][j] for i in range(4) for j in range(i))
        sr4 = sum(r4[i][j] for i in range(4) for j in range(i))
        sr6 = sum(r2[i][j]*r4[i][j] for i in range(4) for j in range(i))
        sr8 = sum(r4[i][j]**2 for i in range(4) for j in range(i))
        sp2 = r2[0][1]*r2[2][3] + r2[0][2]*r2[1][3] + r2[0][3]*r2[1][2]
        sadj = (sr2*sr2 - sr4 - 2*sp2) / 2
        sab = r[0][1]*r[1][2]*r[2][3]*r[3][0] + r[0][1]*r[1][3]*r[3][2]*r[2][0] + r[0][2]*r[2][1]*r[1][3]*r[3][0]
        s_r4_disj = (r4[0][1]*r2[2][3] + r2[0][1]*r4[2][3] + r4[0][2]*r2[1][3] + r2[0][2]*r4[1][3]
                     + r4[0][3]*r2[1][2] + r2[0][3]*r4[1][2])
        s_r4_adj = sr4*sr2 - sr6 - s_r4_disj
        s_star = sum(r2[i][(i+1)%4]*r2[i][(i+2)%4]*r2[i][(i+3)%4] for i in range(4))
        tris = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
        s_tri2 = sum(r2[i][j]*r2[j][k]*r2[k][i] for i, j, k in tris)
        s_path3 = sum(r2[a][b]*r2[b][c]*r2[c][d] for a, b, c, d in itertools.permutations(range(4))) / 2
        t3 = [g[i][j]*g[j][k]*g[k][i] for i, j, k in tris]
        t3_re = sum(t3); t3_abs = sum(abs(x) for x in t3); t3_re2 = sum(x*x for x in t3)
        t3_pr = (t3_re*t3_re - t3_re2) / 2
        in_t3 = sum((r2[i][j]+r2[j][k]+r2[k][i])*t for (i, j, k), t in zip(tris, t3))
        out_t3 = sr2*t3_re - in_t3
        cycs = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
        q4 = [g[a][b]*g[b][c]*g[c][d]*g[d][a] for a, b, c, d in cycs]
        q4_re = sum(q4); q4_re2 = sum(x*x for x in q4)
        in_q4 = sum((r2[a][b]+r2[b][c]+r2[c][d]+r2[d][a])*q for (a, b, c, d), q in zip(cycs, q4))
        diag_q4 = sr2*q4_re - in_q4
        return [Z1, sr2, t3_re, sr4, sadj, sp2, q4_re, in_t3, out_t3, sr6, s_r4_adj, s_r4_disj,
                s_star, s_tri2, s_path3, t3_re2, Z0, t3_pr, in_q4, diag_q4,
                sr8, q4_re2, Z0, sp2*sp2, sr4*sr4, sadj*sadj, sr2*sr6, sr2*s_star, sr2*s_tri2,
                sr1, sr3, t3_abs, sab]

    def qrot(q):
        w, x, y, z = [strict_int(t, "q") for t in q]
        n = w*w + x*x + y*y + z*z
        must(n > 0, "q0")
        c = (
            (Fraction(w*w+x*x-y*y-z*z, n), Fraction(2*(x*y+w*z), n), Fraction(2*(x*z-w*y), n)),
            (Fraction(2*(x*y-w*z), n), Fraction(w*w-x*x+y*y-z*z, n), Fraction(2*(y*z+w*x), n)),
            (Fraction(2*(x*z+w*y), n), Fraction(2*(y*z-w*x), n), Fraction(w*w-x*x-y*y+z*z, n)),
        )
        for i in range(3):
            for j in range(3):
                must(sum(c[i][t]*c[j][t] for t in range(3)) == (Z1 if i == j else Z0), "rot")
        det = (c[0][0]*(c[1][1]*c[2][2] - c[1][2]*c[2][1])
               - c[1][0]*(c[0][1]*c[2][2] - c[0][2]*c[2][1])
               + c[2][0]*(c[0][1]*c[1][2] - c[0][2]*c[1][1]))
        must(det == Z1, "det != +1")
        return c

    def check_h_real(bm, wit):
        must(type(wit) is dict and set(wit.keys()) == {"word", "H_int", "n_non_antidist_words", "max_dual_margin_approx"}, "H keys")
        must(type(wit["word"]) is list and len(wit["word"]) == 4, "H word len")
        wd = [strict_int(x, "w") for x in wit["word"]]
        must(all(0 <= x <= 2 for x in wd), "H word range")
        must(type(wit["H_int"]) is list and len(wit["H_int"]) == 3 and all(type(r) is list and len(r) == 3 for r in wit["H_int"]), "H 3x3")
        hi = [[strict_int(x, "h") for x in row] for row in wit["H_int"]]
        must(all(hi[i][j] == hi[j][i] for i in range(3) for j in range(3)) and hi[0][0]+hi[1][1]+hi[2][2] < 0, "H real")
        for k in range(4):
            o = [j for j in range(3) if j != wd[k]]
            b1, b2 = bm[k][o[0]], bm[k][o[1]]
            a00 = sum(b1[i]*hi[i][j]*b1[j] for i in range(3) for j in range(3))
            a01 = sum(b1[i]*hi[i][j]*b2[j] for i in range(3) for j in range(3))
            a11 = sum(b2[i]*hi[i][j]*b2[j] for i in range(3) for j in range(3))
            must(a11 > 0 and a00*a11 - a01*a01 > 0, "H real rev-Sylvester")

    def parse_w(wl):
        must(type(wl) is list and len(wl) >= 1, "w list")
        ws = []
        for pair in wl:
            must(type(pair) is list and len(pair) == 2, "w pair")
            num, den = strict_int(pair[0], "wn"), strict_int(pair[1], "wd")
            must(num > 0 and den > 0 and math.gcd(num, den) == 1, "bad w")
            ws.append(Fraction(num, den))
        must(sum(ws) == Z1, "sum w != 1")
        return ws

    def parse_onb(tr):
        must(type(tr) is list and len(tr) == 4, "onb len 4")
        out = []
        for k in range(4):
            must(type(tr[k]) is list and len(tr[k]) == 4, "onb vec len 4")
            x, y, z, d = [strict_int(v, "onb") for v in tr[k]]
            must(d > 0 and x*x + y*y + z*z == d*d and (k == 3 or (x, y, z)[k] == 0), "bad onb")
            out.append((Fraction(x, d), Fraction(y, d), Fraction(z, d)))
        return out

    must(type(fk) is dict and set(fk.keys()) == {
        "schema", "feat_names_33", "B1a_single_real_deg6", "B1b_mixture_real_deg8np", "B2_single_complex_hesse_pert_deg6"
    } and fk["schema"] == "pc1816_farkas_barriers_r8_v1", "farkas hdr")
    eye3 = ((Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1))
    # B1a
    b1a = fk["B1a_single_real_deg6"]
    must(type(b1a) is dict and set(b1a.keys()) == {"quaternions", "n_non_antidist_words", "max_tau_approx", "tuples_q3_onb", "weights_num_den", "non_antidist_witness"}, "B1a keys")
    must(type(b1a["quaternions"]) is list and len(b1a["quaternions"]) == 3 and all(type(q) is list and len(q) == 4 for q in b1a["quaternions"]), "B1a qs")
    bma = (eye3,) + tuple(qrot(q) for q in b1a["quaternions"])
    ma = [Z0] * 33
    for wd in itertools.product(range(3), repeat=4):
        fv = inv33_real([bma[x][wd[x]] for x in range(4)])
        for j in range(33):
            ma[j] += fv[j]
    wsa = parse_w(b1a["weights_num_den"])
    must(type(b1a["tuples_q3_onb"]) is list and len(b1a["tuples_q3_onb"]) == len(wsa), "B1a len mismatch")
    xa = [Z0] * 20
    for wi, tr in zip(wsa, b1a["tuples_q3_onb"]):
        fv = inv33_real(parse_onb(tr))
        for j in range(20):
            xa[j] += wi * fv[j]
    must(all(xa[j] * 81 == ma[j] for j in range(20)), "B1a mismatch")
    check_h_real(bma, b1a["non_antidist_witness"])

    # B1b
    b1b = fk["B1b_mixture_real_deg8np"]
    must(type(b1b) is dict and set(b1b.keys()) == {"tuples_q3_onb", "weights_a_num_den", "bases_quaternions", "weights_b_num_den", "non_antidist_witnesses"}, "B1b keys")
    wab = parse_w(b1b["weights_a_num_den"]); wbb = parse_w(b1b["weights_b_num_den"])
    must(type(b1b["tuples_q3_onb"]) is list and len(b1b["tuples_q3_onb"]) == len(wab), "B1b tups len")
    must(type(b1b["bases_quaternions"]) is list and len(b1b["bases_quaternions"]) == len(wbb), "B1b bases len")
    must(type(b1b["non_antidist_witnesses"]) is list and len(b1b["non_antidist_witnesses"]) == len(wbb), "B1b wits len")
    xba = [Z0] * 33
    for wi, tr in zip(wab, b1b["tuples_q3_onb"]):
        fv = inv33_real(parse_onb(tr))
        for j in range(33):
            xba[j] += wi * fv[j]
    xbb = [Z0] * 33
    for wi, qs_, wit in zip(wbb, b1b["bases_quaternions"], b1b["non_antidist_witnesses"]):
        must(type(qs_) is list and len(qs_) == 3 and all(type(q) is list and len(q) == 4 for q in qs_), "B1b q len")
        bmi = (eye3,) + tuple(qrot(q) for q in qs_)
        mi = [Z0] * 33
        for wd in itertools.product(range(3), repeat=4):
            fv = inv33_real([bmi[x][wd[x]] for x in range(4)])
            for j in range(33):
                mi[j] += fv[j]
        for j in range(33):
            xbb[j] += wi * mi[j] / 81
        check_h_real(bmi, wit)
    must(xba == xbb, "B1b mismatch")

    # B2 (using algebraic identities sr4*sr2 - sr6 - s_r4_disj etc. independently!)
    def inv20_qis(g):
        def n2(x): return (x[0]*x[0]+x[1]*x[1]+3*x[2]*x[2]+3*x[3]*x[3], Z0, 2*(x[0]*x[2]+x[1]*x[3]), Z0)
        def re(x): return (x[0], Z0, x[2], Z0)
        def im2(x): return (x[1]*x[1]+3*x[3]*x[3], Z0, 2*x[1]*x[3], Z0)
        def s_l(it):
            a = Q0
            for v in it:
                a = qa(a, v)
            return a
        def qsub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
        r2 = [[n2(g[i][j]) for j in range(4)] for i in range(4)]
        r4 = [[qm(r2[i][j], r2[i][j]) for j in range(4)] for i in range(4)]
        sr2 = s_l(r2[i][j] for i in range(4) for j in range(i))
        sr4 = s_l(r4[i][j] for i in range(4) for j in range(i))
        sr6 = s_l(qm(r2[i][j], r4[i][j]) for i in range(4) for j in range(i))
        sp2 = s_l(qm(r2[a][b], r2[c][d]) for (a, b), (c, d) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))))
        sadj = qs(Fraction(1, 2), qsub(qsub(qm(sr2, sr2), sr4), qs(Fraction(2), sp2)))
        s_r4_disj = s_l(qa(qm(r4[a][b], r2[c][d]), qm(r2[a][b], r4[c][d])) for (a, b), (c, d) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))))
        s_r4_adj = qsub(qsub(qm(sr4, sr2), sr6), s_r4_disj)
        s_star = s_l(qm(qm(r2[i][(i+1)%4], r2[i][(i+2)%4]), r2[i][(i+3)%4]) for i in range(4))
        tris = ((0,1,2),(0,1,3),(0,2,3),(1,2,3))
        s_tri2 = s_l(qm(qm(r2[i][j], r2[j][k]), r2[k][i]) for i, j, k in tris)
        s_path3 = qs(Fraction(1, 2), s_l(qm(qm(r2[a][b], r2[b][c]), r2[c][d]) for a, b, c, d in itertools.permutations(range(4))))
        t3 = [qm(qm(g[i][j], g[j][k]), g[k][i]) for i, j, k in tris]
        t3r = [re(x) for x in t3]
        t3_re = s_l(t3r); t3_re2 = s_l(qm(x, x) for x in t3r); t3_im2 = s_l(im2(x) for x in t3)
        t3_pr = qs(Fraction(1, 2), qsub(qm(t3_re, t3_re), t3_re2))
        in_t3 = s_l(qm(s_l((r2[i][j], r2[j][k], r2[k][i])), tr) for (i, j, k), tr in zip(tris, t3r))
        out_t3 = qsub(qm(sr2, t3_re), in_t3)
        cycs = ((0,1,2,3),(0,1,3,2),(0,2,1,3))
        q4r = [re(qm(qm(g[a][b], g[b][c]), qm(g[c][d], g[d][a]))) for a, b, c, d in cycs]
        q4_re = s_l(q4r)
        in_q4 = s_l(qm(s_l((r2[a][b], r2[b][c], r2[c][d], r2[d][a])), qr) for (a, b, c, d), qr in zip(cycs, q4r))
        diag_q4 = qsub(qm(sr2, q4_re), in_q4)
        vec = (Q1, sr2, t3_re, sr4, sadj, sp2, q4_re, in_t3, out_t3, sr6, s_r4_adj, s_r4_disj,
               s_star, s_tri2, s_path3, t3_re2, t3_im2, t3_pr, in_q4, diag_q4)
        for v in vec:
            must(v[1] == 0 and v[2] == 0 and v[3] == 0, f"non-Q B2 inv {v}")
        return [v[0] for v in vec]

    b2 = fk["B2_single_complex_hesse_pert_deg6"]
    pa, pb, pd = [strict_int(x, "abd") for x in b2["eisenstein_phase_abd"]]
    must(pd > 0 and pa*pa + 3*pb*pb == pd*pd and pb != 0, "B2 phase")
    fc = ((Q1, Q1, Q1), (Q1, OM, OM2), (Q1, OM2, OM))
    mdq = lambda dg, cl: tuple(qm(dg[t], cl[t]) for t in range(3))
    pe = (Fraction(pa, pd), Z0, Z0, Fraction(pb, pd)); pec = qc(pe)
    bc = (((Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)), fc,
          tuple(mdq((Q1, OM, OM), c) for c in fc),
          tuple(mdq((Q1, qm(OM2, pe), qm(OM2, pec)), c) for c in fc))
    n2s = (1, 3, 3, 3)
    def gh(cols):
        g = [[Q1]*4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                ip = Q0
                for t in range(3):
                    ip = qa(ip, qm(qc(cols[i][t]), cols[j][t]))
                pr = n2s[i] * n2s[j]
                g[i][j] = qs(Fraction(1, 3), ip) if pr == 9 else (qm((Z0, Z0, Fraction(1, 3), Z0), ip) if pr == 3 else ip)
        return g
    hp = [Z0] * 20
    for wd in itertools.product(range(3), repeat=4):
        fv = inv20_qis(gh([bc[x][wd[x]] for x in range(4)]))
        for j in range(20):
            hp[j] += fv[j]
    def ep(t):
        must(type(t) is list and len(t) == 3, "ep list")
        a, b, d = [strict_int(x, "ep") for x in t]
        must(d > 0 and a*a + 3*b*b == d*d, "ep")
        return (Fraction(a, d), Z0, Z0, Fraction(b, d))
    must(type(b2) is dict and set(b2.keys()) == {"eisenstein_phase_abd", "n_non_antidist_words", "max_tau_approx",
         "tuples_desc", "int_eis_povms", "weights_num_den", "non_antidist_witness"}, "B2 keys")
    must(type(b2["int_eis_povms"]) is dict and len(b2["int_eis_povms"]) == 0, "B2 int_eis_povms")
    wsc = parse_w(b2["weights_num_den"])
    must(type(b2["tuples_desc"]) is list and len(b2["tuples_desc"]) == len(wsc), "B2 tups len")
    xc = [Z0] * 20
    for wi, ds in zip(wsc, b2["tuples_desc"]):
        must(type(ds) is list and len(ds) >= 2 and type(ds[0]) is str, "B2 desc")
        kd = ds[0]
        if kd == "hesse":
            hb = (((Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)), fc,
                  tuple(mdq((Q1, OM, OM), c) for c in fc), tuple(mdq((Q1, OM2, OM2), c) for c in fc))
            fv = inv20_qis(gh([hb[x][strict_int(ds[1][x], "hw")] for x in range(4)]))
        elif kd == "onb_eis":
            cols = []
            for k in range(3):
                zp, a, b, c, ph = ds[1 + k]
                zp, a, b, c = strict_int(zp, "z"), strict_int(a, "a"), strict_int(b, "b"), strict_int(c, "c")
                must(zp == k and c > 0 and a*a + b*b == c*c, "onb_eis")
                v = [Q0, Q0, Q0]; ot = [i for i in range(3) if i != zp]
                v[ot[0]] = (Fraction(a, c), Z0, Z0, Z0); v[ot[1]] = qs(Fraction(b, c), ep(ph))
                cols.append(v)
            x3, y3, z3, d3, p1, p2 = ds[4]
            x3, y3, z3, d3 = strict_int(x3, "x"), strict_int(y3, "y"), strict_int(z3, "z"), strict_int(d3, "d")
            must(d3 > 0 and x3*x3 + y3*y3 + z3*z3 == d3*d3, "onb3")
            cols.append([(Fraction(x3, d3), Z0, Z0, Z0), qs(Fraction(y3, d3), ep(p1)), qs(Fraction(z3, d3), ep(p2))])
            g = [[Q0]*4 for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    ip = Q0
                    for t in range(3):
                        ip = qa(ip, qm(qc(cols[i][t]), cols[j][t]))
                    g[i][j] = ip
                must(g[i][i] == Q1, "onb_eis norm")
            fv = inv20_qis(g)
        elif kd == "r1111_eis":
            cols = []
            for k, (a, b, c, ph, rot) in enumerate(ds[1]):
                a, b, c, rot = strict_int(a, "a"), strict_int(b, "b"), strict_int(c, "c"), strict_int(rot, "r")
                must(c > 0 and a*a + b*b == c*c and rot in (0, 1, 2), "r_eis")
                idx = [i for i in range(4) if i != k]; idx = idx[rot:] + idx[:rot]
                u = qm((Z0, Z0, Z0, Fraction(a, c)), ep(ph)); w = (Fraction(b, c), Z0, Z0, Z0)
                v = [Q0]*4; v[idx[0]] = qa(u, w); v[idx[1]] = qa(w, qs(-Z1, u)); v[idx[2]] = qs(Fraction(-2), w)
                must(v[k] == Q0 and qa(qa(v[0], v[1]), qa(v[2], v[3])) == Q0, "r_eis H_k")
                cols.append(v)
            g = [[qs(Fraction(1, 6), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            must(all(g[i][i] == Q1 for i in range(4)), "r_eis norm")
            fv = inv20_qis(g)
        elif kd == "r1111_om":
            cols = []
            for k, (a, b, c, ph) in enumerate(ds[1]):
                a, b, c = strict_int(a, "a"), strict_int(b, "b"), strict_int(c, "c")
                must(c > 0 and a*a + b*b == c*c, "r_om")
                idx = [i for i in range(4) if i != k]
                al = qs(Fraction(a, c), ep(ph)); be = (Fraction(b, c), Z0, Z0, Z0)
                v = [Q0]*4; v[idx[0]] = qa(al, be); v[idx[1]] = qa(qm(al, OM), qm(be, OM2)); v[idx[2]] = qa(qm(al, OM2), qm(be, OM))
                must(v[k] == Q0 and qa(qa(v[0], v[1]), qa(v[2], v[3])) == Q0, "r_om H_k")
                cols.append(v)
            g = [[qs(Fraction(1, 3), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            must(all(g[i][i] == Q1 for i in range(4)), "r_om norm")
            fv = inv20_qis(g)
        elif kd == "r1111_v3z":
            cols = []
            for k, (xk, yk, pk, qk, ck, ph) in enumerate(ds[1]):
                xk, yk, pk, qk, ck = [strict_int(z, "v3") for z in (xk, yk, pk, qk, ck)]
                must(ck > 0 and 2*(xk*xk+3*yk*yk) + pk*pk+3*qk*qk == 3*ck*ck, "v3z")
                u = qm((Fraction(xk, ck), Z0, Z0, Fraction(yk, ck)), ep(ph))
                w = (Fraction(pk, ck), Z0, Z0, Fraction(qk, ck))
                v = [Q0]*4; ot = [i for i in range(3) if i != k]
                v[ot[0]] = u; v[ot[1]] = qs(-Z1, u); v[3] = w
                must(v[k] == Q0 and qa(qa(v[0], v[1]), v[2]) == Q0, "v3z H_k")
                cols.append(v)
            a3, b3, c3, ph3 = ds[2]
            a3, b3, c3 = strict_int(a3, "a3"), strict_int(b3, "b3"), strict_int(c3, "c3")
            must(c3 > 0 and a3*a3 + b3*b3 == c3*c3, "v3z3")
            al = qs(Fraction(a3, c3), ep(ph3)); be = (Fraction(b3, c3), Z0, Z0, Z0)
            v3 = [qa(al, be), qa(qm(al, OM), qm(be, OM2)), qa(qm(al, OM2), qm(be, OM)), Q0]
            must(qa(qa(v3[0], v3[1]), v3[2]) == Q0, "v3z3 H_3")
            cols.append(v3)
            g = [[qs(Fraction(1, 3), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            must(all(g[i][i] == Q1 for i in range(4)), "v3z norm")
            fv = inv20_qis(g)
        else:
            raise IndepFail(f"unknown B2 kind {kd!r}")
        for j in range(20):
            xc[j] += wi * fv[j]
    must(all(xc[j] * 81 == hp[j] for j in range(20)), "B2 mismatch")
    # Independent B2 dual H reverse-Sylvester check
    wc = b2["non_antidist_witness"]
    must(type(wc) is dict and set(wc.keys()) == {"word", "H_zis3", "n_non_antidist_words", "max_dual_margin_approx", "word_tau_approx"}, "B2 H keys")
    must(type(wc["word"]) is list and len(wc["word"]) == 4, "B2 wd len")
    wdc = [strict_int(x, "wdc") for x in wc["word"]]
    must(all(0 <= x <= 2 for x in wdc), "B2 wd range")
    must(type(wc["H_zis3"]) is list and len(wc["H_zis3"]) == 3
         and all(type(r) is list and len(r) == 3 and all(type(e) is list and len(e) == 2 for e in r) for r in wc["H_zis3"]), "B2 H 3x3")
    hm = [[(Fraction(strict_int(e[0], "hr")), Z0, Z0, Fraction(strict_int(e[1], "hi"))) for e in row] for row in wc["H_zis3"]]
    must(all(hm[i][i][3] == 0 for i in range(3)), "B2 H diag im")
    must(all(hm[i][j] == qc(hm[j][i]) for i in range(3) for j in range(3)), "B2 H herm")
    must(hm[0][0][0] + hm[1][1][0] + hm[2][2][0] < 0, "B2 H trace")
    for k in range(4):
        ots = [c for c in range(3) if c != wdc[k]]
        b1, b2_ = bc[k][ots[0]], bc[k][ots[1]]
        def hq(u, v):
            acc = Q0
            for i in range(3):
                for j in range(3):
                    acc = qa(acc, qm(qc(u[i]), qm(hm[i][j], v[j])))
            return acc
        h00, h01, h11 = hq(b1, b1), hq(b1, b2_), hq(b2_, b2_)
        det = h00[0]*h11[0] - h01[0]*h01[0] - 3*h01[3]*h01[3]
        must(h11[0] > 0 and det > 0, "B2 H rev-Sylvester")

    # Quick independent Hesse B0 81-word + 72-orbit unique POVM & 4H check
    hb = (((Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)), fc,
          tuple(mdq((Q1, OM, OM), c) for c in fc), tuple(mdq((Q1, OM2, OM2), c) for c in fc))
    n9 = n72 = 0
    for wd in itertools.product(range(3), repeat=4):
        iv = inv20_qis(gh([hb[x][wd[x]] for x in range(4)]))
        if (iv[2], iv[16], iv[6]) == (Z0, Fraction(4, 27), Fraction(-1, 3)):
            n9 += 1
        elif (iv[2], iv[16], iv[6]) == (Fraction(1, 2), Fraction(7, 108), Fraction(1, 6)):
            n72 += 1
        else:
            raise IndepFail(f"unexpected Hesse word {wd}")
    must(n9 == 9 and n72 == 72, "Hesse 9+72")


def main():
    t0 = time.time()
    print("=========================================================================")
    print("Independent Zero-Shared-Import Verifier: verify_c2_sos_r8_indep.py")
    print(f"Python {sys.version.split()[0]} (reverse-order Fraction LDL^T, BFS B&B)")
    print("=========================================================================")

    # 1. All-C^d certs
    c1, _ = load_gz_strict(os.path.join(CDIR, "cert_allcd_2sp2_sr2.json.gz"))
    c2, _ = load_gz_strict(os.path.join(CDIR, "cert_allcd_fc2_32_27.json.gz"))
    b1 = check_allcd_indep(c1, "2sp2_plus_sr2_le_4", 4, 1, "A1")
    b2 = check_allcd_indep(c2, "fc2_sp2_plus_sab_le_32_27", 32, 27, "A2")
    print(f"[INDEP PASS] All-C^d A1 & A2 ({b1+b2} blocks reverse-LDL^T, 2x6,561 Z eqs, {time.time()-t0:.2f}s)")

    # 2. C^3 phase-free matrix-SOS certs (6 d4 + R6 pinned)
    ts = time.time()
    setup = build_c3_indep()
    tot_b = b1 + b2; tot_eq = 0
    d4_manifest = (
        ("cert_d4_111.json.gz", ("sp2_sab_sr2_le_3751_1000",    1, 1, 1, 3751, 1000)),
        ("cert_d4_211.json.gz", ("2sp2_sab_sr2_le_4291_1000",   2, 1, 1, 4291, 1000)),
        ("cert_d4_522.json.gz", ("5sp2_2sab_2sr2_le_9201_1000", 5, 2, 2, 9201, 1000)),
        ("cert_d4_432.json.gz", ("4sp2_3sab_2sr2_le_9001_1000", 4, 3, 2, 9001, 1000)),
        ("cert_d4_321.json.gz", ("3sp2_2sab_sr2_le_5251_1000",  3, 2, 1, 5251, 1000)),
        ("cert_d4_221.json.gz", ("2sp2_2sab_sr2_le_4751_1000",  2, 2, 1, 4751, 1000)),
    )
    c_d4_0 = None
    spec_0 = d4_manifest[0][1]
    for fn, esp in d4_manifest:
        co, _ = load_gz_strict(os.path.join(CDIR, fn))
        if c_d4_0 is None:
            c_d4_0 = co
        nb, ne = check_matrix_sos_indep(co, False, setup, exp_spec=esp)
        tot_b += nb; tot_eq += ne
    r6, r6_sha = load_gz_strict(R6_PATH)
    must(r6_sha == R6_PIN, "R6 SHA-256 mismatch")
    nb6, ne6 = check_matrix_sos_indep(r6, True, setup)
    tot_b += nb6; tot_eq += ne6
    print(f"[INDEP PASS] 6 d4 + R6 cert_c2_exact_t1 ({tot_b} total blocks reverse-LDL^T, {tot_eq:,} forward-scattered Z eqs, {time.time()-ts:.2f}s)")

    # 3. Independent BFS 3D water-filling B&B
    tb = time.time()
    for nm, args in (
        ("alt34<=0",       (12, -23, 13, 34, 0, Z0,              Fraction(41, 45))),
        ("lam53<=0",       (35, -67, 38, 99, 0, Z0,              Fraction(119, 129))),
        ("pure28<=2/5",    (10, -19, 11, 28, 0, Fraction(2, 5),  Z1)),
        ("exact31_noS<=3/20", (11, -21, 12, 31, 0, Fraction(3, 20), Z1)),
        ("exact31<=7/8",   (11, -21, 12, 31, 2, Fraction(7, 8),  Z1)),
    ):
        ok, cnt = bnb_bfs_indep(*args)
        must(ok, f"BFS B&B failed for {nm} at {cnt}")
    print(f"[INDEP PASS] All 5 C^3 BFS water-filling 3D B&B certificates ({time.time()-tb:.2f}s)")

    # 4. Independent bracket sign checks against archived receipt
    rec = load_json_strict_str(open(os.path.join(RDIR, "c2_sos_exact_summary_r8.json"), encoding="utf-8").read())
    bt = rec["sec5_universal_4xB_bounds"]["bounds_by_theorem"]
    for nm, fn in (
        ("A1_allcd_2sp2_sr2", lambda x: 6*x*x + 6*x - 4),
        ("A3_simple_sharp",   lambda x: 21*x*x - 12*x + 1),
        ("A5s_alt34_sharp",   lambda x: 43*x*x - 23*x + 2),
        ("A5s2_lam53_sharp",  lambda x: 753*x*x - 402*x + 35),
        ("A5e_exact31_noS",   lambda x: 237*x*x - 126*x + Fraction(217, 20)),
        ("A5_pure28_le_2_5",  lambda x: 180*x*x - 95*x + 8),
    ):
        xlo = Fraction(bt[nm]["TrG2"]["lo"]); xhi = Fraction(bt[nm]["TrG2"]["hi"])
        must(fn(xlo) < 0 < fn(xhi) and (xhi - xlo) <= Fraction(2, 10**9), f"bad TrG2 bracket {nm}")
        l1hi = Fraction(bt[nm]["lambda1"]["hi"]); l3lo = Fraction(bt[nm]["lambda3"]["lo"])
        must((3*l1hi - 1)**2 > 6*xhi - 2 and (1 - 3*l3lo)**2 > 6*xhi - 2, f"bad l1/l3 {nm}")
        srlo = Fraction(bt[nm]["s3_over_s1"]["lo"])
        r_test = srlo * srlo
        must((1 - 2*xhi)*(1 + r_test*r_test) - 2*xhi*r_test > 0, f"bad s3/s1 {nm}")
    print("[INDEP PASS] All universal 4xB rational brackets verified directly against quadratic roots")

    # 5. Independent Part B (B0 + B1a + B1b + B2)
    tp = time.time()
    fk, _ = load_gz_strict(os.path.join(CDIR, "cert_farkas_barriers_r8.json.gz"))
    check_part_b_indep(fk)
    print(f"[INDEP PASS] Part B exact replay (Hesse B0 81=9+72, B1a 19 invs + H, B1b 33/33 + 5 H, B2 20 + H, {time.time()-tp:.2f}s)")

    # 6. 15 independent tamper controls (incl. reverse-corner PD break, swap, zip len, bool)
    def rej(fn):
        try:
            fn()
        except (IndepFail, ValueError, KeyError, TypeError):
            return
        raise AssertionError("Independent tamper NOT rejected!")

    rej(lambda: load_json_strict_str('{"x":1,"x":2}'))
    rej(lambda: load_json_strict_str('{"x":NaN}'))
    rej(lambda: strict_int(False, "b"))
    rej(lambda: strict_int(2.0, "f"))
    rej(lambda: must(reverse_ldlt_strict_pd([[2, 0, 0], [0, 1, 1], [0, 1, 1]])[0], "rev"))
    rej(lambda: must(reverse_ldlt_strict_pd([[2, 0, 0], [0, 2, 0], [0, 0, 0]])[0], "corner"))
    m1 = copy.deepcopy(c1); m1["use_dnn"] = True; rej(lambda: check_allcd_indep(m1, "2sp2_plus_sr2_le_4", 4, 1, "A1"))
    m2 = copy.deepcopy(c1); m2["blocks"]["1100"]["W_upper_int"][-1] += 1; rej(lambda: check_allcd_indep(m2, "2sp2_plus_sr2_le_4", 4, 1, "A1"))
    k0 = next(iter(c_d4_0["blocks"]))
    m3 = copy.deepcopy(c_d4_0); m3["blocks"][k0]["W_upper_int"][-1] -= 10**12; rej(lambda: check_matrix_sos_indep(m3, False, setup, exp_spec=spec_0))
    m4 = copy.deepcopy(c_d4_0); m4["blocks"][k0]["W_upper_int"][0] += 1; rej(lambda: check_matrix_sos_indep(m4, False, setup, exp_spec=spec_0))
    m5 = copy.deepcopy(fk); m5["B1a_single_real_deg6"]["weights_num_den"][0][0] += 1; rej(lambda: check_part_b_indep(m5))
    m6 = copy.deepcopy(fk); m6["B2_single_complex_hesse_pert_deg6"]["non_antidist_witness"]["H_zis3"][0][0][0] = 10**9; rej(lambda: check_part_b_indep(m6))
    # 3 manifest/length/bool regression controls
    rej(lambda: check_matrix_sos_indep(c_d4_0, False, setup, exp_spec=d4_manifest[2][1]))
    m7 = copy.deepcopy(fk); m7["B1a_single_real_deg6"]["tuples_q3_onb"].append([[0, 0, 1, 1]] * 4); rej(lambda: check_part_b_indep(m7))
    m8 = copy.deepcopy(fk); m8["B1a_single_real_deg6"]["non_antidist_witness"]["H_int"][0][1] = True; rej(lambda: check_part_b_indep(m8))
    print(f"[INDEP PASS] 15/15 independent tamper controls rejected | TOTAL = {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
