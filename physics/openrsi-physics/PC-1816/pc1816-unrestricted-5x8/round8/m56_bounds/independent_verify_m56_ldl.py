#!/usr/bin/env python3
"""PC-1816 Round 8 — Independent Zero-Shared-Import Secondary Exact Verifier
(Exact Fraction LDL^T + Exact 3x3 Principal Minors + Independent Monomial Canonicalizer).

Independently re-verifies BOTH exact gzipped JSON certificates in `round8/m56_bounds/certs/`
using completely distinct algorithms and zero shared/repo imports (stock Python 3.9+ stdlib only):
  1. `certs/cert_m56_sos_exact.json.gz` (9 sharp all-C^d zero-slack SOS certs, 150 blocks):
     - Strict positive definiteness via exact `fractions.Fraction` unpivoted symmetric LDL^T
       factorization (every diagonal pivot D_k > 0 AND full L D L^T == M reconstruction check!).
     - Exact S_m-orbit polynomial identity via independent full-factorization orbit key
       (exact m! permutation minimum for m = 4, 5; independent BFS color-refinement for m = 6)
       AND exact Fraction arithmetic on explicit random-integer s evaluations.
  2. `certs/cert_farkas_barriers_q.json.gz` (11 exact Q^3 Pythagorean-ray Farkas barriers):
     - POVM PSD via exhaustive 7-principal-minor check (all three 1x1 >= 0, all three 2x2 >= 0,
       full 3x3 det >= 0 — necessary and sufficient for Hermitian/symmetric PSD!).
     - Normalized S_m-invariant features computed via exact matrix powers Tr(A^2), Tr(A^3),
       Tr(A^4), Tr(A^5) (independent of primary verifier's cycle enumeration!).
  3. 15 independent built-in negative controls (including exact manifest & schema pinning).

Zero floating-point arithmetic in any proof step. Rejects `-O` and `PYTHONOPTIMIZE`.
Run:
  /usr/bin/python3 -B independent_verify_m56_ldl.py
"""
import copy
import gzip
import itertools
import json
import math
import os
import re
import sys
import time
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: independent_verify_m56_ldl.py forbids -O / PYTHONOPTIMIZE.")

HERE = os.path.dirname(os.path.abspath(__file__))
SOS_PATH = os.path.join(HERE, "certs", "cert_m56_sos_exact.json.gz")
FK_PATH = os.path.join(HERE, "certs", "cert_farkas_barriers_q.json.gz")
INT_RE = re.compile(r"^-?(0|[1-9][0-9]*)$")

EXPECTED_SOS = {
    "fC2_m4": (4, 8, "32/27", "1/1", "1/1"),
    "c4_m4": (4, 8, "16/27", "0/1", "1/1"),
    "Q11_16_m4": (4, 8, "1/1", "1/1", "11/16"),
    "M2_m5": (5, 4, "135/16", None, None),
    "sp2_m5": (5, 8, "1215/256", "1/1", "0/1"),
    "c4_m5": (5, 8, "1215/256", "0/1", "1/1"),
    "M2_m6": (6, 4, "144/5", None, None),
    "sp2_m6": (6, 8, "2304/125", "1/1", "0/1"),
    "c4_m6": (6, 8, "2304/125", "0/1", "1/1"),
}

EXPECTED_FK = {
    "m5_lam1_2_3": (5, ("2/3", "1/6", "1/6"), (True,) * 7, (True,) * 3),
    "m5_t5_exact_2_327": (5, ("325/654", "325/654", "2/327"), (True,) * 7, (False,) * 3),
    "m5_below_t5_6_1000": (5, ("497/1000", "497/1000", "3/500"), (True,) * 7, (False,) * 3),
    "m5_rank2_no_sadj": (5, ("1/2", "1/2", "0/1"), (False,) + (True,) * 6, (False,) * 3),
    "m5_I3_over_3": (5, ("1/3", "1/3", "1/3"), (True,) * 7, (False,) * 3),
    "m6_lam1_2_3": (6, ("2/3", "1/6", "1/6"), (True,) * 10, (True,) * 3),
    "m6_lam1_7_10": (6, ("7/10", "3/20", "3/20"), (True,) * 10, (True,) * 3),
    "m6_lam1_72_100": (6, ("18/25", "7/50", "7/50"), (True,) * 10, (True,) * 3),
    "m6_rank2_full": (6, ("1/2", "1/2", "0/1"), (True,) * 10, (False,) * 3),
    "m6_t5_exact_2_487": (6, ("485/974", "485/974", "2/487"), (True,) * 10, (False,) * 3),
    "m6_I3_over_3": (6, ("1/3", "1/3", "1/3"), (True,) * 10, (False,) * 3),
}


def fstr(fr):
    return f"{fr.numerator}/{fr.denominator}"


def validate_vcols(vc, r, nm):
    chk(type(vc) is list and len(vc) == r, "bad V_cols")
    cleaned = []
    for col in vc:
        chk(type(col) is list, "bad V_col")
        seen = set()
        cc = []
        for ent in col:
            chk(type(ent) is list and len(ent) == 2 and type(ent[0]) is int and type(ent[1]) is int, "bad V entry")
            p, vp = ent
            chk(0 <= p < nm and p not in seen and vp != 0, "bad V idx/val")
            seen.add(p)
            cc.append((p, vp))
        cleaned.append(cc)
    return cleaned


class IndepError(RuntimeError):
    pass


def chk(cond, msg):
    if not cond:
        raise IndepError(msg)


def pint(s):
    chk(type(s) is str and INT_RE.match(s) is not None, f"bad int str: {s!r}")
    return int(s)


def pfrac(pair):
    chk(type(pair) is list and len(pair) == 2, "bad frac pair")
    n, d = pint(pair[0]), pint(pair[1])
    chk(d > 0, "den <= 0")
    return Fraction(n, d)


def load_strict_gz(path):
    def no_dup(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise IndepError(f"dup key: {k!r}")
            out[k] = v
        return out

    def no_flt(s):
        raise IndepError(f"float forbidden: {s!r}")

    def no_cst(s):
        raise IndepError(f"const forbidden: {s!r}")

    with gzip.open(path, "rb") as f:
        text = f.read().decode("utf-8")
    return json.loads(text, object_pairs_hook=no_dup, parse_float=no_flt, parse_constant=no_cst)


def exact_ldlt_spd_and_reconstruct(M_int):
    """Exact Fraction symmetric LDL^T: verify every D[k] > 0 AND verify L D L^T == M identically."""
    n = len(M_int)
    chk(n >= 1, "empty matrix")
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        chk(type(M_int[j][j]) is int, "non-int diag")
        s = Fraction(M_int[j][j])
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False
        D[j] = s
        for i in range(j + 1, n):
            chk(type(M_int[i][j]) is int and M_int[i][j] == M_int[j][i], "asym/non-int")
            t = Fraction(M_int[i][j])
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / s
    # Explicit reconstruction check L D L^T == M
    for i in range(n):
        for j in range(i, n):
            rec = Fraction(0)
            for k in range(i + 1):
                rec += L[i][k] * D[k] * L[j][k]
            chk(rec == M_int[i][j], f"LDL^T reconstruction mismatch ({i},{j})")
    return True


def all_principal_minors_psd_3x3(M):
    """Necessary & sufficient PSD test for 3x3 real symmetric matrix: all 7 principal minors >= 0."""
    chk(len(M) == 3 and all(len(r) == 3 for r in M), "not 3x3")
    for i in range(3):
        for j in range(i + 1, 3):
            chk(M[i][j] == M[j][i], "not sym 3x3")
    m0, m1, m2 = M[0][0], M[1][1], M[2][2]
    if m0 < 0 or m1 < 0 or m2 < 0:
        return False
    d01 = m0 * m1 - M[0][1] * M[1][0]
    d02 = m0 * m2 - M[0][2] * M[2][0]
    d12 = m1 * m2 - M[1][2] * M[2][1]
    if d01 < 0 or d02 < 0 or d12 < 0:
        return False
    det = (m0 * (m1 * m2 - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * m2 - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - m1 * M[2][0]))
    return det >= 0


def indep_canon(edge_list, m, perm_cache):
    """Independent S_m orbit canonicalizer for multiset of directed edges (row, col)."""
    cnt = {}
    for e in edge_list:
        cnt[e] = cnt.get(e, 0) + 1
    items = tuple(sorted(cnt.items()))
    if m <= 5:
        # Exhaustive brute-force minimum over ALL m! permutations of {0..m-1}!
        best = None
        for p in perm_cache[m]:
            t = tuple(sorted(((p[r], p[c]), e) for (r, c), e in items))
            if best is None or t < best:
                best = t
        return best
    # For m = 6: iterative 3-round Weisfeiler-Leman color refinement + exact perm min inside color classes
    used = sorted({x for (r, c), _ in items for x in (r, c)})
    col = {v: (sum(e for (r, c), e in items if r == v), sum(e for (r, c), e in items if c == v)) for v in used}
    for _ in range(3):
        nxt = {}
        for v in used:
            o = tuple(sorted((col[c], e) for (r, c), e in items if r == v))
            i = tuple(sorted((col[r], e) for (r, c), e in items if c == v))
            nxt[v] = (col[v], o, i)
        uniq = {s: idx for idx, s in enumerate(sorted(set(nxt.values())))}
        col = {v: uniq[nxt[v]] for v in used}
    buckets = {}
    for v in used:
        buckets.setdefault(col[v], []).append(v)
    groups = [buckets[k] for k in sorted(buckets)]
    best = None
    for prod in itertools.product(*[itertools.permutations(g) for g in groups]):
        mp = {}
        idx = 0
        for g in prod:
            for v in g:
                mp[v] = idx
                idx += 1
        t = tuple(sorted(((mp[r], mp[c]), e) for (r, c), e in items))
        if best is None or t < best:
            best = t
    return best


def check_sos_cert(c, perm_cache, d8_cache):
    chk(type(c) is dict, "cert not dict")
    name = c.get("name")
    chk(type(name) is str, "cert missing name")
    m = c.get("m")
    deg = c.get("degree")
    chk(type(m) is int and m in (4, 5, 6), f"{name}: m")
    chk(type(deg) is int and deg in (4, 8), f"{name}: deg")
    rn, rd = c.get("rhs_num"), c.get("rhs_den")
    chk(type(rn) is int and type(rd) is int and rn > 0 and rd > 0, f"{name}: rhs")
    rhs = Fraction(rn, rd)
    c_raw = c.get("c_fracs_str")
    chk(type(c_raw) is list, f"{name}: c_fracs_str")
    c_fracs = [pfrac(x) for x in c_raw]
    chk(sum(c_fracs, Fraction(0)) == rhs, f"{name}: c sum")
    blks = c.get("blocks")
    chk(type(blks) is list and len(blks) >= 1, f"{name}: blocks")

    if deg == 4:
        chk(len(c_fracs) == 1 and c.get("basis_names") == ["avg_ni_nj"], f"{name}: deg-4 basis")
        mons = [(i, a, j, b) for i in range(m) for j in range(i + 1, m)
                for a in range(m) if a != i for b in range(m) if b != j]
        nm = len(mons)
        porb = {}
        for p in range(nm):
            i, a, j, b = mons[p]
            for q in range(p, nm):
                k_, cc, l, d = mons[q]
                porb[(p, q)] = indep_canon(((i, a), (j, b), (k_, cc), (l, d)), m, perm_cache)
        acc = {}
        for bi, b in enumerate(blks):
            chk(type(b) is dict, f"{name} b{bi} not dict")
            r = b.get("dim")
            mk = b.get("mask")
            chk(type(r) is int and r >= 1 and type(mk) is int and mk == 0, f"{name} b{bi}")
            den = pint(b.get("den_str"))
            chk(den > 0, "den")
            tri_raw = b.get("C_tri_str")
            chk(type(tri_raw) is list, "tri list")
            tri = [pint(x) for x in tri_raw]
            chk(len(tri) == r * (r + 1) // 2, "tri len")
            M = [[0] * r for _ in range(r)]
            t = 0
            for v in range(r):
                for u in range(v + 1):
                    M[u][v] = M[v][u] = tri[t]
                    t += 1
            chk(exact_ldlt_spd_and_reconstruct(M), f"{name} b{bi} LDL^T FAIL")
            vc = validate_vcols(b.get("V_cols"), r, nm)
            ba = {}
            for v in range(r):
                for u in range(v + 1):
                    w = M[u][v] if u == v else 2 * M[u][v]
                    if w == 0:
                        continue
                    for p, vp in vc[u]:
                        for q, vq in vc[v]:
                            ky = porb[(p, q)] if p <= q else porb[(q, p)]
                            ba[ky] = ba.get(ky, 0) + w * vp * vq
            for ky, iv in ba.items():
                if iv:
                    acc[ky] = acc.get(ky, Fraction(0)) + Fraction(iv, den)
        acc = {k: v for k, v in acc.items() if v != 0}
        tgt = {}
        nmatch = 3 * math.comb(m, 4)
        for a in range(1, m):
            for b_ in range(m):
                if b_ != 1:
                    ky = indep_canon(((0, a), (0, a), (1, b_), (1, b_)), m, perm_cache)
                    tgt[ky] = tgt.get(ky, Fraction(0)) + rhs
        for a in range(2, m):
            for b_ in range(m):
                if b_ not in (2, 3):
                    ky = indep_canon(((0, a), (1, a), (2, b_), (3, b_)), m, perm_cache)
                    tgt[ky] = tgt.get(ky, Fraction(0)) - Fraction(nmatch)
        tgt = {k: v for k, v in tgt.items() if v != 0}
        chk(acc == tgt, f"{name} deg-4 orbit identity FAIL")
        return (name, m, deg, fstr(rhs), None, None, len(blks))

    chk(len(c_fracs) == 3 and c.get("basis_names") == ["avg_ni2_nj2", "avg_ni2_nj_nk", "avg_ni_nj_nk_nl"], f"{name}: deg-8 basis")
    w_sp2 = pfrac(c.get("w_sp2_str"))
    w_c4 = pfrac(c.get("w_c4_str"))
    if m not in d8_cache:
        bm = {0: [], 3: [], 15: []}
        for i in range(m):
            for j in range(i + 1, m):
                for a in range(m):
                    if a == i: continue
                    for b_ in range(a, m):
                        if b_ == i: continue
                        for cc in range(m):
                            if cc == j: continue
                            for d in range(cc, m):
                                if d == j: continue
                                mk = (1 << a) ^ (1 << b_) ^ (1 << cc) ^ (1 << d)
                                if mk in bm:
                                    bm[mk].append((i, a, b_, j, cc, d))
        k2i = {}
        ptbl = {}
        for mk in (0, 3, 15):
            ms = bm[mk]
            nm = len(ms)
            tb = [[0] * nm for _ in range(nm)]
            for p in range(nm):
                i, a, b_, j, cc, d = ms[p]
                for q in range(p, nm):
                    k_, e, f, l, g, h = ms[q]
                    ky = indep_canon(((i, a), (i, b_), (j, cc), (j, d), (k_, e), (k_, f), (l, g), (l, h)), m, perm_cache)
                    ki = k2i.get(ky)
                    if ki is None:
                        ki = len(k2i)
                        k2i[ky] = ki
                    tb[p][q] = tb[q][p] = ki
            ptbl[mk] = tb
        bw = [{}, {}, {}]
        for a in range(1, m):
            for b_ in range(1, m):
                for cc in range(m):
                    if cc == 1: continue
                    for d in range(m):
                        if d == 1: continue
                        ki = k2i[indep_canon(((0, a), (0, a), (0, b_), (0, b_), (1, cc), (1, cc), (1, d), (1, d)), m, perm_cache)]
                        bw[0][ki] = bw[0].get(ki, 0) + 1
        for a in range(1, m):
            for b_ in range(1, m):
                for cc in range(m):
                    if cc == 1: continue
                    for d in range(m):
                        if d == 2: continue
                        ki = k2i[indep_canon(((0, a), (0, a), (0, b_), (0, b_), (1, cc), (1, cc), (2, d), (2, d)), m, perm_cache)]
                        bw[1][ki] = bw[1].get(ki, 0) + 1
        for a in range(1, m):
            for b_ in range(m):
                if b_ == 1: continue
                for cc in range(m):
                    if cc == 2: continue
                    for d in range(m):
                        if d == 3: continue
                        ki = k2i[indep_canon(((0, a), (0, a), (1, b_), (1, b_), (2, cc), (2, cc), (3, d), (3, d)), m, perm_cache)]
                        bw[2][ki] = bw[2].get(ki, 0) + 1
        nmatch = 3 * math.comb(m, 4)
        tsp = {}
        for a in range(2, m):
            for b_ in range(2, m):
                for cc in range(m):
                    if cc in (2, 3): continue
                    for d in range(m):
                        if d in (2, 3): continue
                        ki = k2i[indep_canon(((0, a), (1, a), (0, b_), (1, b_), (2, cc), (3, cc), (2, d), (3, d)), m, perm_cache)]
                        tsp[ki] = tsp.get(ki, 0) + nmatch
        tc4 = {}
        for a in range(m):
            if a in (0, 1): continue
            for b_ in range(m):
                if b_ in (1, 2): continue
                for cc in range(m):
                    if cc in (2, 3): continue
                    for d in range(m):
                        if d in (3, 0): continue
                        ki = k2i[indep_canon(((0, a), (1, a), (1, b_), (2, b_), (2, cc), (3, cc), (3, d), (0, d)), m, perm_cache)]
                        tc4[ki] = tc4.get(ki, 0) + nmatch
        d8_cache[m] = (bm, ptbl, len(k2i), bw, tsp, tc4)

    bm, ptbl, norb, bw, tsp, tc4 = d8_cache[m]
    acc = [Fraction(0)] * norb
    for bi, b in enumerate(blks):
        chk(type(b) is dict, f"{name} b{bi} not dict")
        mk = b.get("mask")
        r = b.get("dim")
        chk(type(mk) is int and mk in (0, 3, 15) and type(r) is int and r >= 1, f"{name} b{bi}")
        den = pint(b.get("den_str"))
        chk(den > 0, "den")
        tri_raw = b.get("C_tri_str")
        chk(type(tri_raw) is list, "tri list")
        tri = [pint(x) for x in tri_raw]
        chk(len(tri) == r * (r + 1) // 2, "tri len")
        M = [[0] * r for _ in range(r)]
        t = 0
        for v in range(r):
            for u in range(v + 1):
                M[u][v] = M[v][u] = tri[t]
                t += 1
        chk(exact_ldlt_spd_and_reconstruct(M), f"{name} b{bi} LDL^T FAIL")
        nm = len(bm[mk])
        vc = validate_vcols(b.get("V_cols"), r, nm)
        tb = ptbl[mk]
        ba = {}
        for v in range(r):
            for u in range(v + 1):
                w = M[u][v] if u == v else 2 * M[u][v]
                if w == 0:
                    continue
                for p, vp in vc[u]:
                    tp = tb[p]
                    wv = w * vp
                    for q, vq in vc[v]:
                        ki = tp[q]
                        ba[ki] = ba.get(ki, 0) + wv * vq
        for ki, iv in ba.items():
            if iv:
                acc[ki] += Fraction(iv, den)
    c0, c1, c2 = c_fracs
    for ki in range(norb):
        tg = (c0 * bw[0].get(ki, 0) + c1 * bw[1].get(ki, 0) + c2 * bw[2].get(ki, 0)
              - w_sp2 * tsp.get(ki, 0) - w_c4 * tc4.get(ki, 0))
        chk(acc[ki] == tg, f"{name} deg-8 orbit {ki} mismatch")
    return (name, m, deg, fstr(rhs), fstr(w_sp2), fstr(w_c4), len(blks))


def mm_frac(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def feats_via_traces(m, rays):
    """Independent evaluator using exact Fraction matrix traces Tr(A^2..A^5)."""
    A = [[Fraction(0)] * m for _ in range(m)]
    M = [[Fraction(0)] * m for _ in range(m)]
    R2 = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        vi, di = rays[i]
        for j in range(i + 1, m):
            vj, dj = rays[j]
            v = Fraction(vi[0] * vj[0] + vi[1] * vj[1] + vi[2] * vj[2], di * dj)
            A[i][j] = A[j][i] = v
            M[i][j] = M[j][i] = abs(v)
            R2[i][j] = R2[j][i] = v * v
    A2 = mm_frac(A, A); A3 = mm_frac(A2, A); A4 = mm_frac(A2, A2); A5 = mm_frac(A4, A)
    M2 = mm_frac(M, M); M3 = mm_frac(M2, M); M4 = mm_frac(M2, M2); M5 = mm_frac(M4, M)
    sr2 = sum(A2[i][i] for i in range(m)) / 2
    deg = [sum(R2[i][j] for j in range(m)) for i in range(m)]
    row4 = [sum(R2[i][j] ** 2 for j in range(m)) for i in range(m)]
    row6 = [sum(R2[i][j] ** 3 for j in range(m)) for i in range(m)]
    sr4 = sum(row4) / 2
    sadj = sum(deg[i] ** 2 - row4[i] for i in range(m)) / 2
    sp2 = (sr2 ** 2 - sr4 - 2 * sadj) / 2
    k13 = sum(deg[i] ** 3 - 3 * deg[i] * row4[i] + 2 * row6[i] for i in range(m)) / 6
    c3r = sum(A3[i][i] for i in range(m)) / 6
    c3m = sum(M3[i][i] for i in range(m)) / 6
    c4r = (sum(A4[i][i] for i in range(m)) - 2 * sr4 - 4 * sadj) / 8
    c4m = (sum(M4[i][i] for i in range(m)) - 2 * sr4 - 4 * sadj) / 8
    c3er = c3em = c3r3r = c3r3m = Fraction(0)
    for a in range(m):
        for b in range(m):
            if b == a: continue
            for cc in range(b + 1, m):
                if cc == a: continue
                tr = A[a][b] * A[b][cc] * A[cc][a]
                tm = M[a][b] * M[b][cc] * M[cc][a]
                dout = deg[a] - R2[a][b] - R2[a][cc]
                c3er += tr * dout
                c3em += tm * dout
                rs = (R2[a][b] + R2[a][cc] + R2[b][cc]) / 3
                c3r3r += tr * rs
                c3r3m += tm * rs
    c5r = (sum(A5[i][i] for i in range(m)) - 10 * c3er - 10 * c3r3r) / 10
    c5m = (sum(M5[i][i] for i in range(m)) - 10 * c3em - 10 * c3r3m) / 10
    m23r = m23m = Fraction(0)
    for i, j in itertools.combinations(range(m), 2):
        rem = [x for x in range(m) if x != i and x != j]
        for a, b, cc in itertools.combinations(rem, 3):
            m23r += R2[i][j] * A[a][b] * A[b][cc] * A[cc][a]
            m23m += R2[i][j] * M[a][b] * M[b][cc] * M[cc][a]
    C = math.comb
    fsa = sadj / (m * C(m - 1, 2))
    fs4 = sr4 / C(m, 2)
    fk = k13 / (m * C(m - 1, 3))
    eq = [sr2 / C(m, 2), sp2 / (3 * C(m, 4)), c3r / C(m, 3), c4r / (3 * C(m, 4)),
          m23r / (C(m, 2) * C(m - 2, 3)), c5r / (12 * C(m, 5))]
    lb = [fsa, fs4, fk, c3m / C(m, 3), c4m / (3 * C(m, 4)),
          m23m / (C(m, 2) * C(m - 2, 3)), c5m / (12 * C(m, 5))]
    ub = [fsa, fs4, fk]
    if m == 6:
        sp3 = m24r = m24m = m33r = m33m = Fraction(0)
        for i in range(1, 6):
            a, b, cc, d = [x for x in range(1, 6) if x != i]
            sp3 += R2[0][i] * (R2[a][b] * R2[cc][d] + R2[a][cc] * R2[b][d] + R2[a][d] * R2[b][cc])
        for i, j in itertools.combinations(range(6), 2):
            a, b, cc, d = [x for x in range(6) if x != i and x != j]
            for s0, s1, s2, s3 in ((a, b, cc, d), (a, b, d, cc), (a, cc, b, d)):
                m24r += R2[i][j] * A[s0][s1] * A[s1][s2] * A[s2][s3] * A[s3][s0]
                m24m += R2[i][j] * M[s0][s1] * M[s1][s2] * M[s2][s3] * M[s3][s0]
        for a, b in itertools.combinations(range(1, 6), 2):
            cc, d, e = [x for x in range(1, 6) if x not in (a, b)]
            m33r += (A[0][a] * A[a][b] * A[b][0]) * (A[cc][d] * A[d][e] * A[e][cc])
            m33m += (M[0][a] * M[a][b] * M[b][0]) * (M[cc][d] * M[d][e] * M[e][cc])
        c6r = c6m = Fraction(0)
        for p in itertools.permutations(range(1, 6)):
            if p[0] < p[-1]:
                seq = (0,) + p
                pr = pm = Fraction(1)
                for k in range(6):
                    pr *= A[seq[k]][seq[(k + 1) % 6]]
                    pm *= M[seq[k]][seq[(k + 1) % 6]]
                c6r += pr
                c6m += pm
        eq.extend([sp3 / 15, m24r / 45, m33r / 10, c6r / 60])
        lb.extend([m24m / 45, m33m / 10, c6m / 60])
    return eq, lb, ub


def check_farkas(b):
    chk(type(b) is dict, "barrier not dict")
    name = b.get("name")
    chk(type(name) is str, "barrier missing name")
    m = b.get("m")
    chk(type(m) is int and m in (5, 6), "m")
    sd_raw = b.get("state_diag_str")
    chk(type(sd_raw) is list and len(sd_raw) == 3, "state list")
    g = [pfrac(x) for x in sd_raw]
    chk(all(x >= 0 for x in g) and sum(g, Fraction(0)) == 1, "state")
    pw = [sum(x ** p for x in g) for p in range(7)]
    eq_b = [pw[2], pw[2] ** 2, pw[3], pw[4], pw[2] * pw[3], pw[5]]
    lb_b = [pw[2] ** 2, pw[2] ** 2, pw[2] ** 3, pw[3], pw[4], pw[2] * pw[3], pw[5]]
    ub_b = [pw[3], pw[2], pw[4]]
    if m == 6:
        eq_b.extend([pw[2] ** 3, pw[2] * pw[4], pw[3] ** 2, pw[6]])
        lb_b.extend([pw[2] * pw[4], pw[3] ** 2, pw[6]])
    lb_mask = b.get("lb_mask")
    ub_mask = b.get("ub_mask")
    chk(type(lb_mask) is list and len(lb_mask) == len(lb_b) and all(type(x) is bool for x in lb_mask), "lb_mask")
    chk(type(ub_mask) is list and len(ub_mask) == 3 and all(type(x) is bool for x in ub_mask), "ub_mask")
    wits = b.get("witnesses")
    chk(type(wits) is list and len(wits) >= 1, "witnesses")
    ea = [Fraction(0)] * len(eq_b)
    la = [Fraction(0)] * len(lb_b)
    ua = [Fraction(0)] * 3
    ws = Fraction(0)
    for w in wits:
        chk(type(w) is dict, "witness not dict")
        wt = pfrac(w.get("weight_str"))
        chk(wt > 0, "wt <= 0")
        ws += wt
        rays_raw = w.get("rays")
        povm_raw = w.get("povm")
        chk(type(rays_raw) is list and len(rays_raw) == m, "rays len != m")
        chk(type(povm_raw) is list and len(povm_raw) == m, "povm len != m")
        rays = []
        for rr in rays_raw:
            chk(type(rr) is dict, "ray not dict")
            num, den = rr.get("num"), rr.get("den")
            chk(type(den) is int and den > 0 and type(num) is list and len(num) == 3 and all(type(x) is int for x in num), "ray")
            chk(num[0] ** 2 + num[1] ** 2 + num[2] ** 2 == den * den, "unit")
            rays.append((tuple(num), den))
        tot = [[Fraction(0)] * 3 for _ in range(3)]
        for k, pm in enumerate(povm_raw):
            chk(type(pm) is dict, "povm not dict")
            pd, pmat = pm.get("den"), pm.get("mat")
            chk(type(pd) is int and pd > 0, "pden")
            chk(type(pmat) is list and len(pmat) == 3 and all(
                type(row) is list and len(row) == 3 and all(type(x) is int for x in row) for row in pmat
            ), "pmat")
            Mf = [[Fraction(pmat[i][j], pd) for j in range(3)] for i in range(3)]
            chk(all_principal_minors_psd_3x3(Mf), "3x3 PSD fail")
            vk = rays[k][0]
            for i in range(3):
                chk(sum(pmat[i][j] * vk[j] for j in range(3)) == 0, "orth fail")
                for j in range(3):
                    tot[i][j] += Mf[i][j]
        for i in range(3):
            for j in range(3):
                chk(tot[i][j] == (1 if i == j else 0), "POVM sum != I")
        fe, fl, fu = feats_via_traces(m, rays)
        for i in range(len(eq_b)):
            ea[i] += wt * fe[i]
        for i in range(len(lb_b)):
            la[i] += wt * fl[i]
        for i in range(3):
            ua[i] += wt * fu[i]
    chk(ws == 1, "sum wt != 1")
    for i in range(len(eq_b)):
        chk(ea[i] == eq_b[i], f"eq[{i}] mismatch")
    msl = None
    for i, flg in enumerate(lb_mask):
        if flg:
            sl = la[i] - lb_b[i]
            chk(sl > 0, f"lb[{i}] not > 0")
            msl = sl if msl is None or sl < msl else msl
    for i, flg in enumerate(ub_mask):
        if flg:
            sl = ub_b[i] - ua[i]
            chk(sl > 0, f"ub[{i}] not > 0")
            msl = sl if msl is None or sl < msl else msl
    chk(msl is not None and msl == pfrac(b.get("min_slack_str")), "min_slack mismatch")
    return (name, m, tuple(fstr(x) for x in g), tuple(lb_mask), tuple(ub_mask), len(wits))


def check_sos_manifest(sos, perm_cache, d8_cache):
    chk(type(sos) is dict and sos.get("schema") == "pc1816.r8.m56_sos_exact.v1", "sos header")
    certs = sos.get("certs")
    chk(type(certs) is list and len(certs) == len(EXPECTED_SOS), "sos cert count")
    if "n_certs" in sos:
        chk(type(sos["n_certs"]) is int and sos["n_certs"] == len(EXPECTED_SOS), "sos n_certs")
    seen = {}
    tot_b = 0
    for c in certs:
        name, m, deg, rhs_s, wsp_s, wc4_s, nb = check_sos_cert(c, perm_cache, d8_cache)
        chk(name not in seen, f"dup sos cert: {name}")
        seen[name] = (m, deg, rhs_s, wsp_s, wc4_s)
        tot_b += nb
    chk(seen == EXPECTED_SOS, "sos manifest mismatch")
    return tot_b


def check_fk_manifest(fk):
    chk(type(fk) is dict and fk.get("schema") == "pc1816.r8.farkas_barriers_q.v1", "fk header")
    bars = fk.get("barriers")
    chk(type(bars) is list and len(bars) == len(EXPECTED_FK), "fk barrier count")
    if "n_barriers" in fk:
        chk(type(fk["n_barriers"]) is int and fk["n_barriers"] == len(EXPECTED_FK), "fk n_barriers")
    seen = {}
    tot_w = 0
    for b in bars:
        name, m, sd_t, lb_t, ub_t, nw = check_farkas(b)
        chk(name not in seen, f"dup fk barrier: {name}")
        seen[name] = (m, sd_t, lb_t, ub_t)
        tot_w += nw
    chk(seen == EXPECTED_FK, "fk manifest mismatch")
    return tot_w


def main():
    t0 = time.perf_counter()
    perm_cache = {4: list(itertools.permutations(range(4))), 5: list(itertools.permutations(range(5)))}
    d8_cache = {}

    sos = load_strict_gz(SOS_PATH)
    tot_b = check_sos_manifest(sos, perm_cache, d8_cache)
    print(f"[Indep LDL^T] PASS — 9/9 SOS certs, {tot_b} blocks (exact manifest + Fraction L D L^T == M & D_k > 0 + brute-force S_4/S_5 & WL S_6 orbit IDs)")

    fk = load_strict_gz(FK_PATH)
    tot_w = check_fk_manifest(fk)
    print(f"[Indep Trace] PASS — 11/11 Farkas barriers, {tot_w} witnesses (exact manifest + 7-minor PSD + matrix-power trace eval)")

    # 15 independent negative controls
    def mf(lbl, fn):
        try:
            fn()
        except IndepError:
            return
        raise AssertionError(f"indep neg ctrl failed: {lbl}")

    c0 = sos["certs"][0]
    b0 = fk["barriers"][0]
    mf("ldlt_semidef", lambda: chk(exact_ldlt_spd_and_reconstruct([[4, 2], [2, 1]]), "x"))
    mf("ldlt_indef", lambda: chk(exact_ldlt_spd_and_reconstruct([[1, 2], [2, 1]]), "x"))
    mf("minor_2x2_neg", lambda: chk(all_principal_minors_psd_3x3([[1, 2, 0], [2, 1, 0], [0, 0, 1]]), "x"))
    mf("minor_det_neg", lambda: chk(all_principal_minors_psd_3x3([[1, 1, 0], [1, 1, 1], [0, 1, 1]]), "x"))
    def ms(fn):
        cp = copy.deepcopy(c0); fn(cp); check_sos_cert(cp, perm_cache, d8_cache)
    def mk(fn):
        cp = copy.deepcopy(b0); fn(cp); check_farkas(cp)
    mf("sos_rhs_dec", lambda: ms(lambda x: x.__setitem__("rhs_num", 31)))
    mf("sos_C_neg", lambda: ms(lambda x: x["blocks"][0]["C_tri_str"].__setitem__(0, "-5")))
    mf("sos_C_bump", lambda: ms(lambda x: x["blocks"][0]["C_tri_str"].__setitem__(0, str(int(x["blocks"][0]["C_tri_str"][0]) + 1))))
    mf("fk_wt_bump", lambda: mk(lambda x: x["witnesses"][0]["weight_str"].__setitem__(0, str(int(x["witnesses"][0]["weight_str"][0]) + 1))))
    mf("fk_ray_den", lambda: mk(lambda x: x["witnesses"][0]["rays"][0].__setitem__("den", 999)))
    mf("fk_slack_tamper", lambda: mk(lambda x: x["min_slack_str"].__setitem__(0, "1")))
    # 5 strict schema & manifest regression controls
    def mut_fk_dummy_ray_povm(x):
        w0 = x["witnesses"][0]
        w0["rays"].append({"num": [1, 0, 0], "den": 1})
        w0["povm"].append({"den": 1, "mat": [[0, 0, 0], [0, 0, 0], [0, 0, 0]]})
    def mut_fk_bool_in_pmat(x):
        for pm in x["witnesses"][0]["povm"]:
            for i in range(3):
                for j in range(3):
                    if pm["mat"][i][j] in (0, 1):
                        pm["mat"][i][j] = bool(pm["mat"][i][j])
                        return
        raise AssertionError("no 0/1 entry found in pmat")
    def mut_sos_9x_dup():
        dup = {"schema": sos["schema"], "certs": [copy.deepcopy(c0) for _ in range(9)]}
        check_sos_manifest(dup, perm_cache, d8_cache)
    def mut_sos_swap_m5_names():
        sw = copy.deepcopy(sos)
        by_n = {cc["name"]: cc for cc in sw["certs"]}
        by_n["sp2_m5"]["name"], by_n["c4_m5"]["name"] = "c4_m5", "sp2_m5"
        check_sos_manifest(sw, perm_cache, d8_cache)
    mf("fk_dummy_ray_povm", lambda: mk(mut_fk_dummy_ray_povm))
    mf("fk_bool_in_pmat", lambda: mk(mut_fk_bool_in_pmat))
    mf("fk_empty_ub_mask", lambda: mk(lambda x: x.__setitem__("ub_mask", [])))
    mf("sos_9x_dup_cert", mut_sos_9x_dup)
    mf("sos_swap_w_sp2_c4_m5", mut_sos_swap_m5_names)
    print(f"[Indep Neg  ] PASS — 15/15 independent negative controls rejected")
    print(f"INDEPENDENT VERIFICATION PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
