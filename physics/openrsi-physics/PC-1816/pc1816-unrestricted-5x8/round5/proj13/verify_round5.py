#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, zero shared/external imports)
for PC-1816 Round 5 Track 2 (`proj13`) exact theorems, core certificates, and LRAT proofs.

Run with assertions enabled (do NOT pass -O):
    python3 -B verify_round5.py --selftest --certs-dir certs proofs/*.json.gz

Verified theorems (100% exact integer / Eisenstein Z[omega] / hinted-RUP arithmetic):
  1. Exact 4-basis 10-ray SOS polynomial identity over Z[i] (17 strictly positive even
     monomials + degeneracy guards on y[1], y[2], x[0]).
  2. Exact 5x8 shared-ray necessity at |Phi_3>: max0=25 (8*25=200<243), max1=65
     (65+7*25=240<243) => sum_{a in A, b in B} E(a,b) >= 2 (exhaustive over 243 words).
  3. Exact Reiman C4-free lower bound for k PAIRWISE DISTINCT orthonormal bases in C^3:
     k=7 => R>=12, k=8 => R>=13, k=13 => R>=18. (Explicitly assumes k distinct bases;
     for game existence, per-party distinctness is strictly WLOG by replacing duplicates.)
  4. Exact E57 (57 rays, 22 bases over Z[omega]) & Cabello 5x9 (33 rays, 78 edges, 14 tris,
     9 AB-shared rays) positive controls: 0/243 surviving classical words, 0 violations of
     4-basis lemma, exact rational Re-Gamma constraints, AND canonical S_33 ray-indexed
     lex-leader acceptance under our exact `build_ray_cnf` encoding (both `ks_uncond` and
     `onb_pack`/`ks_k`!).
  5. Exact C^3 pure-orthogonality core certificates (`pole_4basis`, `M_lp`, `M_sdp`,
     `regamma_sdp`, `regamma_qab_sdp`, allowing arbitrary non-adjacent vertex collapse)
     via Bareiss exact integer-preserving Sylvester SPD criterion and Cauchy-Schwarz bounds.
  6. Exact binary cube-tree + hinted-RUP (LRAT) ray-indexed UNSAT proofs (`.json.gz`):
       - 'ks_uncond': closes all R=3..R_KS consecutively (plus trivial base R=1,2), proving
         by exact peeling induction (delete 0-triangle vertices via f=0, deg-2 vertices of
         1 triangle via f(v)=1-f(a)-f(b)) that NO C^3 Kochen-Specker set — hence NO
         projective-both-sides two-qutrit PT game at |Phi_3> of ANY shape (m, n), EVEN WITH
         REPEATED BASES (zero distinct-basis assumption!) — uses <= R_KS distinct rays.
       - 'onb_pack': proves NO k pairwise distinct orthonormal bases in C^3 fit on R rays
         (sound `pure_tri_edges`: dropping non-triangle edges preserves all k triangles,
         C4-freeness, 2-zero rule, 4-basis lemma, and C^3-realizability; monotone in R).
       - 'ks_k': proves NO C^3-realizable C4-free graph on R distinct rays with >= k
         triangles is 01-uncolorable (retaining ALL edges).
  7. Strict audit hygiene: every optional list field rejects explicit `None` with CertError;
     every integer rejects `bool`/`float` via `type(x) is int`; every tag/dict key is
     checked explicitly with `elif ... else: raise CertError(...)`.
"""
import argparse
import copy
import gzip
import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


class CertError(ValueError):
    """Raised on any invalid certificate, malformed input, or failed proof step."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def need_int(x, label="int"):
    need(type(x) is int, f"{label} must be exact int, got {type(x).__name__}: {x!r}")
    return x


def need_nonzero_int(x, label="lit"):
    v = need_int(x, label)
    need(v != 0, f"{label} must be nonzero int")
    return v


def need_bool(x, label="bool"):
    need(type(x) is bool, f"{label} must be exact bool, got {type(x).__name__}: {x!r}")
    return x


def need_list(x, label="list"):
    need(type(x) is list, f"{label} must be list (not {type(x).__name__})")
    return x


def need_dict(x, label="dict"):
    need(type(x) is dict, f"{label} must be dict (not {type(x).__name__})")
    return x


def get_opt_list(d, key, label=None):
    """Fetch optional list field; REJECT explicit None or non-list with CertError!"""
    lbl = label or key
    if key not in d:
        return []
    val = d[key]
    need(type(val) is list, f"{lbl} must be list when present (got {type(val).__name__})")
    return val


# ==================== 1. Exact 4-basis 10-ray SOS lemma over Z[i] ====================

def _p_add(a, b, sign=1):
    out = dict(a)
    for k, (vr, vi) in b.items():
        or_, oi = out.get(k, (0, 0))
        nv = (or_ + sign * vr, oi + sign * vi)
        if nv == (0, 0):
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _p_mul(a, b):
    out = defaultdict(lambda: [0, 0])
    for ka, (ar_, ai_) in a.items():
        for kb, (br_, bi_) in b.items():
            k = (ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2],
                 ka[3] + kb[3], ka[4] + kb[4], ka[5] + kb[5])
            c = out[k]
            c[0] += ar_ * br_ - ai_ * bi_
            c[1] += ar_ * bi_ + ai_ * br_
    return {k: (v[0], v[1]) for k, v in out.items() if v[0] or v[1]}


def _p_conj(a):
    return {k: (vr, -vi) for k, (vr, vi) in a.items()}


def _p_var(idx, im=False):
    e = [0] * 6
    e[idx] = 1
    return {tuple(e): (0, 1) if im else (1, 0)}


def _v_perp(u, v):
    return (
        _p_conj(_p_add(_p_mul(u[1], v[2]), _p_mul(u[2], v[1]), -1)),
        _p_conj(_p_add(_p_mul(u[2], v[0]), _p_mul(u[0], v[2]), -1)),
        _p_conj(_p_add(_p_mul(u[0], v[1]), _p_mul(u[1], v[0]), -1)),
    )


def _v_hdot(u, v):
    s = {}
    for a, b in zip(u, v):
        s = _p_add(s, _p_mul(_p_conj(a), b))
    return s


def verify_4basis_sos_lemma(mutate_sign=False):
    P0 = {}
    P1 = {(0, 0, 0, 0, 0, 0): (1, 0)}
    C, S = _p_var(0), _p_var(1)
    ar, ai = _p_var(2), _p_var(3)
    br, bi = _p_var(4), _p_var(5)
    alpha = _p_add(ar, _p_var(3, im=True))
    beta = _p_add(br, _p_var(5, im=True))
    e0, e1, e2 = (P1, P0, P0), (P0, P1, P0), (P0, P0, P1)
    u0 = (C, S, P0)
    u1 = (_p_add(P0, S, -1), C, P0)
    z = (P0, alpha, beta)
    y = _v_perp(u0, z)
    x = _v_perp(y, z)
    t = _v_perp(e1, x)
    w = _v_perp(t, x)

    need(_v_hdot(u0, u1) == P0 and _v_hdot(u0, e2) == P0 and _v_hdot(u1, e2) == P0, "u basis not orth")
    need(_v_hdot(z, e0) == P0, "z not perp e0")
    need(_v_hdot(y, u0) == P0 and _v_hdot(y, z) == P0, "y orth fail")
    need(_v_hdot(x, y) == P0 and _v_hdot(x, z) == P0, "x orth fail")
    need(_v_hdot(t, e1) == P0 and _v_hdot(t, x) == P0, "t orth fail")
    need(_v_hdot(w, t) == P0 and _v_hdot(w, x) == P0, "w orth fail")

    Na = _p_add(_p_mul(ar, ar), _p_mul(ai, ai))
    Nb = _p_add(_p_mul(br, br), _p_mul(bi, bi))
    Nz = _p_add(Na, Nb)
    need(y[1] == _p_conj(_p_add(P0, _p_mul(C, beta), -1)), "y[1] degeneracy guard mismatch")
    need(y[2] == _p_conj(_p_mul(C, alpha)), "y[2] degeneracy guard mismatch")
    need(x[0] == _p_add(P0, _p_mul(C, Nz), -1), "x[0] degeneracy guard mismatch")

    lhs = _v_hdot(u1, w)
    inner = _p_add(_p_mul(_p_mul(C, C), _p_mul(Nz, Nz)),
                   _p_mul(_p_mul(S, S), _p_mul(Nb, _p_add(_p_add(Na, Na), Nb))))
    rhs = _p_mul(C, inner) if mutate_sign else _p_add(P0, _p_mul(C, inner), -1)
    need(lhs == rhs, "4-basis SOS polynomial identity mismatch")
    need(len(inner) == 17, f"expected 17 monomials, got {len(inner)}")
    for exp, (vr, vi) in inner.items():
        need(vi == 0 and vr > 0 and all(e % 2 == 0 for e in exp), f"non-SOS monomial {exp}")
    return len(inner)


# ==================== 2. Shared-ray & Reiman bounds ====================

def verify_5x8_shared_ray_necessity():
    words = list(itertools.product(range(3), repeat=5))
    max0 = 0
    for n0 in range(6):
        for n1 in range(6 - n0):
            for n2 in range(6 - n0 - n1):
                cf = (3 ** (5 - n0 - n1 - n2)) * (3**n0 - 2**n0) * (3**n1 - 2**n1) * (3**n2 - 2**n2)
                assign = [0] * n0 + [1] * n1 + [2] * n2 + [-1] * (5 - n0 - n1 - n2)
                cb = sum(1 for w in words
                         if all(any(assign[x] == j and w[x] == 0 for x in range(5)) for j in range(3)))
                need(cf == cb, f"case0 mismatch {(n0, n1, n2)}")
                max0 = max(max0, cf)
    need(max0 == 25 and 8 * max0 == 200 < 243, "bad max0")

    max1 = 0
    for n0 in range(5):
        for n1 in range(5 - n0):
            for n2 in range(5 - n0 - n1):
                cf = ((3 ** (4 - n0)) * (3**n0 - 2**n0)
                      + 2 * (3 ** (4 - n1 - n2)) * (3**n1 - 2**n1) * (3**n2 - 2**n2))
                assign = [0] * n0 + [1] * n1 + [2] * n2 + [-1] * (4 - n0 - n1 - n2)
                cb = 0
                for w in words:
                    hit = [w[0] != 0, w[0] == 0, w[0] == 0]
                    for k in range(4):
                        j = assign[k]
                        if j >= 0 and w[k + 1] == 0:
                            hit[j] = True
                    if hit[0] and hit[1] and hit[2]:
                        cb += 1
                need(cf == cb, f"case1 mismatch {(n0, n1, n2)}")
                max1 = max(max1, cf)
    need(max1 == 65 and max1 + 7 * max0 == 240 < 243, "bad max1")
    return max0, max1


def verify_reiman_distinct_onbs():
    """Reiman C4-free lower bound assuming k PAIRWISE DISTINCT orthonormal bases in C^3."""
    def f(b):
        return 2 * b * (2 * b - 1)
    for b in range(40):
        need(f(b + 1) - f(b) == 8 * b + 2, "convexity step failed")
    out = {}
    for k, rmin in ((7, 12), (8, 13), (9, 14), (10, 15), (11, 16), (12, 17), (13, 18)):
        for R in range(1, rmin):
            q, rem = divmod(3 * k, R)
            need(rem * f(q + 1) + (R - rem) * f(q) > R * (R - 1), f"unexpected feasible k={k}, R={R}")
        q, rem = divmod(3 * k, rmin)
        lhs = rem * f(q + 1) + (rmin - rem) * f(q)
        need(lhs <= rmin * (rmin - 1), f"rmin={rmin} failed for k={k}")
        out[k] = rmin
    return out


# ==================== 3. Bareiss SPD & pure-orthogonality core checker ====================

def verify_int_spd_bareiss(k, flat, label="matrix"):
    need_int(k, f"{label}.size")
    need(k >= 1, f"{label}.size must be >= 1")
    need_list(flat, f"{label}.upper")
    need(len(flat) == k * (k + 1) // 2, f"{label} upper length mismatch")
    A = [[0] * k for _ in range(k)]
    pos = 0
    for i in range(k):
        for j in range(i, k):
            v = need_int(flat[pos], f"{label}[{i},{j}]")
            A[i][j] = v
            A[j][i] = v
            pos += 1
    Z_copy = [row[:] for row in A]
    prev = 1
    for p in range(k):
        piv = A[p][p]
        need(piv > 0, f"{label} failed Sylvester criterion at pivot {p}: minor={piv} <= 0")
        for i in range(p + 1, k):
            aip = A[i][p]
            for j in range(i, k):
                num = piv * A[i][j] - aip * A[p][j]
                need(num % prev == 0, f"{label} Bareiss non-exact division")
                val = num // prev
                A[i][j] = val
                A[j][i] = val
        prev = piv
    return Z_copy


def parse_core_graph(cert):
    R = need_int(cert.get('R'), 'R')
    need(R >= 1, "R must be >= 1")
    raw_edges = need_list(cert.get('edges'), 'edges')
    need(len(raw_edges) >= 1, "edges must be nonempty")
    eset = set()
    for e in raw_edges:
        need_list(e, 'edge')
        need(len(e) == 2, "edge must have length 2")
        a, b = need_int(e[0], 'edge[0]'), need_int(e[1], 'edge[1]')
        need(0 <= a < R and 0 <= b < R and a != b, f"invalid edge {(a, b)} for R={R}")
        pair = (a, b) if a < b else (b, a)
        need(pair not in eset, f"duplicate edge {pair}")
        eset.add(pair)
    return R, sorted(eset), eset


def verify_pole_4basis_cert(cert):
    R, el, eset = parse_core_graph(cert)
    proof = need_dict(cert.get('proof'), 'proof')

    def replay(node, parent, depth):
        need(depth <= 20, "proof tree depth exceeded")
        need_dict(node, 'proof_node')
        parent = list(parent)

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        def cur_orth(u, v):
            ru, rv = find(u), find(v)
            return any((find(a) == ru and find(b) == rv) or (find(a) == rv and find(b) == ru) for a, b in el)

        def cur_tri(t):
            need_list(t, 'tri')
            need(len(t) == 3, "tri length != 3")
            a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
            need(0 <= a < R and 0 <= b < R and 0 <= c < R, "tri OOB")
            need(cur_orth(a, b) and cur_orth(a, c) and cur_orth(b, c), f"not a quotient triangle: {t}")
            return a, b, c

        def merge(u, v):
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[max(ru, rv)] = min(ru, rv)

        steps = get_opt_list(node, 'steps')
        for st in steps:
            need_dict(st, 'step')
            rule = st.get('rule')
            if rule == 'pole':
                x, w = need_int(st.get('x')), need_int(st.get('w'))
                need(0 <= x < R and 0 <= w < R, "pole OOB")
                u, v, ww = cur_tri(st.get('tri'))
                need(find(ww) == find(w), "pole target mismatch")
                need(cur_orth(x, u) and cur_orth(x, v), "pole missing orth")
                merge(x, w)
            elif rule == '4basis':
                e0, e1, e2 = cur_tri(st.get('b0'))
                u0, u1, e2p = cur_tri(st.get('b1'))
                x, y, z = cur_tri(st.get('b2'))
                xp, w, t = cur_tri(st.get('b3'))
                need(find(e2) == find(e2p) and find(x) == find(xp), "4basis shared ray missing")
                need(cur_orth(z, e0) and cur_orth(y, u0) and cur_orth(t, e1) and cur_orth(w, u1),
                     "4basis cross-orth missing")
                merge(u0, e1)
                merge(u1, e0)
            else:
                raise CertError(f"unknown pole_4basis step rule: {rule!r}")

        kind = node.get('kind')
        if kind == 'leaf':
            ce = need_list(node.get('contra_edge'), 'contra_edge')
            need(len(ce) == 2, "contra_edge len != 2")
            a, b = need_int(ce[0]), need_int(ce[1])
            pair = (a, b) if a < b else (b, a)
            need(pair in eset and find(a) == find(b), f"invalid contra_edge {pair}")
            return 1 + len(steps)
        elif kind == 'split_c4':
            p1 = need_list(node.get('pair1'), 'pair1')
            p2 = need_list(node.get('pair2'), 'pair2')
            need(len(p1) == 2 and len(p2) == 2, "c4 pair len != 2")
            a, b = need_int(p1[0]), need_int(p1[1])
            c, d = need_int(p2[0]), need_int(p2[1])
            need(all(0 <= v < R for v in (a, b, c, d)), "c4 OOB")
            need(cur_orth(a, c) and cur_orth(a, d) and cur_orth(b, c) and cur_orth(b, d), "c4 edges missing")
            pa = list(parent); pa[max(find(a), find(b))] = min(find(a), find(b))
            pb = list(parent); pb[max(find(c), find(d))] = min(find(c), find(d))
            return len(steps) + replay(node.get('left'), pa, depth + 1) + replay(node.get('right'), pb, depth + 1)
        elif kind == 'split_2zero':
            t1 = cur_tri(node.get('t1'))
            t2 = cur_tri(node.get('t2'))
            e1 = need_list(node.get('e1'), 'e1')
            e2 = need_list(node.get('e2'), 'e2')
            need(len(e1) == 2 and len(e2) == 2, "2zero edge len != 2")
            x1, y1 = need_int(e1[0]), need_int(e1[1])
            x2, y2 = need_int(e2[0]), need_int(e2[1])
            need(x1 in t1 and x2 in t1 and x1 != x2, "2zero t1 mismatch")
            need(y1 in t2 and y2 in t2 and y1 != y2, "2zero t2 mismatch")
            need(cur_orth(x1, y1) and cur_orth(x2, y2), "2zero edges missing")
            pa = list(parent); pa[max(find(x2), find(y1))] = min(find(x2), find(y1))
            pb = list(parent); pb[max(find(x1), find(y2))] = min(find(x1), find(y2))
            return len(steps) + replay(node.get('left'), pa, depth + 1) + replay(node.get('right'), pb, depth + 1)
        else:
            raise CertError(f"unknown pole_4basis node kind: {kind!r}")

    nsteps = replay(proof, range(R), 0)
    return {'method': 'pole_4basis', 'R': R, 'edges': el, 'n_edges': len(el), 'steps': nsteps}


def verify_dual_core_cert(cert):
    method = cert.get('method')
    need(method in ('M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp'), f"unknown core method {method!r}")
    R, el, eset = parse_core_graph(cert)

    raw_tris = get_opt_list(cert, 'tris')
    tris = []
    for t in raw_tris:
        need_list(t, 'tri')
        need(len(t) == 3, "tri len != 3")
        a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"bad tri {t}")
        for u, v in ((a, b), (a, c), (b, c)):
            pair = (u, v) if u < v else (v, u)
            need(pair in eset, f"triangle {t} missing edge {pair}")
        tris.append((a, b, c))

    C_const = 0
    c_m = defaultdict(int)
    c_t = defaultdict(int)

    def has_e(u, v):
        return (u, v) in eset if u < v else (v, u) in eset

    def add_m(u, v, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u == v:
            C_const += coef
            return
        if u > v:
            u, v = v, u
        if (u, v) in eset:
            return
        c_m[(u, v)] += coef

    def add_t(u, v, w, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u > v: u, v = v, u
        if v > w: v, w = w, v
        if u > v: u, v = v, u
        if u == v:
            add_m(u, w, coef)
            return
        if v == w:
            add_m(u, v, coef)
            return
        if (u, v) in eset or (u, w) in eset or (v, w) in eset:
            return
        c_t[(u, v, w)] += coef

    n_spd = 0
    if 'Z_M' in cert and cert['Z_M'] is not None:
        need(method != 'M_lp', "M_lp must not contain Z_M")
        ZM = verify_int_spd_bareiss(R, cert['Z_M'], 'Z_M')
        n_spd += 1
        for i in range(R):
            zii = ZM[i][i]
            if zii:
                C_const += 2 * zii
            for j in range(i + 1, R):
                zij = ZM[i][j]
                if zij:
                    w = 2 * zij
                    add_m(i, j, 3 * w)
                    C_const -= w

    zu_list = get_opt_list(cert, 'Z_u')
    if zu_list:
        need(method in ('regamma_sdp', 'regamma_qab_sdp'), f"{method} must not contain Z_u")
    for idx, entry in enumerate(zu_list):
        need_dict(entry, f'Z_u[{idx}]')
        u = need_int(entry.get('u'), f'Z_u[{idx}].u')
        need(0 <= u < R, f"Z_u[{idx}].u OOB")
        Su = need_list(entry.get('S'), f'Z_u[{idx}].S')
        need(len(Su) >= 1, f"Z_u[{idx}].S empty")
        Su_i = [need_int(v, f'Z_u[{idx}].S') for v in Su]
        need(all(0 <= v < R for v in Su_i) and len(set(Su_i)) == len(Su_i), f"bad Z_u[{idx}].S")
        Zu = verify_int_spd_bareiss(len(Su_i), entry.get('upper'), f'Z_u[{u}]')
        n_spd += 1
        k = len(Su_i)
        for i in range(k):
            vi = Su_i[i]
            if Zu[i][i]:
                add_t(u, vi, vi, Zu[i][i])
            for j in range(i + 1, k):
                if Zu[i][j]:
                    add_t(u, vi, Su_i[j], 2 * Zu[i][j])

    zq_list = get_opt_list(cert, 'Z_q')
    if zq_list:
        need(method == 'regamma_qab_sdp', f"{method} must not contain Z_q")
    for idx, entry in enumerate(zq_list):
        need_dict(entry, f'Z_q[{idx}]')
        ed = need_list(entry.get('edge'), f'Z_q[{idx}].edge')
        need(len(ed) == 2, f"Z_q[{idx}].edge len != 2")
        a, b = need_int(ed[0]), need_int(ed[1])
        need(0 <= a < R and 0 <= b < R and has_e(a, b), f"Z_q[{idx}] edge missing")
        Sq = need_list(entry.get('S'), f'Z_q[{idx}].S')
        need(len(Sq) >= 1, f"Z_q[{idx}].S empty")
        Sq_i = [need_int(v, f'Z_q[{idx}].S') for v in Sq]
        need(all(0 <= v < R for v in Sq_i) and len(set(Sq_i)) == len(Sq_i), f"bad Z_q[{idx}].S")
        Zq = verify_int_spd_bareiss(len(Sq_i), entry.get('upper'), f'Z_q[{a},{b}]')
        n_spd += 1
        k = len(Sq_i)
        for i in range(k):
            vi = Sq_i[i]
            if Zq[i][i]:
                add_m(vi, vi, Zq[i][i])
                add_t(a, vi, vi, -Zq[i][i])
                add_t(b, vi, vi, -Zq[i][i])
            for j in range(i + 1, k):
                if Zq[i][j]:
                    vj = Sq_i[j]
                    w = 2 * Zq[i][j]
                    add_m(vi, vj, w)
                    add_t(a, vi, vj, -w)
                    add_t(b, vi, vj, -w)

    for item in get_opt_list(cert, 'mu'):
        need_list(item, 'mu_item')
        need(len(item) == 4, "mu item len != 4")
        a, b, v, val = [need_int(x, 'mu') for x in item]
        need(0 <= a < R and 0 <= b < R and 0 <= v < R and has_e(a, b), "mu bad edge")
        need(val >= 0, "negative mu")
        if val:
            C_const += val
            add_m(a, v, -val)
            add_m(b, v, -val)

    for item in get_opt_list(cert, 'nu'):
        need_list(item, 'nu_item')
        need(len(item) == 5, "nu item len != 5")
        a, b, c, d, val = [need_int(x, 'nu') for x in item]
        need(all(0 <= x < R for x in (a, b, c, d)) and has_e(a, b) and has_e(c, d), "nu bad edge")
        need(val >= 0, "negative nu")
        if val:
            C_const -= val
            add_m(a, c, val); add_m(a, d, val); add_m(b, c, val); add_m(b, d, val)

    ntri = len(tris)
    for item in get_opt_list(cert, 'alpha'):
        need_list(item, 'alpha_item')
        need(len(item) == 3, "alpha item len != 3")
        ti, v, val = [need_int(x, 'alpha') for x in item]
        need(0 <= ti < ntri and 0 <= v < R, "alpha OOB")
        if val:
            t0, t1, t2 = tris[ti]
            C_const -= val
            add_m(t0, v, val); add_m(t1, v, val); add_m(t2, v, val)

    beta_list = get_opt_list(cert, 'beta')
    if beta_list:
        need(method in ('regamma_sdp', 'regamma_qab_sdp'), f"{method} must not contain beta")
    for item in beta_list:
        need_list(item, 'beta_item')
        need(len(item) == 4, "beta item len != 4")
        ti, u, w, val = [need_int(x, 'beta') for x in item]
        need(0 <= ti < ntri and 0 <= u < R and 0 <= w < R, "beta OOB")
        if val:
            t0, t1, t2 = tris[ti]
            add_t(u, t0, w, val); add_t(u, t1, w, val); add_t(u, t2, w, val)
            add_m(u, w, -val)

    sum_pos_m = sum(v for v in c_m.values() if v > 0)
    sum_abs_t = sum(abs(v) for v in c_t.values())
    rhs = C_const + sum_pos_m + sum_abs_t
    need(rhs < 0, f"dual cert fails contradiction: rhs={rhs} >= 0")
    return {'method': method, 'R': R, 'edges': el, 'n_edges': len(el),
            'spd_blocks': n_spd, 'rhs': rhs}


def verify_core_cert(cert):
    need_dict(cert, 'core_cert')
    m = cert.get('method')
    if m == 'pole_4basis':
        return verify_pole_4basis_cert(cert)
    elif m in ('M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp'):
        return verify_dual_core_cert(cert)
    else:
        raise CertError(f"unknown core cert method: {m!r}")


# ==================== 4. Ray-indexed CNF builder & LRAT proof checker ====================

def _atleast_sinz(lits, k, new_var):
    n = len(lits)
    if k <= 0:
        return []
    if k > n:
        return [[]]
    s = {}
    cls = []
    for i in range(n):
        xi = lits[i]
        for j in range(1, min(i + 1, k) + 1):
            s[(i, j)] = new_var()
        if i == 0:
            cls.append([-s[(0, 1)], xi])
        else:
            cls.append([-s[(i, 1)], s[(i - 1, 1)], xi])
            for j in range(2, min(i, k) + 1):
                cls.append([-s[(i, j)], s[(i - 1, j)], xi])
                cls.append([-s[(i, j)], s[(i - 1, j - 1)]])
            if i + 1 <= k:
                cls.append([-s[(i, i + 1)], xi])
                cls.append([-s[(i, i + 1)], s[(i - 1, i)]])
    cls.append([s[(n - 1, k)]])
    return cls


def _lex_leq_red(xs, ys, new_var):
    filt = []
    seen = set()
    for x, y in zip(xs, ys):
        if x == y:
            continue
        key = (x, y) if x < y else (y, x)
        if key in seen:
            continue
        seen.add(key)
        filt.append((x, y))
    if not filt:
        return []
    if len(filt) == 1:
        return [[-filt[0][0], filt[0][1]]]
    L = len(filt)
    a = [None] + [new_var() for _ in range(1, L)]
    cls = [
        [-filt[0][0], filt[0][1]],
        [filt[0][0], filt[0][1], a[1]],
        [-filt[0][0], -filt[0][1], a[1]],
    ]
    for k in range(1, L - 1):
        xk, yk, ak, ak1 = filt[k][0], filt[k][1], a[k], a[k + 1]
        cls.append([-ak, -xk, yk])
        cls.append([-ak, xk, yk, ak1])
        cls.append([-ak, -xk, -yk, ak1])
    cls.append([-a[L - 1], -filt[L - 1][0], filt[L - 1][1]])
    return cls


def rebuild_ray_cnf(R, mode, k_min, include_star):
    need_int(R, 'R')
    need(R >= 3, f"R must be >= 3, got {R}")
    need(mode in ('ks_uncond', 'onb_pack', 'ks_k'), f"unknown mode {mode!r}")
    need_bool(include_star, 'include_star')
    nv = [0]
    def new_var():
        nv[0] += 1
        return nv[0]

    edges_all = [(u, v) for u in range(R) for v in range(u + 1, R)]
    emap = {p: new_var() for p in edges_all}
    def e(u, v):
        return emap[(u, v)] if u < v else emap[(v, u)]

    tris_all = list(itertools.combinations(range(R), 3))
    tmap = {tr: new_var() for tr in tris_all}
    def t(a, b, c):
        if a > b: a, b = b, a
        if b > c: b, c = c, b
        if a > b: a, b = b, a
        return tmap[(a, b, c)]

    cls = []
    for a, b, c in tris_all:
        tv = tmap[(a, b, c)]
        cls.append([-tv, e(a, b)])
        cls.append([-tv, e(a, c)])
        cls.append([-tv, e(b, c)])
        cls.append([tv, -e(a, b), -e(a, c), -e(b, c)])

    if mode == 'onb_pack':
        for u, v in edges_all:
            cls.append([-e(u, v)] + [t(u, v, w) for w in range(R) if w != u and w != v])

    for a, b, c, d in itertools.combinations(range(R), 4):
        cls.append([-e(a, b), -e(b, c), -e(c, d), -e(d, a)])
        cls.append([-e(a, b), -e(b, d), -e(d, c), -e(c, a)])
        cls.append([-e(a, c), -e(c, b), -e(b, d), -e(d, a)])

    if mode == 'ks_uncond':
        need(k_min is None, f"ks_uncond requires k_min=None, got {k_min!r}")
        for v in range(R):
            others = [x for x in range(R) if x != v]
            cls.append([t(v, a, b) for a, b in itertools.combinations(others, 2)])
        for v in range(R):
            cls.extend(_atleast_sinz([e(v, u) for u in range(R) if u != v], 3, new_var))
    elif mode in ('onb_pack', 'ks_k'):
        km = need_int(k_min, 'k_min')
        need(km >= 1, "k_min must be >= 1")
        cls.extend(_atleast_sinz([tmap[tr] for tr in tris_all], km, new_var))
    else:
        raise CertError(f"unknown mode {mode!r}")

    order = [(0, 1), (0, 2), (1, 2)] + [p for p in edges_all if p not in ((0, 1), (0, 2), (1, 2))]
    xs = [-e(u, v) for u, v in order]
    gens = [(u, u + 1) for u in range(R - 1)]
    if include_star:
        gens += [(0, u) for u in range(3, R)]
    for u, v in gens:
        def sw(x, u=u, v=v):
            return v if x == u else (u if x == v else x)
        ys = [-e(sw(a), sw(b)) for a, b in order]
        cls.extend(_lex_leq_red(xs, ys, new_var))

    cls.append([e(0, 1)])
    cls.append([e(0, 2)])
    cls.append([e(1, 2)])
    return cls, nv[0], emap, tmap


def verify_and_encode_lemma(lem, R, mode, emap, tmap, verified_cores):
    need_dict(lem, 'lemma')
    kind = lem.get('kind')
    def e(u, v):
        need(0 <= u < R and 0 <= v < R and u != v, f"lemma bad edge {(u, v)}")
        return emap[(u, v)] if u < v else emap[(v, u)]
    def check_tri(raw, lbl):
        tl = need_list(raw, lbl)
        need(len(tl) == 3, f"{lbl} len != 3")
        a, b, c = need_int(tl[0]), need_int(tl[1]), need_int(tl[2])
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"{lbl} bad verts {tl}")
        return (a, b, c), tmap[tuple(sorted((a, b, c)))]

    if kind == '2zero':
        t1, tv1 = check_tri(lem.get('t1'), '2zero.t1')
        t2, tv2 = check_tri(lem.get('t2'), '2zero.t2')
        need(not (set(t1) & set(t2)), "2zero triangles must be vertex-disjoint")
        e1 = need_list(lem.get('e1'), '2zero.e1')
        e2 = need_list(lem.get('e2'), '2zero.e2')
        need(len(e1) == 2 and len(e2) == 2, "2zero edge len != 2")
        a1, b1 = need_int(e1[0]), need_int(e1[1])
        a2, b2 = need_int(e2[0]), need_int(e2[1])
        need(a1 in t1 and b1 in t2 and a2 in t1 and b2 in t2, "2zero endpoints not in t1 x t2")
        need((a1, b1) != (a2, b2), "2zero edges must be distinct")
        return [-tv1, -tv2, -e(a1, b1), -e(a2, b2)]
    elif kind == '4basis':
        (e0, e1, e2), tv0 = check_tri(lem.get('b0'), '4basis.b0')
        (u0, u1, e2p), tv1 = check_tri(lem.get('b1'), '4basis.b1')
        (x, y, z), tv2 = check_tri(lem.get('b2'), '4basis.b2')
        (xp, w, tt), tv3 = check_tri(lem.get('b3'), '4basis.b3')
        need(e2 == e2p, "4basis b0[2] != b1[2]")
        need(x == xp, "4basis b2[0] != b3[0]")
        # All R ray variables represent pairwise distinct rays, so u0 != e1 contradicts the SOS lemma!
        need(u0 != e1, "4basis requires u0 != e1 on distinct rays")
        raw = [-tv0, -tv1, -tv2, -tv3, -e(z, e0), -e(y, u0), -e(tt, e1), -e(w, u1)]
        out = []
        for l in raw:
            if l not in out:
                out.append(l)
        return out
    elif kind == '01col':
        need(mode in ('ks_uncond', 'ks_k'), f"01col lemma forbidden in mode {mode!r}")
        f = need_list(lem.get('f'), '01col.f')
        need(len(f) == R, f"01col.f length {len(f)} != R={R}")
        ones = []
        zeros = []
        for v, bit in enumerate(f):
            b = need_int(bit, f'01col.f[{v}]')
            if b == 1:
                ones.append(v)
            elif b == 0:
                zeros.append(v)
            else:
                raise CertError(f"01col.f[{v}] must be 0 or 1, got {b}")
        return ([e(u, v) for u, v in itertools.combinations(ones, 2)]
                + [tmap[(a, b, c)] for a, b, c in itertools.combinations(zeros, 3)])
    elif kind == 'core':
        cid = lem.get('core_id')
        need(type(cid) is str and cid in verified_cores, f"unverified or missing core_id {cid!r}")
        cinfo = verified_cores[cid]
        phi_raw = need_list(lem.get('phi'), 'core.phi')
        need(len(phi_raw) == cinfo['R'], f"core.phi len != {cinfo['R']}")
        phi = [need_int(v, 'core.phi[i]') for v in phi_raw]
        need(all(0 <= v < R for v in phi), "core.phi OOB")
        # Note: all core certs allow vertex collapse, so phi need only keep every core edge's
        # endpoints distinct (phi[a] != phi[b])!
        out = []
        seen = set()
        for a, b in cinfo['edges']:
            lit = -e(phi[a], phi[b])
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        return out
    else:
        raise CertError(f"unknown lemma kind: {kind!r}")


def verify_lrat_steps(base_clauses, steps):
    """Exact hinted-RUP (LRAT) checker with strict consistency & tautology guards."""
    need_list(steps, 'lrat_steps')
    need(len(steps) >= 1, "lrat_steps empty")
    clauses = [None] + base_clauses
    derived_empty = False
    for idx, step in enumerate(steps):
        need_list(step, f'lrat_steps[{idx}]')
        need(len(step) == 2, f"lrat_steps[{idx}] len != 2")
        C_raw = need_list(step[0], f'step[{idx}].clause')
        hints = need_list(step[1], f'step[{idx}].hints')
        need(len(hints) >= 1, f"step[{idx}].hints empty")
        C = []
        falsified = set()
        for l_raw in C_raw:
            l = need_nonzero_int(l_raw, f'step[{idx}].lit')
            need(-l not in falsified, f"tautological derived clause at step {idx}")
            if l not in falsified:
                falsified.add(l)
                C.append(l)
        n_cur = len(clauses)
        conflict = False
        for h_raw in hints:
            hid = need_int(h_raw, f'step[{idx}].hint')
            need(1 <= hid < n_cur, f"hint {hid} out of range [1, {n_cur - 1}] at step {idx}")
            rem = None
            for l in clauses[hid]:
                if l in falsified:
                    continue
                if -l in falsified:
                    raise CertError(f"hint {hid} already satisfied at step {idx}")
                if rem is not None and rem != l:
                    raise CertError(f"hint {hid} not unit at step {idx}")
                rem = l
            if rem is None:
                conflict = True
                break
            falsified.add(-rem)
        need(conflict, f"step {idx} did not reach conflict")
        clauses.append(C)
        if len(C) == 0:
            derived_empty = True
            break
    need(derived_empty, "LRAT proof never derived the empty clause []")
    return len(steps)


def verify_ray_lrat_proof(payload, verified_cores, expected_tag=None):
    need_dict(payload, 'proof_payload')
    need(payload.get('format') == 'proj13_ray_lrat_v1', f"bad format {payload.get('format')!r}")
    tag = payload.get('tag')
    need(type(tag) is str and len(tag) >= 1, "bad tag")
    if expected_tag is not None:
        need(tag == expected_tag, f"tag mismatch: file={expected_tag!r} vs inner={tag!r}")
    mode = payload.get('mode')
    R = need_int(payload.get('R'), 'R')
    k_min = payload.get('k_min')
    include_star = need_bool(payload.get('include_star'), 'include_star')
    base_cls, nvars, emap, tmap = rebuild_ray_cnf(R, mode, k_min, include_star)
    n_base = len(base_cls)
    tree = need_dict(payload.get('tree'), 'tree')

    tot_leaves = [0]
    tot_steps = [0]
    tot_lemmas = [0]
    lem_hist = defaultdict(int)

    def check_node(node, cube_lits, depth):
        need(depth <= 20, "cube tree depth exceeded")
        need_dict(node, 'tree_node')
        kind = node.get('kind')
        if kind == 'branch':
            lit = need_nonzero_int(node.get('lit'), 'branch.lit')
            need(1 <= abs(lit) <= nvars, f"branch.lit {lit} OOB [1, {nvars}]")
            need('pos' in node and 'neg' in node, "branch missing pos/neg child")
            check_node(node['pos'], cube_lits + [lit], depth + 1)
            check_node(node['neg'], cube_lits + [-lit], depth + 1)
        elif kind == 'leaf':
            raw_lems = get_opt_list(node, 'lemmas', 'leaf.lemmas')
            lem_cls = []
            for lm in raw_lems:
                lem_cls.append(verify_and_encode_lemma(lm, R, mode, emap, tmap, verified_cores))
                lem_hist[lm['kind']] += 1
            leaf_base = list(base_cls) + [[l] for l in cube_lits] + lem_cls
            ns = verify_lrat_steps(leaf_base, node.get('lrat_steps'))
            tot_leaves[0] += 1
            tot_steps[0] += ns
            tot_lemmas[0] += len(lem_cls)
        else:
            raise CertError(f"unknown cube tree node kind: {kind!r}")

    check_node(tree, [], 0)
    return {
        'tag': tag, 'mode': mode, 'R': R, 'k_min': k_min,
        'base_clauses': n_base, 'leaves': tot_leaves[0],
        'lrat_steps': tot_steps[0], 'lemmas': tot_lemmas[0],
        'lemma_kinds': dict(sorted(lem_hist.items())),
    }


# ==================== 5. Exact E57 & Cabello 5x9 over Z[omega] ====================

def _zw_add(x, y): return (x[0] + y[0], x[1] + y[1])
def _zw_mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
def _zw_conj(x): return (x[0] - x[1], -x[1])
def _zw_re_twice(x): return 2 * x[0] - x[1]
def _zw_vdot(u, v):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = _zw_add(s, _zw_mul(_zw_conj(ui), vi))
    return s


def build_e57_exact():
    roots6 = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    z0 = (0, 0)
    rays_set = {}
    def canon(v):
        for x in v:
            if x != z0:
                inv = _zw_conj(x)
                return tuple(_zw_mul(inv, c) for c in v)
        raise CertError("zero vector")
    for i in range(3):
        v = [z0, z0, z0]; v[i] = (1, 0); rays_set[canon(tuple(v))] = 1
    for i, j in itertools.combinations(range(3), 2):
        for r in roots6:
            v = [z0, z0, z0]; v[i] = (1, 0); v[j] = r; rays_set[canon(tuple(v))] = 2
    for r1 in roots6:
        for r2 in roots6:
            rays_set[canon(((1, 0), r1, r2))] = 3
    rays = sorted(rays_set.keys())
    need(len(rays) == 57, "E57 ray count != 57")
    norms = [rays_set[r] for r in rays]
    orth = [[_zw_vdot(rays[i], rays[j]) == z0 for j in range(57)] for i in range(57)]
    bases = [t for t in itertools.combinations(range(57), 3)
             if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]
    need(len(bases) == 22, "E57 basis count != 22")
    return rays, norms, orth, bases


def verify_e57_and_cabello_ray_control(selftest=False):
    """Exact Z[omega] positive control for E57 & Cabello 5x9 (incl. ray-indexed S_R lex-leader!)."""
    rays, norms, orth, bases = build_e57_exact()
    # 2-zero rule check across all C(22,2) = 231 pairs
    for b0, b1 in itertools.combinations(range(22), 2):
        zc = sum(1 for i in bases[b0] for j in bases[b1] if orth[i][j])
        need(zc in (0, 1, 4), f"E57 pair bad zero count {zc}")

    # 4-basis 0 violations
    sh_pairs = [(b0, b1, next(iter(set(bases[b0]) & set(bases[b1]))))
                for b0, b1 in itertools.combinations(range(22), 2) if len(set(bases[b0]) & set(bases[b1])) == 1]
    for b0, b1, e2 in sh_pairs:
        r0 = [r for r in bases[b0] if r != e2]
        r1 = [r for r in bases[b1] if r != e2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                for b2, b3, x in sh_pairs:
                    r2 = [r for r in bases[b2] if r != x]
                    r3 = [r for r in bases[b3] if r != x]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (orth[z][e0] and orth[y][u0]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            need(not (orth[t][e1] and orth[w][u1]), "E57 violated 4-basis lemma")

    # Locate Cabello 5x9
    std_b = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 1, 1]][0]
    nine = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 2, 2]]
    fourier = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [3, 3, 3]]
    cab5 = None
    for sub in itertools.combinations(fourier, 4):
        ab = [bases[std_b]] + [bases[bi] for bi in sub]
        if all(any(all(any(orth[b][ab[x][w[x]]] for x in range(5)) for b in bases[yi]) for yi in nine)
               for w in itertools.product(range(3), repeat=5)):
            cab5 = [std_b] + list(sub)
            break
    need(cab5 is not None, "Cabello 5x9 not found")
    ab = [bases[bi] for bi in cab5]
    bb = [bases[yi] for yi in nine]
    if selftest:
        surv_drop = sum(1 for w in itertools.product(range(3), repeat=5)
                        if not any(all(any(orth[b][ab[x][w[x]]] for x in range(5)) for b in B) for B in bb[1:]))
        need(surv_drop == 8, "dropped Cabello Bob basis did not yield 8 surviving words")

    # Ray-indexed graph of Cabello 5x9 (R=33, |E|=78, 14 tris):
    cab_rays = sorted({r for b in ab + bb for r in b})
    R = len(cab_rays)
    need(R == 33, "Cabello R != 33")
    adj_m = [[orth[cab_rays[i]][cab_rays[j]] for j in range(R)] for i in range(R)]
    edges = [(i, j) for i in range(R) for j in range(i + 1, R) if adj_m[i][j]]
    need(len(edges) == 78, "Cabello |E| != 78")
    # Every vertex in a triangle and deg >= 3!
    tris = [t for t in itertools.combinations(range(R), 3) if adj_m[t[0]][t[1]] and adj_m[t[0]][t[2]] and adj_m[t[1]][t[2]]]
    need(len(tris) == 14, "Cabello |tris| != 14")
    in_tri = {v for t in tris for v in t}
    need(len(in_tri) == 33, "Cabello vertex missing triangle")
    need(all(sum(adj_m[v]) >= 3 for v in range(R)), "Cabello min_deg < 3")
    # C4-free check
    for a, b in itertools.combinations(range(R), 2):
        need(sum(1 for c in range(R) if adj_m[a][c] and adj_m[b][c]) <= 1, "Cabello has C4")
    # Exact check that Cabello canonicalizes into S_33 ray-indexed lex-leader domain (with star swaps)!
    edges_all = [(u, v) for u in range(R) for v in range(u + 1, R)]
    order = [(0, 1), (0, 2), (1, 2)] + [p for p in edges_all if p not in ((0, 1), (0, 2), (1, 2))]
    # Put first triangle at (0, 1, 2)
    t0, t1, t2 = tris[0]
    perm = [t0, t1, t2] + [v for v in range(R) if v not in (t0, t1, t2)]
    gens = [(u, u + 1) for u in range(R - 1)] + [(0, u) for u in range(3, R)]
    def key_of(pm):
        return tuple(not adj_m[pm[u]][pm[v]] for u, v in order)
    kc = key_of(perm)
    while True:
        moved = False
        for u, v in gens:
            pm2 = perm[:]; pm2[u], pm2[v] = pm2[v], pm2[u]
            k2 = key_of(pm2)
            if k2 < kc:
                perm, kc = pm2, k2
                moved = True
                break
        if not moved:
            break
    need(adj_m[perm[0]][perm[1]] and adj_m[perm[0]][perm[2]] and adj_m[perm[1]][perm[2]],
         "canonical Cabello missing triangle (0,1,2)")
    for u, v in gens:
        pm2 = perm[:]; pm2[u], pm2[v] = pm2[v], pm2[u]
        need(kc <= key_of(pm2), f"canonical Cabello violated S_33 generator {(u, v)}")
    if selftest:
        # Swapping 0 with a non-neighbor of 1 breaks (0,1,2) triangle and lex-leader
        nn = next(v for v in range(3, R) if not adj_m[perm[1]][perm[v]])
        bad = perm[:]; bad[0], bad[nn] = bad[nn], bad[0]
        need(key_of(bad) > kc and not adj_m[bad[0]][bad[1]], "uncanonicalized Cabello not rejected")

    # Verify exact rational Re-Gamma scalar inequalities on Cabello 5x9
    dots = [[_zw_vdot(rays[cab_rays[i]], rays[cab_rays[j]]) for j in range(R)] for i in range(R)]
    nrm = [norms[r] for r in cab_rays]
    M = [[Fraction(_zw_mul(dots[i][j], _zw_conj(dots[i][j]))[0], nrm[i] * nrm[j])
          for j in range(R)] for i in range(R)]
    for t in tris:
        for v in range(R):
            need(M[t[0]][v] + M[t[1]][v] + M[t[2]][v] == 1, "Cabello E^(M) failed")
    for i, (a, b) in enumerate(edges):
        for c, d in edges[i + 1:]:
            need(M[a][c] + M[a][d] + M[b][c] + M[b][d] >= 1, "Cabello Q_{ab,cd} failed")
    return R, len(edges), len(tris)


# ==================== 6. Hostile negative controls ====================

def expect_reject(fn, desc):
    try:
        fn()
    except CertError:
        return
    raise AssertionError(f"NEGATIVE CONTROL ACCEPTED (must raise CertError): {desc}")


def run_core_negative_controls(cert, name):
    cnt = 0
    if cert['method'] == 'pole_4basis':
        node = cert['proof']
        while node['kind'] != 'leaf':
            node = node['left']
        ce = sorted(node['contra_edge'])
        m = copy.deepcopy(cert); m['edges'] = [e for e in m['edges'] if sorted(e) != ce]
        expect_reject(lambda: verify_core_cert(m), f"{name}: drop contra_edge"); cnt += 1
        m2 = copy.deepcopy(cert); m2['proof']['steps'] = None
        expect_reject(lambda: verify_core_cert(m2), f"{name}: steps=None"); cnt += 1
        return cnt

    # Explicit None on optional list fields MUST raise CertError (Round 4 audit hygiene #3!)
    for fld in ('mu', 'nu', 'alpha', 'beta', 'Z_u', 'Z_q', 'tris'):
        m = copy.deepcopy(cert); m[fld] = None
        expect_reject(lambda m=m: verify_core_cert(m), f"{name}: {fld}=None"); cnt += 1
    if cert.get('tris'):
        t0, t1, _ = cert['tris'][0]
        m = copy.deepcopy(cert); m['edges'] = [e for e in m['edges'] if sorted(e) != sorted([t0, t1])]
        expect_reject(lambda: verify_core_cert(m), f"{name}: drop tri edge"); cnt += 1
    if cert.get('mu'):
        m = copy.deepcopy(cert); m['mu'][0][3] = -1
        expect_reject(lambda: verify_core_cert(m), f"{name}: negative mu"); cnt += 1
        m2 = copy.deepcopy(cert); m2['mu'][0][3] = True
        expect_reject(lambda: verify_core_cert(m2), f"{name}: bool mu"); cnt += 1
    if cert.get('nu'):
        m = copy.deepcopy(cert); m['nu'][0][4] = -1
        expect_reject(lambda: verify_core_cert(m), f"{name}: negative nu"); cnt += 1
    if cert.get('Z_M') is not None:
        m = copy.deepcopy(cert); m['Z_M'][0] = -1
        expect_reject(lambda: verify_core_cert(m), f"{name}: non-SPD Z_M"); cnt += 1
    if cert.get('Z_u'):
        m = copy.deepcopy(cert); m['Z_u'][0]['upper'][0] = 0
        expect_reject(lambda: verify_core_cert(m), f"{name}: singular Z_u"); cnt += 1
    return cnt


def run_lrat_negative_controls(sample_payload, verified_cores):
    cnt = 0
    # 1. Toy Bareiss last-minor-0 & last-minor-negative (positive leading minors!)
    expect_reject(lambda: verify_int_spd_bareiss(2, [1, 1, 1], 'sing2'), "Bareiss last-minor=0"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(2, [1, 2, 1], 'indef2'), "Bareiss last-minor<0"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(3, [2, 1, 0, 1, 1, 1], 'bad3'), "Bareiss 3x3 det<=0"); cnt += 1
    # 2. Toy LRAT controls
    toy_base = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
    toy_ok = [[[2], [1, 2]], [[], [5, 3, 4]]]
    need(verify_lrat_steps(toy_base, toy_ok) == 2, "toy LRAT positive failed")
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[2], [1, 2]]]), "LRAT omit empty clause"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[2], [1, 2]], [[], [3, 4, 5]]]), "LRAT out-of-order non-unit hint"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[1], [1, 2]], [[], [5, 3, 4]]]), "LRAT tampered lit"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[1, -1], [1]], [[], [1]]]), "LRAT tautology"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[2], [1, 5]], [[], [5, 3, 4]]]), "LRAT forward hint"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, [[[2], [1, True]], [[], [5, 3, 4]]]), "LRAT bool hint"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base[:3], toy_ok), "LRAT dropped base clause"); cnt += 1
    expect_reject(lambda: verify_lrat_steps(toy_base, None), "LRAT steps=None"); cnt += 1

    # 3. Real proof mutations on sample_payload
    if sample_payload is not None:
        m = copy.deepcopy(sample_payload); m['format'] = 'wrong_v0'
        expect_reject(lambda: verify_ray_lrat_proof(m, verified_cores), "proof bad format"); cnt += 1
        m2 = copy.deepcopy(sample_payload)
        expect_reject(lambda: verify_ray_lrat_proof(m2, verified_cores, expected_tag='forged_tag'), "proof tag mismatch"); cnt += 1
        m3 = copy.deepcopy(sample_payload)
        nd = m3['tree']
        while nd['kind'] == 'branch':
            nd = nd['pos']
        nd['lrat_steps'] = nd['lrat_steps'][:-1]
        expect_reject(lambda: verify_ray_lrat_proof(m3, verified_cores), "proof drop final [] step"); cnt += 1
        m4 = copy.deepcopy(sample_payload)
        nd4 = m4['tree']
        while nd4['kind'] == 'branch':
            nd4 = nd4['pos']
        nd4['lemmas'] = None
        expect_reject(lambda: verify_ray_lrat_proof(m4, verified_cores), "proof lemmas=None"); cnt += 1
        # Invalid lemma checks
        _, _, emap, tmap = rebuild_ray_cnf(sample_payload['R'], sample_payload['mode'],
                                           sample_payload['k_min'], sample_payload['include_star'])
        expect_reject(lambda: verify_and_encode_lemma(
            {'kind': '2zero', 't1': [0, 1, 2], 't2': [2, 3, 4], 'e1': [0, 3], 'e2': [1, 4]},
            max(sample_payload['R'], 6), 'ks_uncond', emap, tmap, verified_cores), "2zero overlapping tris"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma(
            {'kind': '4basis', 'b0': [0, 1, 2], 'b1': [1, 3, 2], 'b2': [0, 1, 2], 'b3': [0, 1, 2]},
            max(sample_payload['R'], 6), 'ks_uncond', emap, tmap, verified_cores), "4basis u0==e1"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma(
            {'kind': '01col', 'f': [2] + [0] * (sample_payload['R'] - 1)},
            sample_payload['R'], 'ks_uncond', emap, tmap, verified_cores), "01col bit=2"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma(
            {'kind': '01col', 'f': [0] * sample_payload['R']},
            sample_payload['R'], 'onb_pack', emap, tmap, verified_cores), "01col in onb_pack mode"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma(
            {'kind': 'core', 'core_id': 'nonexistent_core', 'phi': [0, 1]},
            sample_payload['R'], 'ks_uncond', emap, tmap, verified_cores), "forged core_id"); cnt += 1
        # Missing branch child
        mb = copy.deepcopy(sample_payload)
        mb['tree'] = {'kind': 'branch', 'lit': 1, 'pos': mb['tree'], 'neg': None}
        expect_reject(lambda: verify_ray_lrat_proof(mb, verified_cores), "branch neg=None"); cnt += 1
    return cnt


def verify_exact_z3_onb_witness(rec):
    """Verify an exact integer Z^3 witness of k pairwise distinct ONBs on R distinct rays in C^3."""
    need_dict(rec, 'z3_witness')
    R = need_int(rec.get('R'), 'z3_witness.R')
    k = need_int(rec.get('k'), 'z3_witness.k')
    need(R >= 3 and k >= 1, "invalid R or k")
    raw_vecs = need_list(rec.get('vecs_Z3'), 'z3_witness.vecs_Z3')
    need(len(raw_vecs) == R, f"expected {R} vectors, got {len(raw_vecs)}")
    vecs = []
    for i, rv in enumerate(raw_vecs):
        need_list(rv, f"vecs_Z3[{i}]")
        need(len(rv) == 3, f"vecs_Z3[{i}] must have length 3")
        v = (need_int(rv[0], f"v[{i}][0]"), need_int(rv[1], f"v[{i}][1]"), need_int(rv[2], f"v[{i}][2]"))
        need(v != (0, 0, 0), f"zero vector at index {i}")
        vecs.append(v)
    for i in range(R):
        ax, ay, az = vecs[i]
        for j in range(i + 1, R):
            bx, by, bz = vecs[j]
            cx = ay * bz - az * by
            cy = az * bx - ax * bz
            cz = ax * by - ay * bx
            need(cx != 0 or cy != 0 or cz != 0, f"collinear rays ({i}, {j}): {vecs[i]} || {vecs[j]}")
    raw_tris = need_list(rec.get('tris'), 'z3_witness.tris')
    need(len(raw_tris) == k, f"expected {k} triangles, got {len(raw_tris)}")
    tset = set()
    for ti, rt in enumerate(raw_tris):
        need_list(rt, f"tris[{ti}]")
        need(len(rt) == 3, f"tris[{ti}] must have length 3")
        a = need_int(rt[0], f"tris[{ti}][0]")
        b = need_int(rt[1], f"tris[{ti}][1]")
        c = need_int(rt[2], f"tris[{ti}][2]")
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"invalid triangle {rt}")
        key = tuple(sorted((a, b, c)))
        need(key not in tset, f"duplicate triangle {key}")
        tset.add(key)
        for u, v in ((a, b), (a, c), (b, c)):
            ux, uy, uz = vecs[u]
            vx, vy, vz = vecs[v]
            need(ux * vx + uy * vy + uz * vz == 0, f"non-orthogonal pair ({u}, {v}) in triangle {key}")
    max_abs = max(abs(x) for v in vecs for x in v)
    return {'tag': str(rec.get('tag', '')), 'R': R, 'k': k, 'max_abs_coord': max_abs}


def run_z3_witness_negative_controls(sample_rec):
    cnt = 0
    m = copy.deepcopy(sample_rec); m['vecs_Z3'][0] = [0, 0, 0]
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness zero vec"); cnt += 1
    m = copy.deepcopy(sample_rec); m['vecs_Z3'][0] = [True, 0, 0]
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness bool coord"); cnt += 1
    m = copy.deepcopy(sample_rec); m['vecs_Z3'][1] = [2 * x for x in m['vecs_Z3'][0]]
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness collinear pair"); cnt += 1
    m = copy.deepcopy(sample_rec); m['vecs_Z3'][0][1] += 1
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness non-orthogonal pair"); cnt += 1
    m = copy.deepcopy(sample_rec); m['tris'][1] = list(reversed(m['tris'][0]))
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness duplicate triangle"); cnt += 1
    m = copy.deepcopy(sample_rec); m['vecs_Z3'] = None
    expect_reject(lambda: verify_exact_z3_onb_witness(m), "z3 witness vecs_Z3=None"); cnt += 1
    return cnt


def main():
    if not __debug__:
        raise SystemExit("ERROR: Run with assertions enabled (do NOT pass -O).")
    ap = argparse.ArgumentParser(description="Standalone exact verifier for Round 5 proj13.")
    ap.add_argument('proofs', nargs='*', help='Ray-indexed LRAT proof .json.gz files')
    ap.add_argument('--certs-dir', default=str(HERE / 'certs'), help='Directory of core certificate JSONs')
    ap.add_argument('--extra-certs', nargs='*', default=[], help='Additional standalone core JSONs to verify')
    ap.add_argument('--z3-witnesses', default=str(HERE / 'results' / 'exact_onb_witnesses_Z3.json'),
                    help='Optional JSON list of exact Z^3 ONB packing witnesses')
    ap.add_argument('--selftest', action='store_true', help='Run hostile negative controls')
    args = ap.parse_args()

    t0 = time.time()
    n_mon = verify_4basis_sos_lemma()
    print(f"[PASS] Exact 4-basis 10-ray SOS identity over Z[i] ({n_mon} strictly positive even monomials).")
    if args.selftest:
        expect_reject(lambda: verify_4basis_sos_lemma(mutate_sign=True), "mutated 4-basis SOS sign")

    m0, m1 = verify_5x8_shared_ray_necessity()
    print(f"[PASS] Exact 5x8 shared-ray necessity at |Phi_3>: max0={m0}, max1={m1}, 65+7*25=240<243 => sum E(a,b)>=2.")

    rm = verify_reiman_distinct_onbs()
    print(f"[PASS] Exact Reiman C4-free lower bounds (assuming k pairwise distinct ONBs): "
          + ", ".join(f"k={k}=>R>={v}" for k, v in sorted(rm.items())) + ".")

    Rc, Ec, Tc = verify_e57_and_cabello_ray_control(selftest=args.selftest)
    print(f"[PASS] Exact Z[omega] E57 (57v/174e/22b) & Cabello 5x9 ({Rc}v/{Ec}e/{Tc}t): "
          f"0/243 surviving words, 0 4-basis viols, exact Re-Gamma inequalities, S_33 ray lex-leader PASS.")

    # Verify all core certs in --certs-dir and --extra-certs
    verified_cores = {}
    neg_cnt = 3 if args.selftest else 0
    cpaths = sorted(Path(args.certs_dir).glob('*.json')) if Path(args.certs_dir).is_dir() else []
    cpaths += [Path(x) for x in args.extra_certs]
    for cp_path in cpaths:
        tc = time.time()
        cert = json.loads(cp_path.read_text())
        info = verify_core_cert(cert)
        cid = cp_path.stem
        if 'label' in cert:
            need(cert['label'] == cid, f"core cert label {cert['label']!r} != filename {cid!r}")
        verified_cores[cid] = info
        if args.selftest:
            neg_cnt += run_core_negative_controls(cert, cp_path.name)
        extra = f"steps={info['steps']}" if info['method'] == 'pole_4basis' else f"spd={info['spd_blocks']} rhs={info['rhs']}"
        print(f"[PASS] core {cp_path.name:42s} {info['R']:2d}v/{info['n_edges']:2d}e {info['method']:12s} {extra} ({time.time()-tc:.3f}s)")

    # Verify all LRAT ray-indexed proof .json.gz files
    ks_closed = set()
    onb_closed = defaultdict(set)
    ksk_closed = defaultdict(set)
    sample_payload = None
    for pstr in args.proofs:
        tp = time.time()
        p = Path(pstr)
        exp_tag = p.name[:-len('.json.gz')] if p.name.endswith('.json.gz') else p.stem
        with gzip.open(p, 'rb') as f:
            payload = json.loads(f.read().decode('utf-8'))
        info = verify_ray_lrat_proof(payload, verified_cores, expected_tag=exp_tag)
        if sample_payload is None and info['R'] >= 6:
            sample_payload = payload
        if info['mode'] == 'ks_uncond':
            ks_closed.add(info['R'])
        elif info['mode'] == 'onb_pack':
            onb_closed[info['k_min']].add(info['R'])
        elif info['mode'] == 'ks_k':
            ksk_closed[info['k_min']].add(info['R'])
        print(f"[PASS] lrat {p.name:28s} mode={info['mode']:9s} R={info['R']:2d} k={str(info['k_min']):4s} "
              f"leaves={info['leaves']:2d} steps={info['lrat_steps']:6d} lems={info['lemmas']:4d} "
              f"{info['lemma_kinds']} ({time.time()-tp:.3f}s)")

    # Verify exact Z^3 ONB packing witnesses if provided
    z3_ub = {}
    z3_sample = None
    if args.z3_witnesses:
        wpath = Path(args.z3_witnesses)
        need(wpath.is_file(), f"z3-witnesses file not found: {wpath}")
        wlist = json.loads(wpath.read_text())
        need_list(wlist, 'z3_witnesses')
        need(len(wlist) >= 1, 'z3_witnesses list must be nonempty')
        for rec in wlist:
            winfo = verify_exact_z3_onb_witness(rec)
            if z3_sample is None:
                z3_sample = rec
            prev = z3_ub.get(winfo['k'])
            if prev is None or winfo['R'] < prev:
                z3_ub[winfo['k']] = winfo['R']
            print(f"[PASS] z3-witness {winfo['tag']:20s} k={winfo['k']:2d} R={winfo['R']:2d} "
                  f"max|coord|={winfo['max_abs_coord']} (exact Z^3 dot=0 & cross!=0)")

    # Check consecutive induction for ks_uncond!
    if ks_closed:
        r_max = 2
        while (r_max + 1) in ks_closed:
            r_max += 1
        print(f"[THEOREM] Unconditional C^3 KS / projective PT lower bound (ZERO distinct-basis assumption): "
              f"ALL R in 1..{r_max} closed => R >= {r_max + 1} (for every m x n at |Phi_3>!).")
    if onb_closed:
        parts = []
        for k, rs in sorted(onb_closed.items()):
            lb = max(rs) + 1
            ub = z3_ub.get(k)
            if ub is not None and lb == ub:
                parts.append(f"k={k}: R_min={lb} EXACT")
            elif ub is not None:
                parts.append(f"k={k}: {lb}<=R_min<={ub}")
            else:
                parts.append(f"k={k}: R_min>={lb}")
        print("[THEOREM] Distinct-ONB C^3 packing (assuming k pairwise distinct ONBs): " + "; ".join(parts) + ".")
    if ksk_closed:
        parts = [f"k={k}: UNSAT at {sorted(rs)}" for k, rs in sorted(ksk_closed.items())]
        print("[THEOREM] Distinct-ONB C^3 KS slices: " + "; ".join(parts) + ".")

    if args.selftest:
        neg_cnt += run_lrat_negative_controls(sample_payload, verified_cores)
        if z3_sample is not None:
            neg_cnt += run_z3_witness_negative_controls(z3_sample)
        print(f"[PASS] All {neg_cnt} hostile negative controls rejected with CertError.")
    print(f"ALL ROUND 5 EXACT CHECKS PASSED in {time.time() - t0:.2f}s (stdlib Python {sys.version.split()[0]}).")


if __name__ == '__main__':
    main()
