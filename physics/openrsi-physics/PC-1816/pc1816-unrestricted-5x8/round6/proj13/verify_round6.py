#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, zero shared/external imports)
for PC-1816 Round 6 Track 2 (`proj13`) exact theorems, core certificates, exact algebraic
ONB witnesses, and compact streaming `.lrat.gz` proofs (`proj13_ray_lrat_v2`).

Run with assertions enabled (do NOT pass -O):
    python3 -B verify_round6.py --selftest --certs-dir certs \
        --witnesses results/exact_onb_witnesses_r6.json proofs/*.lrat.gz

Explicit mathematical conventions (resolving all Round 5 audit precision notes):
  - **Steered / conjugated-Bob ray count `R = |A union B*|`:** For a two-qutrit game at
    the maximally entangled state |Phi_3> = (|00>+|11>+|22>)/sqrt(3) with rank-1 projective
    ONB measurements A = {A_x} (Alice) and B = {B_y} (Bob), Born probability is
    p(a, b) = (1/3) |<a | b*>|^2, so p(a, b) = 0 <=> a perp b*. Every ray bound R below
    counts distinct rays in the steered union S = A union B* in C^3 (for non-self-conjugate
    ray sets, unconjugated |A union B| may differ).
  - **Complete-triple Kochen-Specker convention:** `ks_uncond_d` forbids 01-colorings
    f: S -> {0, 1} with f(u) + f(v) <= 1 on orthogonal edges and sum_{v in T} f(v) = 1 on
    every COMPLETE orthogonal triple T subset S. This is exact for projective-both-sides PT
    games because every measurement on Alice and Bob is a complete orthonormal basis of C^3.
  - **Zero distinct-basis assumption on `ks_uncond_d`:** Repeated bases within A or B and
    cross-party coincidences A_x = B_y* are all permitted. Exact peeling induction (delete
    0-triangle vertices via f(v)=0; delete degree-2 vertices of a single triangle (v,a,b)
    via f(v)=1-f(a)-f(b), leaving edge (a,b)) reduces a minimum-R counterexample to every
    vertex lying in >= 1 complete triangle with deg(v) >= 3. Partitioning on
    D = max_v tri_deg(v):
      * D = 1 forces a partition into vertex-disjoint triangles, impossible unless 3 | R.
      * D >= 2 forces 4*D + 1 <= R (C4-freeness makes the D triangles on v* disjoint on
        [R]\\{v*}, forbids cross-edges among the 2D neighbors of v*, and makes the >= 1
        external neighbor of each of those 2D vertices pairwise distinct by deg(v) >= 3).
  - **Explicit pairwise-distinct-basis assumption on Reiman & `onb_pack_d`:** Both Reiman
    bounds and `onb_pack_d` (R_min(k)) assume k PAIRWISE DISTINCT orthonormal bases in C^3.
    Sound `pure_tri_edges=True` drops non-triangle edges while preserving all k triangles,
    C4-freeness, 4-basis / distinct_sos obstructions, and C^3-realizability. Partitioning
    on D = max_v tri_deg(v) covers all ceil(3*k / R) <= D <= (R - 1) // 2.
  - **Strict audit hygiene:** Explicit `None` in ANY optional field — INCLUDING `Z_M: None`
    (fixing `round5/proj13/verify_round5.py:446`) — raises `CertError`. Every integer check
    enforces `type(x) is int` (rejecting `bool`/`float`). Every tag/kind/method/ring uses
    explicit `elif ... else: raise CertError(...)`.
"""
import argparse
import copy
import gzip
import io
import itertools
import json
import math
import re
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
    if type(x) is not int:
        raise CertError(f"{label}: expected strict int, got {type(x).__name__}")
    return x


def need_list(x, label="list"):
    if type(x) is not list:
        raise CertError(f"{label}: expected list, got {type(x).__name__}")
    return x


def need_dict(x, label="dict"):
    if type(x) is not dict:
        raise CertError(f"{label}: expected dict, got {type(x).__name__}")
    return x


def need_str(x, label="str"):
    if type(x) is not str:
        raise CertError(f"{label}: expected str, got {type(x).__name__}")
    return x


def get_opt_list(d, key, label=None):
    """Return optional list field d[key], or [] if absent. Explicit None -> CertError."""
    if key not in d:
        return []
    val = d[key]
    if val is None:
        raise CertError(f"{label or key}: explicit None is forbidden (omit key or use [])")
    return need_list(val, label or key)


_LRAT_ADD_RE = re.compile(r'^[1-9][0-9]*(?: -?[1-9][0-9]*)* 0(?: [1-9][0-9]*)+ 0$')
_LRAT_DEL_RE = re.compile(r'^d(?: [1-9][0-9]*)+ 0$')


def parse_strict_int_tok(tok, label="tok"):
    """Parse canonical decimal integer token (no '+', no whitespace, no float)."""
    if not tok:
        raise CertError(f"{label}: empty token")
    if tok[0] == '-':
        body = tok[1:]
        if not body or not body.isdigit() or (len(body) > 1 and body[0] == '0') or body == '0':
            raise CertError(f"{label}: non-canonical int token {tok!r}")
        return int(tok)
    if not tok.isdigit() or (len(tok) > 1 and tok[0] == '0'):
        raise CertError(f"{label}: non-canonical int token {tok!r}")
    return int(tok)


# ==================== 1. Sparse exact polynomial arithmetic (Z and Z[i]) ====================

def p_const(c, nv):
    c = int(c)
    return {} if c == 0 else {(0,) * nv: c}


def p_var(i, nv):
    e = [0] * nv
    e[i] = 1
    return {tuple(e): 1}


def p_add(a, b, sign=1):
    if not b:
        return dict(a)
    out = dict(a)
    for e, c in b.items():
        v = out.get(e, 0) + sign * c
        if v:
            out[e] = v
        elif e in out:
            del out[e]
    return out


def p_mul(a, b):
    if not a or not b:
        return {}
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            v = out.get(e, 0) + c1 * c2
            if v:
                out[e] = v
            elif e in out:
                del out[e]
    return out


def p_neg(a):
    return {e: -c for e, c in a.items()}


def cp_add(a, b, sign=1):
    return (p_add(a[0], b[0], sign), p_add(a[1], b[1], sign))


def cp_mul(a, b):
    return (p_add(p_mul(a[0], b[0]), p_mul(a[1], b[1]), -1),
            p_add(p_mul(a[0], b[1]), p_mul(a[1], b[0]), 1))


def cp_conj(a):
    return (dict(a[0]), p_neg(a[1]))


def v_hdot(u, v):
    acc = ({}, {})
    for i in range(3):
        acc = cp_add(acc, cp_mul(cp_conj(u[i]), v[i]), 1)
    return acc


def v_hcross(u, v):
    uc = (cp_conj(u[0]), cp_conj(u[1]), cp_conj(u[2]))
    vc = (cp_conj(v[0]), cp_conj(v[1]), cp_conj(v[2]))
    return (
        cp_add(cp_mul(uc[1], vc[2]), cp_mul(uc[2], vc[1]), -1),
        cp_add(cp_mul(uc[2], vc[0]), cp_mul(uc[0], vc[2]), -1),
        cp_add(cp_mul(uc[0], vc[1]), cp_mul(uc[1], vc[0]), -1),
    )


def parse_sparse_poly(raw, nv, label="poly"):
    need_list(raw, label)
    out = {}
    for idx, term in enumerate(raw):
        need_list(term, f"{label}[{idx}]")
        need(len(term) == 2, f"{label}[{idx}] must be [exps, coeff]")
        exps_raw, coef_raw = term[0], term[1]
        need_list(exps_raw, f"{label}[{idx}].exps")
        need(len(exps_raw) == nv, f"{label}[{idx}].exps length != {nv}")
        et = tuple(need_int(x, f"{label}[{idx}].e") for x in exps_raw)
        need(all(x >= 0 for x in et), f"{label}[{idx}]: negative exponent")
        c = need_int(coef_raw, f"{label}[{idx}].c")
        need(c != 0, f"{label}[{idx}]: zero coefficient forbidden")
        need(et not in out, f"{label}[{idx}]: duplicate monomial {et}")
        out[et] = c
    return out


def is_strict_pos_poly(p, pos_set, nv):
    """True iff p(x) > 0 for all x in R^nv with x_i > 0 for i in pos_set:
    every term has c > 0 and even exponent on every variable outside pos_set,
    AND at least one term depends ONLY on pos_set (including the constant term)."""
    if not p:
        return False
    has_strict = False
    for e, c in p.items():
        if c <= 0:
            return False
        only_pos = True
        for i in range(nv):
            if e[i] > 0 and i not in pos_set:
                only_pos = False
                if e[i] % 2 != 0:
                    return False
        if only_pos:
            has_strict = True
    return has_strict


# ==================== 2. Built-in 4-basis SOS, shared-ray, & Reiman bounds ====================

def verify_4basis_sos_lemma(mutate_sign=False):
    """Verify exact 4-basis 10-ray SOS identity over Z[i] (17 positive even monomials)."""
    nv = 6
    P0 = {}
    P1 = p_const(1, nv)
    C0, C1 = (P0, P0), (P1, P0)
    C = (p_var(0, nv), P0)
    S = (p_var(1, nv), P0)
    alpha = (p_var(2, nv), p_var(3, nv))
    beta = (p_var(4, nv), p_var(5, nv))
    e0, e1, e2 = (C1, C0, C0), (C0, C1, C0), (C0, C0, C1)
    u0 = (C, S, C0)
    u1 = (cp_add(C0, S, -1), C, C0)
    z = (C0, alpha, beta)
    y = v_hcross(u0, z)
    x = v_hcross(y, z)
    t = v_hcross(e1, x)
    w = v_hcross(t, x)
    need(v_hdot(u0, u1) == C0 and v_hdot(u0, e2) == C0 and v_hdot(u1, e2) == C0, "u basis not orth")
    need(v_hdot(z, e0) == C0 and v_hdot(y, u0) == C0 and v_hdot(y, z) == C0, "y/z orth fail")
    need(v_hdot(x, y) == C0 and v_hdot(x, z) == C0 and v_hdot(t, e1) == C0 and v_hdot(t, x) == C0, "x/t orth fail")
    need(v_hdot(w, t) == C0 and v_hdot(w, x) == C0, "w orth fail")

    ar, ai, br, bi = p_var(2, nv), p_var(3, nv), p_var(4, nv), p_var(5, nv)
    Na = p_add(p_mul(ar, ar), p_mul(ai, ai))
    Nb = p_add(p_mul(br, br), p_mul(bi, bi))
    Nz = p_add(Na, Nb)
    # Degeneracy guards on y[1], y[2], x[0]
    need(y[1] == cp_conj(cp_add(C0, cp_mul(C, beta), -1)), "y[1] degeneracy guard mismatch")
    need(y[2] == cp_conj(cp_mul(C, alpha)), "y[2] degeneracy guard mismatch")
    need(x[0] == (p_neg(p_mul(p_var(0, nv), Nz)), P0), "x[0] degeneracy guard mismatch")

    lhs_r, lhs_i = v_hdot(u1, w)
    need(lhs_i == P0, "4-basis imag part nonzero")
    Cr, Sr = p_var(0, nv), p_var(1, nv)
    inner = p_add(p_mul(p_mul(Cr, Cr), p_mul(Nz, Nz)),
                  p_mul(p_mul(Sr, Sr), p_mul(Nb, p_add(p_add(Na, Na), Nb))))
    rhs_r = p_mul(Cr, inner) if mutate_sign else p_neg(p_mul(Cr, inner))
    need(lhs_r == rhs_r, "4-basis SOS polynomial identity mismatch")
    need(len(inner) == 17, f"expected 17 monomials, got {len(inner)}")
    for exp, c in inner.items():
        need(c > 0 and all(e % 2 == 0 for e in exp), f"non-SOS monomial {exp}")
    return len(inner)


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
    """Exact Reiman C4-free lower bound ASSUMING k pairwise distinct ONBs in C^3."""
    def f(d):
        return 2 * d * (2 * d - 1)
    out = {}
    for k in range(7, 14):
        rmin = None
        for R in range(3, 30):
            q, rem = divmod(3 * k, R)
            lhs = rem * f(q + 1) + (R - rem) * f(q)
            if lhs <= R * (R - 1):
                rmin = R
                break
        need(rmin is not None, f"reiman failed k={k}")
        out[k] = rmin
    need(out == {7: 12, 8: 13, 9: 14, 10: 15, 11: 16, 12: 17, 13: 18}, f"unexpected reiman {out}")
    return out


# ==================== 3. Core certificate verifiers (pure + distinct_sos) ====================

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


def verify_distinct_sos_cert(cert):
    """Verify exact C^3 STRICT-DISTINCTNESS Positivstellensatz certificate (`distinct_sos`).

    Proves NO pairwise-linearly-independent nonzero ray map v: [R] -> C^3\\{0}
    satisfies Hermitian orthogonality <v_a, v_b> = 0 for all {a, b} in edges.
    (Because distinctness is used in seed scaling, diagonal phase gauging, and
    non-collinearity of Hermitian cross products, embeddings phi into any larger
    distinct-ray graph MUST be injective.)
    """
    R, el, eset = parse_core_graph(cert)
    need(R >= 4, "distinct_sos requires R >= 4")
    def has_e(u, v):
        return u != v and ((u, v) if u < v else (v, u)) in eset

    bt = need_list(cert.get('base_tri'), 'base_tri')
    need(len(bt) == 3, "base_tri must have length 3")
    e0 = need_int(bt[0], 'base_tri[0]')
    e1 = need_int(bt[1], 'base_tri[1]')
    e2 = need_int(bt[2], 'base_tri[2]')
    need(len({e0, e1, e2}) == 3 and 0 <= e0 < R and 0 <= e1 < R and 0 <= e2 < R, "invalid base_tri")
    need(has_e(e0, e1) and has_e(e0, e2) and has_e(e1, e2), "base_tri missing edge")

    vnames = need_list(cert.get('vars'), 'vars')
    for i, nm in enumerate(vnames):
        need_str(nm, f'vars[{i}]')
    nv = len(vnames)
    need(nv >= 1 and nv <= 16, f"unexpected var count {nv}")

    P0 = {}
    P1 = p_const(1, nv)
    C0, C1 = (P0, P0), (P1, P0)
    vecs = {e0: (C1, C0, C0), e1: (C0, C1, C0), e2: (C0, C0, C1)}

    seeds = need_list(cert.get('seeds'), 'seeds')
    need(len(seeds) >= 1, "seeds must be nonempty")
    used_vars = set()
    pos_set = set()
    nz_pairs = set()
    gauge_edges = set()  # undirected pairs {oa, xa} on {0,1,2}; must form a forest!
    for si, sd in enumerate(seeds):
        need_dict(sd, f'seeds[{si}]')
        v = need_int(sd.get('v'), f'seeds[{si}].v')
        need(0 <= v < R and v not in vecs, f"seeds[{si}].v invalid or duplicate")
        pa = need_int(sd.get('perp_axis'), f'seeds[{si}].perp_axis')
        oa = need_int(sd.get('one_axis'), f'seeds[{si}].one_axis')
        xa = need_int(sd.get('param_axis'), f'seeds[{si}].param_axis')
        need({pa, oa, xa} == {0, 1, 2}, f"seeds[{si}] axes must permute {{0,1,2}}")
        need(has_e(v, bt[pa]), f"seeds[{si}] missing orthogonality edge to base_tri[{pa}]")
        sk = need_str(sd.get('kind'), f'seeds[{si}].kind')
        row = [C0, C0, C0]
        row[oa] = C1
        if sk == 'real_pos':
            need('im_var' not in sd, f"seeds[{si}] real_pos must not have im_var")
            rv = need_int(sd.get('re_var'), f'seeds[{si}].re_var')
            need(0 <= rv < nv and rv not in used_vars, f"seeds[{si}].re_var invalid/reused")
            used_vars.add(rv)
            ge = (oa, xa) if oa < xa else (xa, oa)
            need(ge not in gauge_edges, f"seeds[{si}] duplicate diagonal phase-gauge axis pair {ge}")
            gauge_edges.add(ge)
            need(len(gauge_edges) <= 2, f"seeds[{si}] 3 phase-gauge edges form cycle on 3 axes")
            pos_set.add(rv)
            row[xa] = (p_var(rv, nv), P0)
        elif sk == 'complex_nz':
            rv = need_int(sd.get('re_var'), f'seeds[{si}].re_var')
            iv = need_int(sd.get('im_var'), f'seeds[{si}].im_var')
            need(0 <= rv < nv and 0 <= iv < nv and rv != iv, f"seeds[{si}] bad re/im var")
            need(rv not in used_vars and iv not in used_vars, f"seeds[{si}] reused var")
            used_vars.add(rv)
            used_vars.add(iv)
            nz_pairs.add((rv, iv))
            row[xa] = (p_var(rv, nv), p_var(iv, nv))
        else:
            raise CertError(f"seeds[{si}] unknown kind {sk!r}")
        vecs[v] = tuple(row)
    need(len(used_vars) == nv, "unused parameter variable in distinct_sos")

    def eval_pos_guard(gf, lbl):
        need_dict(gf, lbl)
        gk = need_str(gf.get('kind'), f'{lbl}.kind')
        if gk == 'pos_int':
            val = need_int(gf.get('val'), f'{lbl}.val')
            need(val > 0, f"{lbl}.val must be > 0")
            return p_const(val, nv)
        elif gk == 'pos_var':
            vi = need_int(gf.get('var'), f'{lbl}.var')
            need(vi in pos_set, f"{lbl}.var={vi} not in phase-gauged pos_vars")
            return p_var(vi, nv)
        elif gk == 'nz_pair':
            pr = need_list(gf.get('pair'), f'{lbl}.pair')
            need(len(pr) == 2, f"{lbl}.pair len != 2")
            ir = need_int(pr[0], f'{lbl}.pair[0]')
            ii = need_int(pr[1], f'{lbl}.pair[1]')
            need((ir, ii) in nz_pairs, f"{lbl}.pair={(ir,ii)} not in complex_nz pairs")
            vr, vi_p = p_var(ir, nv), p_var(ii, nv)
            return p_add(p_mul(vr, vr), p_mul(vi_p, vi_p), 1)
        elif gk == 'pos_poly':
            pp = parse_sparse_poly(gf.get('poly'), nv, f'{lbl}.poly')
            need(is_strict_pos_poly(pp, pos_set, nv), f"{lbl}.poly not strictly positive")
            return pp
        else:
            raise CertError(f"{lbl}: unknown guard kind {gk!r}")

    csteps = get_opt_list(cert, 'cross_steps')
    for ci, cs in enumerate(csteps):
        need_dict(cs, f'cross_steps[{ci}]')
        w = need_int(cs.get('v'), f'cross_steps[{ci}].v')
        u1 = need_int(cs.get('u1'), f'cross_steps[{ci}].u1')
        u2 = need_int(cs.get('u2'), f'cross_steps[{ci}].u2')
        need(0 <= w < R and w not in vecs, f"cross_steps[{ci}].v invalid/duplicate")
        need(u1 in vecs and u2 in vecs and u1 != u2, f"cross_steps[{ci}] bad parents {(u1,u2)}")
        need(has_e(w, u1) and has_e(w, u2), f"cross_steps[{ci}] missing parent edge")
        raw = v_hcross(vecs[u1], vecs[u2])
        div_f = get_opt_list(cs, 'div_factors', f'cross_steps[{ci}].div_factors')
        if div_f:
            g = P1
            for fi, gf in enumerate(div_f):
                g = p_mul(g, eval_pos_guard(gf, f'cross_steps[{ci}].div_factors[{fi}]'))
            qraw = need_list(cs.get('quot'), f'cross_steps[{ci}].quot')
            need(len(qraw) == 3, f"cross_steps[{ci}].quot len != 3")
            qvec = []
            for c_idx in range(3):
                pair = need_list(qraw[c_idx], f'cross_steps[{ci}].quot[{c_idx}]')
                need(len(pair) == 2, f"cross_steps[{ci}].quot[{c_idx}] len != 2")
                qr = parse_sparse_poly(pair[0], nv, f'quot[{c_idx}].re')
                qi = parse_sparse_poly(pair[1], nv, f'quot[{c_idx}].im')
                need(p_mul(g, qr) == raw[c_idx][0], f"cross_steps[{ci}] quot re mismatch at c={c_idx}")
                need(p_mul(g, qi) == raw[c_idx][1], f"cross_steps[{ci}] quot im mismatch at c={c_idx}")
                qvec.append((qr, qi))
            vecs[w] = tuple(qvec)
        else:
            need('quot' not in cs, f"cross_steps[{ci}] has quot without div_factors")
            vecs[w] = raw

    cons = need_list(cert.get('constraints'), 'constraints')
    mults = need_list(cert.get('multipliers'), 'multipliers')
    need(len(cons) >= 1 and len(cons) == len(mults), "constraints/multipliers length mismatch")
    lhs = P0
    for ki, (ce, mult) in enumerate(zip(cons, mults)):
        need_list(ce, f'constraints[{ki}]')
        need(len(ce) == 2, f'constraints[{ki}] len != 2')
        a = need_int(ce[0], f'constraints[{ki}][0]')
        b = need_int(ce[1], f'constraints[{ki}][1]')
        need(a in vecs and b in vecs and has_e(a, b), f"constraints[{ki}] edge {(a,b)} invalid/undefined")
        need_dict(mult, f'multipliers[{ki}]')
        pr = parse_sparse_poly(mult.get('re'), nv, f'multipliers[{ki}].re')
        pi = parse_sparse_poly(mult.get('im'), nv, f'multipliers[{ki}].im')
        fr, fi = v_hdot(vecs[a], vecs[b])
        lhs = p_add(lhs, p_mul(pr, fr), 1)
        lhs = p_add(lhs, p_mul(pi, fi), 1)

    g_list = get_opt_list(cert, 'rhs_guard_factors')
    g_rhs = P1
    for gi, gf in enumerate(g_list):
        g_rhs = p_mul(g_rhs, eval_pos_guard(gf, f'rhs_guard_factors[{gi}]'))
    rpos = parse_sparse_poly(cert.get('rhs_pos_poly'), nv, 'rhs_pos_poly')
    need(is_strict_pos_poly(rpos, pos_set, nv), "rhs_pos_poly is not strictly positive")
    sos_acc = rpos
    for si, entry in enumerate(get_opt_list(cert, 'rhs_sos')):
        need_list(entry, f'rhs_sos[{si}]')
        need(len(entry) == 2, f'rhs_sos[{si}] len != 2')
        coef = need_int(entry[0], f'rhs_sos[{si}].coeff')
        need(coef > 0, f'rhs_sos[{si}].coeff must be > 0')
        sq = parse_sparse_poly(entry[1], nv, f'rhs_sos[{si}].poly')
        sos_acc = p_add(sos_acc, p_mul(p_const(coef, nv), p_mul(sq, sq)), 1)
    rhs = p_mul(g_rhs, sos_acc)
    need(lhs == rhs, "distinct_sos exact polynomial identity LHS != RHS")

    return {
        'R': R, 'edges': el, 'n_edges': len(el), 'method': 'distinct_sos',
        'kind': 'dsos', 'n_vars': nv, 'n_cons': len(cons), 'n_terms': len(rhs),
    }


def verify_pure_dual_cert(cert):
    """Verify pure-orthogonality C^3 dual certs (`M_lp`, `M_sdp`, `regamma_sdp`, `regamma_qab_sdp`)
    using the exact audited Round 4/5 dual schema (`Z_M`, `Z_u`, `Z_q`, `mu`, `nu`, `alpha`, `beta`).
    Explicitly rejects `Z_M: None` (closing Round 5 audit minor note #3)."""
    method = need_str(cert.get('method'), 'method')
    need(method in ('M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp'), f"unknown dual method {method!r}")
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
    if 'Z_M' in cert:
        need(cert['Z_M'] is not None, "Z_M: explicit None is forbidden (omit key when unused)")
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

    # Reject deprecated/unknown Z_qab key explicitly
    need('Z_qab' not in cert, "unexpected key Z_qab (use Z_q)")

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

    # Check triangle inequality upper bound on Re(t_{uvw}) in [-1, 1] and m_{uv} in [0, 1]
    sum_pos_m = sum(v for v in c_m.values() if v > 0)
    sum_abs_t = sum(abs(v) for v in c_t.values())
    rhs = C_const + sum_pos_m + sum_abs_t
    need(rhs < 0, f"dual cert failed: rhs={rhs} >= 0")
    return {
        'R': R, 'edges': el, 'n_edges': len(el), 'method': method,
        'kind': 'core', 'spd_blocks': n_spd, 'rhs': rhs,
    }


def verify_core_cert(cert):
    need_dict(cert, 'cert')
    method = need_str(cert.get('method'), 'cert.method')
    if method == 'distinct_sos':
        return verify_distinct_sos_cert(cert)
    elif method in ('M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp'):
        return verify_pure_dual_cert(cert)
    else:
        raise CertError(f"unsupported core cert method {method!r}")


# ==================== 4. Exact algebraic ONB witnesses (Z and Z[q]/(minpoly)) ====================

def _qpoly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def _qpoly_gcd(a, b):
    """Exact monic gcd in Q[q] via Euclidean algorithm (Fraction arithmetic)."""
    a = _qpoly_trim([Fraction(x) for x in a])
    b = _qpoly_trim([Fraction(x) for x in b])
    while b:
        db = len(b) - 1
        lb = b[-1]
        rem = list(a)
        while len(rem) - 1 >= db and rem:
            coef = rem[-1] / lb
            shift = len(rem) - 1 - db
            for i in range(db + 1):
                rem[shift + i] -= coef * b[i]
            rem = _qpoly_trim(rem)
        a, b = b, rem
    if a:
        la = a[-1]
        a = [x / la for x in a]
    return a


def _zpoly_mod(a, m_asc):
    """Exact remainder in Z[q] modulo MONIC integer polynomial m_asc (ascending order)."""
    d = len(m_asc) - 1
    out = list(a)
    while len(out) > d:
        c = out.pop()
        if c:
            shift = len(out) - d
            for i in range(d):
                out[shift + i] -= c * m_asc[i]
    while len(out) < d:
        out.append(0)
    return out


def _zpoly_mul_mod(a, b, m_asc):
    d = len(m_asc) - 1
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] += ai * bj
    return _zpoly_mod(prod, m_asc)


def _zpoly_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def _zpoly_add(a, b):
    return [x + y for x, y in zip(a, b)]


def _horner_frac(m_asc, x):
    acc = Fraction(0)
    for c in reversed(m_asc):
        acc = acc * x + c
    return acc


def verify_exact_onb_witness(rec):
    """Verify exact Z^3 or Z[q]/(minpoly)^3 witness of k pairwise distinct ONBs on R distinct rays."""
    need_dict(rec, 'witness')
    tag = need_str(rec.get('tag'), 'witness.tag')
    R = need_int(rec.get('R'), f'{tag}.R')
    k = need_int(rec.get('k'), f'{tag}.k')
    need(R >= 3 and k >= 1, f"{tag}: invalid R or k")
    ring = need_str(rec.get('ring'), f'{tag}.ring')

    raw_tris = need_list(rec.get('tris'), f'{tag}.tris')
    need(len(raw_tris) == k, f"{tag}: expected {k} tris, got {len(raw_tris)}")
    tset = set()
    tris = []
    for ti, rt in enumerate(raw_tris):
        need_list(rt, f'{tag}.tris[{ti}]')
        need(len(rt) == 3, f'{tag}.tris[{ti}] len != 3')
        a = need_int(rt[0], f'{tag}.t0')
        b = need_int(rt[1], f'{tag}.t1')
        c = need_int(rt[2], f'{tag}.t2')
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"{tag}: bad tri {rt}")
        key = tuple(sorted((a, b, c)))
        need(key not in tset, f"{tag}: duplicate tri {key}")
        tset.add(key)
        tris.append(key)

    if ring == 'Z':
        raw_v = need_list(rec.get('vecs_Z'), f'{tag}.vecs_Z')
        need(len(raw_v) == R, f"{tag}: expected {R} vecs")
        vecs = []
        for i, rv in enumerate(raw_v):
            need_list(rv, f'{tag}.vecs_Z[{i}]')
            need(len(rv) == 3, f'{tag}.vecs_Z[{i}] len != 3')
            v = (need_int(rv[0]), need_int(rv[1]), need_int(rv[2]))
            need(v != (0, 0, 0), f"{tag}: zero vec {i}")
            vecs.append(v)
        for i in range(R):
            ax, ay, az = vecs[i]
            for j in range(i + 1, R):
                bx, by, bz = vecs[j]
                need(ay * bz - az * by != 0 or az * bx - ax * bz != 0 or ax * by - ay * bx != 0,
                     f"{tag}: collinear pair {(i, j)}")
        for a, b, c in tris:
            for u, v in ((a, b), (a, c), (b, c)):
                ux, uy, uz = vecs[u]; vx, vy, vz = vecs[v]
                need(ux * vx + uy * vy + uz * vz == 0, f"{tag}: non-orthogonal pair {(u, v)}")
        mac = max(abs(x) for v in vecs for x in v)
        return {'tag': tag, 'k': k, 'R': R, 'ring': ring, 'tris': tris, 'max_abs': mac}

    elif ring.startswith('Z[q]/'):
        m_raw = need_list(rec.get('minpoly_asc'), f'{tag}.minpoly_asc')
        need(len(m_raw) >= 3, f"{tag}: minpoly deg must be >= 2")
        m_asc = [need_int(c, f'{tag}.minpoly[{i}]') for i, c in enumerate(m_raw)]
        need(m_asc[-1] == 1, f"{tag}: minpoly must be monic")
        deg = len(m_asc) - 1
        rb = need_list(rec.get('root_bracket'), f'{tag}.root_bracket')
        need(len(rb) == 2, f"{tag}: root_bracket len != 2")
        lo_p = need_list(rb[0], f'{tag}.lo'); hi_p = need_list(rb[1], f'{tag}.hi')
        need(len(lo_p) == 2 and len(hi_p) == 2, f"{tag}: bracket rational len != 2")
        lo_d = need_int(lo_p[1]); hi_d = need_int(hi_p[1])
        need(lo_d > 0 and hi_d > 0, f"{tag}: non-positive bracket denominator")
        lo = Fraction(need_int(lo_p[0]), lo_d)
        hi = Fraction(need_int(hi_p[0]), hi_d)
        need(lo < hi, f"{tag}: root_bracket requires lo < hi")
        flo = _horner_frac(m_asc, lo)
        fhi = _horner_frac(m_asc, hi)
        need(flo * fhi < 0, f"{tag}: IVT sign change failed f(lo)={flo}, f(hi)={fhi}")

        raw_v = need_list(rec.get('vecs_poly'), f'{tag}.vecs_poly')
        need(len(raw_v) == R, f"{tag}: expected {R} vecs")
        zero_p = [0] * deg
        vecs = []
        mac = 0
        for i, rv in enumerate(raw_v):
            need_list(rv, f'{tag}.vecs_poly[{i}]')
            need(len(rv) == 3, f'{tag}.vecs_poly[{i}] len != 3')
            row = []
            for c_idx in range(3):
                cp = need_list(rv[c_idx], f'{tag}.vecs_poly[{i}][{c_idx}]')
                need(len(cp) == deg, f"{tag}.vecs_poly[{i}][{c_idx}] len != {deg}")
                ci = [need_int(x) for x in cp]
                for x in ci:
                    if abs(x) > mac: mac = abs(x)
                row.append(ci)
            # Unit check via gcd(coord, minpoly) == 1 => nonzero at EVERY root q*!
            need(any(any(x != 0 for x in co) and _qpoly_gcd(co, m_asc) == [Fraction(1)] for co in row),
                 f"{tag}: vec {i} not provably nonzero at root via gcd==1")
            vecs.append(tuple(row))

        for a, b, c in tris:
            for u, v in ((a, b), (a, c), (b, c)):
                dp = _zpoly_add(_zpoly_add(_zpoly_mul_mod(vecs[u][0], vecs[v][0], m_asc),
                                           _zpoly_mul_mod(vecs[u][1], vecs[v][1], m_asc)),
                                _zpoly_mul_mod(vecs[u][2], vecs[v][2], m_asc))
                need(dp == zero_p, f"{tag}: non-orthogonal pair {(u, v)} mod minpoly")

        # Non-collinearity: for every i < j, at least one cross component is coprime to minpoly!
        for i in range(R):
            ux, uy, uz = vecs[i]
            for j in range(i + 1, R):
                vx, vy, vz = vecs[j]
                cx = _zpoly_sub(_zpoly_mul_mod(uy, vz, m_asc), _zpoly_mul_mod(uz, vy, m_asc))
                cy = _zpoly_sub(_zpoly_mul_mod(uz, vx, m_asc), _zpoly_mul_mod(ux, vz, m_asc))
                cz = _zpoly_sub(_zpoly_mul_mod(ux, vy, m_asc), _zpoly_mul_mod(uy, vx, m_asc))
                ok_nc = False
                for cc in (cx, cy, cz):
                    if any(x != 0 for x in cc) and _qpoly_gcd(cc, m_asc) == [Fraction(1)]:
                        ok_nc = True
                        break
                need(ok_nc, f"{tag}: pair {(i, j)} not provably non-collinear (gcd != 1)")
        return {'tag': tag, 'k': k, 'R': R, 'ring': ring, 'tris': tris, 'max_abs': mac}
    else:
        raise CertError(f"{tag}: unsupported witness ring {ring!r}")


# ==================== 5. Deterministic CNF builder (`sym_v2`) ====================

def atmost_sinz(lits, k, new_var):
    n = len(lits)
    if k >= n: return []
    if k < 0: return [[]]
    if k == 0: return [[-x] for x in lits]
    s = {}; cls = []
    for i in range(n - 1):
        m = min(i + 1, k)
        for j in range(1, m + 1):
            s[(i, j)] = new_var()
        cls.append([-lits[i], s[(i, 1)]])
        if i > 0:
            for j in range(1, min(i, k) + 1):
                cls.append([-s[(i - 1, j)], s[(i, j)]])
            for j in range(2, m + 1):
                cls.append([-lits[i], -s[(i - 1, j - 1)], s[(i, j)]])
            if i >= k:
                cls.append([-lits[i], -s[(i - 1, k)]])
    cls.append([-lits[n - 1], -s[(n - 2, k)]])
    return cls


def atleast_sinz(lits, k, new_var):
    n = len(lits)
    if k <= 0: return []
    if k > n: return [[]]
    s = {}; cls = []
    for i in range(n):
        xi = lits[i]; m = min(i + 1, k)
        for j in range(1, m + 1):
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


def lex_leq_red(xs, ys, new_var):
    filt = []; seen = set()
    for x, y in zip(xs, ys):
        if x == y: continue
        key = (x, y) if x < y else (y, x)
        if key in seen: continue
        seen.add(key)
        filt.append((x, y))
    if not filt: return []
    cls = []; prev = None
    for idx, (x, y) in enumerate(filt):
        if prev is None:
            cls.append([-x, y])
            if idx + 1 < len(filt):
                p = new_var()
                cls.append([x, y, p]); cls.append([-x, -y, p]); prev = p
        else:
            cls.append([-prev, -x, y])
            if idx + 1 < len(filt):
                p = new_var()
                cls.append([-prev, x, y, p]); cls.append([-prev, -x, -y, p]); prev = p
    return cls


def rebuild_cnf_v2(mode, R, D, k_min=None):
    need_int(R, 'R'); need_int(D, 'D')
    need(3 <= R <= 40, f"R={R} out of range")
    nv = [0]
    def new_var():
        nv[0] += 1; return nv[0]

    emap = {}
    for u in range(R):
        for v in range(u + 1, R):
            emap[(u, v)] = new_var()
    def ev(a, b):
        return emap[(a, b)] if a < b else emap[(b, a)]

    tmap = {}
    for a in range(R):
        for b in range(a + 1, R):
            for c in range(b + 1, R):
                tmap[(a, b, c)] = new_var()

    cls = []
    t_inc = [[] for _ in range(R)]
    e_tris = {e: [] for e in emap} if mode == 'onb_pack_d' else None
    for (a, b, c), tv in tmap.items():
        eab, eac, ebc = emap[(a, b)], emap[(a, c)], emap[(b, c)]
        cls.append([-tv, eab]); cls.append([-tv, eac]); cls.append([-tv, ebc])
        cls.append([-eab, -eac, -ebc, tv])
        t_inc[a].append(tv); t_inc[b].append(tv); t_inc[c].append(tv)
        if e_tris is not None:
            e_tris[(a, b)].append(tv); e_tris[(a, c)].append(tv); e_tris[(b, c)].append(tv)

    if mode == 'onb_pack_d':
        for e, tl in e_tris.items():
            cls.append([-emap[e]] + tl)

    for a, b, c, d in itertools.combinations(range(R), 4):
        eab, eac, ead = emap[(a, b)], emap[(a, c)], emap[(a, d)]
        ebc, ebd, ecd = emap[(b, c)], emap[(b, d)], emap[(c, d)]
        cls.append([-eab, -ebc, -ecd, -ead])
        cls.append([-eab, -ebd, -ecd, -eac])
        cls.append([-eac, -ebc, -ebd, -ead])

    order = [(u, v) for u in range(R) for v in range(u + 1, R)]
    base_vec = [-emap[e] for e in order]
    def pvec(perm):
        return [-ev(perm[u], perm[v]) for u, v in order]

    if mode == 'ks_uncond_d':
        need(k_min is None, "ks_uncond_d requires k_min=None")
        need(D >= 1, "D must be >= 1")
        for v in range(R):
            cls.append(t_inc[v][:])
            e_inc = [ev(v, u) for u in range(R) if u != v]
            cls.extend(atleast_sinz(e_inc, 3, new_var))
        if D == 1:
            need(R >= 6 and R % 3 == 0, f"D=1 requires 3|R and R>=6, got R={R}")
            g = R // 3
            pinned = {(3 * i, 3 * i + 1, 3 * i + 2) for i in range(g)}
            for a, b, c in sorted(pinned):
                cls.append([emap[(a, b)]]); cls.append([emap[(a, c)]]); cls.append([emap[(b, c)]])
            for tri, tv in tmap.items():
                if tri not in pinned:
                    cls.append([-tv])
            for i in range(g):
                a, b, c = 3 * i, 3 * i + 1, 3 * i + 2
                for x, y in ((a, b), (b, c)):
                    p = list(range(R)); p[x], p[y] = p[y], p[x]
                    cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
            for i in range(g - 1):
                p = list(range(R))
                for off in range(3):
                    p[3 * i + off], p[3 * (i + 1) + off] = p[3 * (i + 1) + off], p[3 * i + off]
                cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
        else:
            need(4 * D + 1 <= R, f"ks_uncond_d D={D} requires 4D+1 <= R={R}")
            for v in range(1, R):
                cls.extend(atmost_sinz(t_inc[v], D, new_var))
            pinned = set()
            for i in range(D):
                a, b = 2 * i + 1, 2 * i + 2
                pinned.add((0, a, b))
                cls.append([emap[(0, a)]]); cls.append([emap[(0, b)]]); cls.append([emap[(a, b)]])
            for b in range(1, R):
                for c in range(b + 1, R):
                    if (0, b, c) not in pinned:
                        cls.append([-tmap[(0, b, c)]])
            for k in range(1, 2 * D + 1):
                cls.append([emap[(k, 2 * D + k)]])
            for i in range(D):
                p = list(range(R))
                p[2 * i + 1], p[2 * i + 2] = p[2 * i + 2], p[2 * i + 1]
                p[2 * D + 2 * i + 1], p[2 * D + 2 * i + 2] = p[2 * D + 2 * i + 2], p[2 * D + 2 * i + 1]
                cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
            for i in range(D - 1):
                p = list(range(R))
                p[2 * i + 1], p[2 * i + 3] = p[2 * i + 3], p[2 * i + 1]
                p[2 * i + 2], p[2 * i + 4] = p[2 * i + 4], p[2 * i + 2]
                p[2 * D + 2 * i + 1], p[2 * D + 2 * i + 3] = p[2 * D + 2 * i + 3], p[2 * D + 2 * i + 1]
                p[2 * D + 2 * i + 2], p[2 * D + 2 * i + 4] = p[2 * D + 2 * i + 4], p[2 * D + 2 * i + 2]
                cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
            for u in range(4 * D + 1, R - 1):
                p = list(range(R)); p[u], p[u + 1] = p[u + 1], p[u]
                cls.extend(lex_leq_red(base_vec, pvec(p), new_var))

    elif mode == 'onb_pack_d':
        need_int(k_min, 'k_min')
        need(k_min >= 1 and D >= 1 and 2 * D + 1 <= R and 3 * k_min <= R * D,
             f"invalid onb_pack_d params R={R}, D={D}, k_min={k_min}")
        cls.extend(atleast_sinz(list(tmap.values()), k_min, new_var))
        for v in range(1, R):
            cls.extend(atmost_sinz(t_inc[v], D, new_var))
        for i in range(D):
            a, b = 2 * i + 1, 2 * i + 2
            cls.append([emap[(0, a)]]); cls.append([emap[(0, b)]]); cls.append([emap[(a, b)]])
        for u in range(2 * D + 1, R):
            cls.append([-emap[(0, u)]])
        for i in range(D):
            p = list(range(R)); p[2 * i + 1], p[2 * i + 2] = p[2 * i + 2], p[2 * i + 1]
            cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
        for i in range(D - 1):
            p = list(range(R))
            p[2 * i + 1], p[2 * i + 3] = p[2 * i + 3], p[2 * i + 1]
            p[2 * i + 2], p[2 * i + 4] = p[2 * i + 4], p[2 * i + 2]
            cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
        for u in range(2 * D + 1, R - 1):
            p = list(range(R)); p[u], p[u + 1] = p[u + 1], p[u]
            cls.extend(lex_leq_red(base_vec, pvec(p), new_var))
    else:
        raise CertError(f"unknown CNF mode {mode!r}")

    return cls, nv[0], emap, tmap


# ==================== 6. Positive controls (Cabello 5x9, Peres-33, CK-31, witnesses) ====================

def _is_01_colorable(R, edges, tris):
    adj = [0] * R
    for u, v in edges:
        adj[u] |= (1 << v); adj[v] |= (1 << u)
    t_inc = [[] for _ in range(R)]
    for ti, (a, b, c) in enumerate(tris):
        t_inc[a].append(ti); t_inc[b].append(ti); t_inc[c].append(ti)
    f = [-1] * R
    order = sorted(range(R), key=lambda v: -len(t_inc[v]))
    def bt(idx):
        while idx < R and f[order[idx]] != -1:
            idx += 1
        if idx == R:
            return True
        v = order[idx]
        for val in (1, 0):
            if val == 1 and any(f[u] == 1 for u in range(R) if (adj[v] >> u) & 1):
                continue
            f[v] = val; ok = True
            for ti in t_inc[v]:
                a, b, c = tris[ti]
                ones = (f[a] == 1) + (f[b] == 1) + (f[c] == 1)
                if ones > 1 or (ones == 0 and f[a] != -1 and f[b] != -1 and f[c] != -1):
                    ok = False; break
            if ok and bt(idx + 1):
                return True
            f[v] = -1
        return False
    return bt(0)


def _check_graph_satisfies_sym_v2(R, edges, tris, mode):
    """Canonicalize graph into the exact symmetry-broken subgroup of `rebuild_cnf_v2`
    and verify by direct assignment + unit propagation that ALL structural & lex-leader
    constraints hold (no SAT solver needed!)."""
    eset = {(min(u, v), max(u, v)) for u, v in edges}
    adj = [set() for _ in range(R)]
    for u, v in eset:
        adj[u].add(v); adj[v].add(u)
    t_inc = [[] for _ in range(R)]
    for tr in tris:
        a, b, c = sorted(tr)
        t_inc[a].append((a, b, c)); t_inc[b].append((a, b, c)); t_inc[c].append((a, b, c))
    D = max(len(t_inc[v]) for v in range(R))
    v0 = max(range(R), key=lambda v: len(t_inc[v]))
    # Pin v0 -> 0 and its D triangle pairs -> (1,2), ..., (2D-1, 2D)
    perm_old = [v0]
    used = {v0}
    for tr in t_inc[v0]:
        pair = [x for x in tr if x != v0]
        need(len(pair) == 2 and pair[0] not in used and pair[1] not in used, "triangles on v0 not disjoint (C4!)")
        perm_old.extend(pair); used.update(pair)
    if mode == 'ks_uncond_d':
        need(D >= 2 and 4 * D + 1 <= R, f"unexpected D={D} for R={R}")
        for k in range(1, 2 * D + 1):
            u_old = perm_old[k]
            ext = sorted(adj[u_old] - used)
            need(len(ext) >= 1, f"vertex {u_old} lacks external neighbor (deg<3 or C4!)")
            perm_old.append(ext[0]); used.add(ext[0])
    rest = [v for v in range(R) if v not in used]
    perm_old.extend(rest)
    need(len(perm_old) == R and len(set(perm_old)) == R, "bad initial perm")

    # Relabel edges under perm_old[new] = old
    def cur_eset(po):
        inv = {o: n for n, o in enumerate(po)}
        return {(min(inv[u], inv[v]), max(inv[u], inv[v])) for u, v in eset}

    def edge_key(es):
        return tuple(0 if (u, v) in es else 1 for u in range(R) for v in range(u + 1, R))

    # Build generators of the exact subgroup in rebuild_cnf_v2
    gens = []
    if mode == 'ks_uncond_d':
        for i in range(D):
            p = list(range(R))
            p[2*i+1], p[2*i+2] = p[2*i+2], p[2*i+1]
            p[2*D+2*i+1], p[2*D+2*i+2] = p[2*D+2*i+2], p[2*D+2*i+1]
            gens.append(p)
        for i in range(D - 1):
            p = list(range(R))
            p[2*i+1], p[2*i+3] = p[2*i+3], p[2*i+1]
            p[2*i+2], p[2*i+4] = p[2*i+4], p[2*i+2]
            p[2*D+2*i+1], p[2*D+2*i+3] = p[2*D+2*i+3], p[2*D+2*i+1]
            p[2*D+2*i+2], p[2*D+2*i+4] = p[2*D+2*i+4], p[2*D+2*i+2]
            gens.append(p)
        for u in range(4*D+1, R-1):
            p = list(range(R)); p[u], p[u+1] = p[u+1], p[u]
            gens.append(p)
    else:
        for i in range(D):
            p = list(range(R)); p[2*i+1], p[2*i+2] = p[2*i+2], p[2*i+1]
            gens.append(p)
        for i in range(D - 1):
            p = list(range(R))
            p[2*i+1], p[2*i+3] = p[2*i+3], p[2*i+1]
            p[2*i+2], p[2*i+4] = p[2*i+4], p[2*i+2]
            gens.append(p)
        for u in range(2*D+1, R-1):
            p = list(range(R)); p[u], p[u+1] = p[u+1], p[u]
            gens.append(p)

    # Steepest descent until local (= generator-fixed) lex minimum
    po = list(perm_old)
    es = cur_eset(po)
    ek = edge_key(es)
    while True:
        improved = False
        for g in gens:
            # Applying g: new edge (u,v) comes from old (g[u], g[v])
            po2 = [po[g[u]] for u in range(R)]
            es2 = cur_eset(po2)
            ek2 = edge_key(es2)
            if ek2 < ek:
                po, es, ek = po2, es2, ek2
                improved = True
                break
        if not improved:
            break

    # Explicitly verify ALL C4-free, pinned triangles, pinned matching, degree, and generator lex conditions!
    for a, b, c, d in itertools.combinations(range(R), 4):
        need(not ((a,b) in es and (b,c) in es and (c,d) in es and (a,d) in es), "C4 violation")
        need(not ((a,b) in es and (b,d) in es and (c,d) in es and (a,c) in es), "C4 violation")
        need(not ((a,c) in es and (b,c) in es and (b,d) in es and (a,d) in es), "C4 violation")
    for i in range(D):
        a, b = 2*i+1, 2*i+2
        need((0, a) in es and (0, b) in es and (a, b) in es, "pinned tri missing")
    if mode == 'ks_uncond_d':
        for k in range(1, 2*D+1):
            need((k, 2*D+k) in es, "pinned matching missing")
        for v in range(R):
            dv = sum(1 for u in range(R) if u != v and ((u, v) if u < v else (v, u)) in es)
            need(dv >= 3, "deg < 3")
    else:
        for u in range(2*D+1, R):
            need((0, u) not in es, "onb_pack_d extra edge on 0")
    for g in gens:
        po2 = [po[g[u]] for u in range(R)]
        need(ek <= edge_key(cur_eset(po2)), "lex-leader check failed")
    # Construct an explicit total Boolean assignment satisfying EVERY clause of rebuild_cnf_v2!
    if R <= 33:
        k_arg = len(tris) if mode == 'onb_pack_d' else None
        cls, nvars, emap, tmap = rebuild_cnf_v2(mode, R, D, k_min=k_arg)
        val = [0] * (nvars + 1)
        for e, vid in emap.items():
            val[vid] = 1 if e in es else -1
        for (a, b, c), tid in tmap.items():
            val[tid] = 1 if ((a, b) in es and (a, c) in es and (b, c) in es) else -1
        # Filter down to residual clauses (only auxiliary Sinz/lex variables remain unassigned)
        rem_cls = []
        occ_pos = defaultdict(list)
        occ_neg = defaultdict(list)
        queue = []
        for cl in cls:
            sat = False
            ul = []
            for l in cl:
                v = l if l > 0 else -l
                s = val[v]
                if (s == 1 and l > 0) or (s == -1 and l < 0):
                    sat = True
                    break
                if s == 0:
                    ul.append(l)
            if sat:
                continue
            need(len(ul) > 0, f"CNF clause falsified on positive control ({mode} R={R} D={D})!")
            if len(ul) == 1:
                queue.append(ul[0])
            else:
                ci = len(rem_cls)
                rem_cls.append(ul)
                for l in ul:
                    (occ_pos if l > 0 else occ_neg)[l if l > 0 else -l].append(ci)

        def propagate(init_lits):
            trail = []
            q = list(init_lits)
            qi = 0
            while qi < len(q):
                lit = q[qi]; qi += 1
                v = lit if lit > 0 else -lit
                want = 1 if lit > 0 else -1
                cur = val[v]
                if cur == want:
                    continue
                if cur == -want:
                    for tv in trail:
                        val[tv] = 0
                    return None
                val[v] = want
                trail.append(v)
                falsified_list = occ_neg[v] if want == 1 else occ_pos[v]
                for ci in falsified_list:
                    cl = rem_cls[ci]
                    sat = False; unass = 0; last_u = 0
                    for l in cl:
                        lv = l if l > 0 else -l
                        ls = val[lv]
                        if (ls == 1 and l > 0) or (ls == -1 and l < 0):
                            sat = True; break
                        if ls == 0:
                            unass += 1; last_u = l
                    if sat:
                        continue
                    if unass == 0:
                        for tv in trail:
                            val[tv] = 0
                        return None
                    if unass == 1:
                        q.append(last_u)
            return trail

        need(propagate(queue) is not None, f"CNF unit-prop conflict on positive control ({mode} R={R} D={D})!")
        # Complete all remaining unconstrained Sinz/lex auxiliary variables into a total assignment
        for v in range(1, nvars + 1):
            if val[v] == 0:
                if propagate([-v]) is None:
                    need(propagate([v]) is not None, f"CNF aux completion failed on ({mode} R={R} D={D})!")
        # Final direct literal check on EVERY clause of rebuild_cnf_v2
        for cl in cls:
            ok = False
            for l in cl:
                s = val[l if l > 0 else -l]
                if (s == 1 and l > 0) or (s == -1 and l < 0):
                    ok = True; break
            need(ok, f"CNF clause unsatisfied in total assignment ({mode} R={R} D={D})!")
    return D


def verify_classic_ks_positive_controls(selftest=False):
    """Verify exact Z[omega] E57 + Cabello 5x9 (33v/78e/14t), exact Z[sqrt(2)] Peres-33
    (33v/72e/16t), and exact Z^3 Conway-Kochen-31 (31v/71e/17t): exact orthogonality,
    01-uncolorability, and sym_v2 `ks_uncond_d` CNF soundness!"""
    # 1. Exact Eisenstein Z[omega] (a + b*omega, omega^2 + omega + 1 = 0) E57 & Cabello 5x9
    def zw_mul(x, y):
        a, b = x; c, d = y
        return (a * c - b * d, a * d + b * c - b * d)
    def zw_conj(x):
        a, b = x
        return (a - b, -b)
    def zw_hdot(u, v):
        r0, r1 = 0, 0
        for i in range(3):
            p0, p1 = zw_mul(zw_conj(u[i]), v[i])
            r0 += p0; r1 += p1
        return (r0, r1)
    u6 = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    e57 = []
    for raw in itertools.product(u6, repeat=3):
        if raw == ((0, 0), (0, 0), (0, 0)):
            continue
        # Canonicalize up to u6 unit multiple (first nonzero coord -> (1, 0))
        u_inv = None
        for c in raw:
            if c != (0, 0):
                u_inv = zw_conj(c)  # for u6 units, |c|^2 = 1 so c^{-1} = conj(c)!
                break
        can = tuple(zw_mul(u_inv, c) for c in raw)
        if can not in e57:
            e57.append(can)
    need(len(e57) == 57, f"expected 57 E57 rays, got {len(e57)}")
    e57_edges = [(i, j) for i in range(57) for j in range(i + 1, 57) if zw_hdot(e57[i], e57[j]) == (0, 0)]
    need(len(e57_edges) == 174, f"expected 174 E57 edges, got {len(e57_edges)}")
    eset57 = set(e57_edges)
    e57_bases = [(i, j, k) for i in range(57) for j in range(i + 1, 57) if (i, j) in eset57
                 for k in range(j + 1, 57) if (i, k) in eset57 and (j, k) in eset57]
    need(len(e57_bases) == 22, f"expected 22 E57 bases, got {len(e57_bases)}")
    # Cabello 5x9: 5 disjoint bases of MUB + Fourier + 9 Bob bases (14 bases, 33 rays)
    std_b = [b for b in e57_bases if 0 in b or all(sum(1 for c in e57[v] if c != (0,0)) == 1 for v in b)]
    # Select standard basis + 4 pairwise-disjoint full-support bases forming Cabello 5x9 (33 rays, 14 tris)
    full_b = [b for b in e57_bases if all(all(c != (0, 0) for c in e57[v]) for v in b)]
    std0 = [b for b in e57_bases if all(sum(1 for c in e57[v] if c != (0, 0)) == 1 for v in b)][0]
    # Find 4 full-support bases covering 0/243 classical words against the 9 two-support bases!
    two_b = [b for b in e57_bases if b != std0 and b not in full_b]
    need(len(full_b) == 12 and len(two_b) == 9, f"E57 basis split bad: {len(full_b)}, {len(two_b)}")
    cab_alice = None
    for quad in itertools.combinations(full_b, 4):
        s_vs = set(std0)
        ok_d = True
        for b in quad:
            if s_vs & set(b): ok_d = False; break
            s_vs.update(b)
        if not ok_d: continue
        ab = (std0,) + quad
        # Check every word w in {0,1,2}^5 hits some Bob basis b in two_b (all 3 rays of b orth to some ray in w)
        if all(any(all(any(((ab[x][w[x]], r) if ab[x][w[x]] < r else (r, ab[x][w[x]])) in eset57
                           for x in range(5)) for r in bb) for bb in two_b)
               for w in itertools.product(range(3), repeat=5)):
            cab_alice = ab; break
    need(cab_alice is not None, "failed to locate Cabello 5x9 inside E57")
    cab_vs = sorted({v for b in list(cab_alice) + two_b for v in b})
    need(len(cab_vs) == 33, f"expected 33 Cabello rays, got {len(cab_vs)}")
    vmp = {v: i for i, v in enumerate(cab_vs)}
    cab_edges = [(vmp[u], vmp[v]) for u, v in e57_edges if u in vmp and v in vmp]
    cab_tris = sorted(tuple(sorted((vmp[a], vmp[b], vmp[c]))) for a, b, c in list(cab_alice) + two_b)
    need(len(cab_edges) == 78 and len(cab_tris) == 14, f"Cabello 5x9 size mismatch {len(cab_edges)}/{len(cab_tris)}")
    need(not _is_01_colorable(33, cab_edges, cab_tris), "Cabello 5x9 must be 01-uncolorable")
    d_cab = _check_graph_satisfies_sym_v2(33, cab_edges, cab_tris, 'ks_uncond_d')

    # 2. Exact Z[sqrt(2)] Peres-33 (a + b*sqrt(2))
    def z2_dot(u, v):
        r0 = sum(u[i][0]*v[i][0] + 2*u[i][1]*v[i][1] for i in range(3))
        r1 = sum(u[i][0]*v[i][1] + u[i][1]*v[i][0] for i in range(3))
        return (r0, r1)
    def z2_col(u, v):
        for i, j in ((1, 2), (2, 0), (0, 1)):
            c0 = (u[i][0]*v[j][0] + 2*u[i][1]*v[j][1]) - (u[j][0]*v[i][0] + 2*u[j][1]*v[i][1])
            c1 = (u[i][0]*v[j][1] + u[i][1]*v[j][0]) - (u[j][0]*v[i][1] + u[j][1]*v[i][0])
            if c0 != 0 or c1 != 0:
                return False
        return True
    p33_raw = []
    Z0, Z1, ZM, S2, SM = (0,0), (1,0), (-1,0), (0,1), (0,-1)
    for perm in set(itertools.permutations([Z1, Z0, Z0])): p33_raw.append(perm)
    for s in (Z1, ZM):
        for perm in set(itertools.permutations([Z1, s, Z0])): p33_raw.append(perm)
    for s in (S2, SM):
        for perm in set(itertools.permutations([Z0, Z1, s])): p33_raw.append(perm)
    for s1 in (Z1, ZM):
        for s2 in (S2, SM):
            for perm in set(itertools.permutations([Z1, s1, s2])): p33_raw.append(perm)
    p33 = []
    for v in p33_raw:
        if not any(z2_col(v, u) for u in p33):
            p33.append(v)
    need(len(p33) == 33, f"expected 33 Peres rays, got {len(p33)}")
    p33_edges = [(i, j) for i in range(33) for j in range(i + 1, 33) if z2_dot(p33[i], p33[j]) == (0, 0)]
    pe = set(p33_edges)
    p33_tris = [(i, j, k) for i in range(33) for j in range(i + 1, 33) if (i, j) in pe
                for k in range(j + 1, 33) if (i, k) in pe and (j, k) in pe]
    need(len(p33_edges) == 72 and len(p33_tris) == 16, f"Peres-33 mismatch {len(p33_edges)}/{len(p33_tris)}")
    need(not _is_01_colorable(33, p33_edges, p33_tris), "Peres-33 must be 01-uncolorable")
    d_p33 = _check_graph_satisfies_sym_v2(33, p33_edges, p33_tris, 'ks_uncond_d')

    # 3. Exact Z^3 Conway-Kochen-31 (31v/71e/17t complete-triple KS set)
    ck31 = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    for i in range(31):
        ax, ay, az = ck31[i]
        for j in range(i + 1, 31):
            bx, by, bz = ck31[j]
            need(ay*bz-az*by != 0 or az*bx-ax*bz != 0 or ax*by-ay*bx != 0, "CK31 collinear")
    ck_edges = [(i, j) for i in range(31) for j in range(i + 1, 31)
                if ck31[i][0]*ck31[j][0] + ck31[i][1]*ck31[j][1] + ck31[i][2]*ck31[j][2] == 0]
    ce = set(ck_edges)
    ck_tris = [(i, j, k) for i in range(31) for j in range(i + 1, 31) if (i, j) in ce
               for k in range(j + 1, 31) if (i, k) in ce and (j, k) in ce]
    need(len(ck_edges) == 71 and len(ck_tris) == 17, f"CK31 mismatch {len(ck_edges)}/{len(ck_tris)}")
    need(not _is_01_colorable(31, ck_edges, ck_tris), "CK31 must be 01-uncolorable")
    d_ck = _check_graph_satisfies_sym_v2(31, ck_edges, ck_tris, 'ks_uncond_d')

    if selftest:
        # Dropping 1 Cabello triangle makes it 01-colorable!
        need(_is_01_colorable(33, cab_edges, cab_tris[:-1]), "dropping Cabello tri should allow 01col")
        need(_is_01_colorable(31, ck_edges, ck_tris[:-1]), "dropping CK31 tri should allow 01col")
    return d_cab, d_p33, d_ck


# ==================== 7. Lazy lemma verifier & streaming `.lrat.gz` replay ====================

def verify_and_encode_lemma(lem, R, mode, emap, tmap, verified_cores):
    need_dict(lem, 'lemma')
    kind = need_str(lem.get('kind'), 'lemma.kind')
    def ev(a, b):
        return emap[(a, b)] if a < b else emap[(b, a)]
    def tv(a, b, c):
        if a > b: a, b = b, a
        if b > c: b, c = c, b
        if a > b: a, b = b, a
        return tmap[(a, b, c)]

    if kind == '4basis':
        b0 = need_list(lem.get('b0'), '4b.b0')
        b1 = need_list(lem.get('b1'), '4b.b1')
        b2 = need_list(lem.get('b2'), '4b.b2')
        b3 = need_list(lem.get('b3'), '4b.b3')
        need(len(b0) == 3 and len(b1) == 3 and len(b2) == 3 and len(b3) == 3, "4b basis len != 3")
        e0, e1, e2 = [need_int(x) for x in b0]
        u0, u1, e2b = [need_int(x) for x in b1]
        x, y, z = [need_int(x) for x in b2]
        xb, tv_v, wv = [need_int(x) for x in b3]
        need(e2 == e2b and x == xb, "4b shared vertices mismatch")
        all_v = [e0, e1, e2, u0, u1, x, y, z, tv_v, wv]
        need(all(0 <= v < R for v in all_v), "4b vertex OOB")
        need(len({e0, e1, e2, u0, u1}) == 5, "4b b0/b1 must share ONLY e2")
        need(len({x, y, z, tv_v, wv}) == 5, "4b b2/b3 must share ONLY x")
        need(not ({e0, e1, e2, u0, u1} & {x, y, z, tv_v, wv}), "4b {b0,b1} and {b2,b3} must be vertex-disjoint")
        lits = [-tv(e0, e1, e2), -tv(u0, u1, e2), -tv(x, y, z), -tv(x, tv_v, wv),
                -ev(z, e0), -ev(y, u0), -ev(tv_v, e1), -ev(wv, u1)]
        return '4basis', sorted(set(lits))

    elif kind == '01col':
        need(mode == 'ks_uncond_d', f"01col lemma forbidden in mode {mode!r}")
        f = need_list(lem.get('f'), '01col.f')
        need(len(f) == R, f"01col.f length != {R}")
        ones = []; zeros = []
        for i, bit in enumerate(f):
            b = need_int(bit, f'01col.f[{i}]')
            need(b == 0 or b == 1, f"01col bit must be 0/1, got {b}")
            if b == 1: ones.append(i)
            else: zeros.append(i)
        lits = [emap[(u, v)] for i, u in enumerate(ones) for v in ones[i + 1:]]
        for a, b, c in itertools.combinations(zeros, 3):
            lits.append(tmap[(a, b, c)])
        return '01col', sorted(set(lits))

    elif kind in ('core', 'dsos'):
        cid = need_str(lem.get('core_id'), 'core.core_id')
        need(cid in verified_cores, f"unverified core_id {cid!r}")
        cinfo = verified_cores[cid]
        need(cinfo['kind'] == kind, f"lemma kind {kind!r} != cert kind {cinfo['kind']!r} for {cid!r}")
        phi = need_list(lem.get('phi'), 'core.phi')
        need(len(phi) == cinfo['R'], f"phi len mismatch for {cid!r}")
        phi_i = [need_int(x, 'phi[i]') for x in phi]
        need(all(0 <= x < R for x in phi_i), f"phi OOB for {cid!r}")
        # Strict injectivity required (especially mandatory for `distinct_sos`!)
        need(len(set(phi_i)) == len(phi_i), f"non-injective phi for {cid!r}")
        lits = sorted({-ev(phi_i[a], phi_i[b]) for a, b in cinfo['edges']})
        return kind, lits

    else:
        raise CertError(f"unknown lemma kind {kind!r}")


def parse_and_validate_tree(tree, nvars, num_leaves):
    """Validate complete binary cube tree partitioning 0..num_leaves-1."""
    leaf_cubes = {}
    def walk(node, path, seen_vars):
        need_dict(node, 'tree_node')
        k = need_str(node.get('kind'), 'tree_node.kind')
        if k == 'leaf':
            lid = need_int(node.get('id'), 'leaf.id')
            need(0 <= lid < num_leaves and lid not in leaf_cubes, f"bad/dup leaf id {lid}")
            leaf_cubes[lid] = list(path)
        elif k == 'branch':
            lit = need_int(node.get('lit'), 'branch.lit')
            v = lit if lit > 0 else -lit
            need(1 <= v <= nvars, f"branch lit {lit} OOB (nvars={nvars})")
            need(v not in seen_vars, f"duplicate branch var {v} on path")
            sv2 = seen_vars | {v}
            walk(node.get('pos'), path + [lit], sv2)
            walk(node.get('neg'), path + [-lit], sv2)
        else:
            raise CertError(f"unknown tree node kind {k!r}")
    walk(tree, [], set())
    need(len(leaf_cubes) == num_leaves, f"tree leaves {len(leaf_cubes)} != num_leaves {num_leaves}")
    return leaf_cubes


def verify_streaming_lrat_stream(line_iter, verified_cores, expected_tag=None):
    """Verify a streaming `proj13_ray_lrat_v2` byte/text line iterator using flat-array trail BCP."""
    def next_line():
        for raw in line_iter:
            s = raw.decode('ascii') if isinstance(raw, (bytes, bytearray)) else raw
            need(s.endswith('\n'), "unterminated line in LRAT stream")
            return s[:-1]
        return None

    meta_line = next_line()
    need(meta_line is not None and meta_line.startswith('c META '), "missing c META header")
    meta = json.loads(meta_line[7:])
    need_dict(meta, 'META')
    need(meta.get('format') == 'proj13_ray_lrat_v2', f"bad format {meta.get('format')!r}")
    tag = need_str(meta.get('tag'), 'META.tag')
    if expected_tag is not None:
        need(tag == expected_tag, f"proof tag {tag!r} != filename {expected_tag!r}")
    mode = need_str(meta.get('mode'), 'META.mode')
    R = need_int(meta.get('R'), 'META.R')
    D = need_int(meta.get('D'), 'META.D')
    k_min = meta.get('k_min')
    if mode == 'ks_uncond_d':
        need(k_min is None, "ks_uncond_d requires k_min=null")
    elif mode == 'onb_pack_d':
        need_int(k_min, 'META.k_min')
    else:
        raise CertError(f"unknown mode {mode!r}")
    num_leaves = need_int(meta.get('num_leaves'), 'META.num_leaves')
    need(num_leaves >= 1, "num_leaves must be >= 1")

    tree_line = next_line()
    need(tree_line is not None and tree_line.startswith('c TREE '), "missing c TREE header")
    tree = json.loads(tree_line[7:])

    base_cls, nvars, emap, tmap = rebuild_cnf_v2(mode, R, D, k_min=k_min)
    leaf_cubes = parse_and_validate_tree(tree, nvars, num_leaves)
    base_tuples = [tuple(c) for c in base_cls]
    n_cnf = len(base_tuples)

    seen_leaves = set()
    tot_steps = 0
    tot_lems = 0
    tot_dels = 0
    lkinds = defaultdict(int)
    ref_cores = set()

    val = [0] * (nvars + 1)

    for _ in range(num_leaves):
        lh = next_line()
        need(lh is not None and lh.startswith('c LEAF '), "missing c LEAF line")
        rest = lh[7:]
        sp_pos = rest.find(' ')
        need(sp_pos > 0, "malformed c LEAF line")
        lid = parse_strict_int_tok(rest[:sp_pos], 'LEAF.id')
        need(lid in leaf_cubes and lid not in seen_leaves, f"unexpected/dup leaf id {lid}")
        seen_leaves.add(lid)
        lobj = json.loads(rest[sp_pos + 1:])
        need_dict(lobj, f'LEAF[{lid}]')
        cube = need_list(lobj.get('cube'), f'LEAF[{lid}].cube')
        cube_i = [need_int(x, 'cube_lit') for x in cube]
        need(cube_i == leaf_cubes[lid], f"LEAF[{lid}] cube {cube_i} != tree cube {leaf_cubes[lid]}")
        raw_lems = lobj.get('lemmas')
        need(raw_lems is not None, f"LEAF[{lid}].lemmas must not be None")
        need_list(raw_lems, f'LEAF[{lid}].lemmas')

        # 1-indexed flat clause array
        clauses = [None]
        clauses.extend(base_tuples)
        for clit in cube_i:
            clauses.append((clit,))
        for lm in raw_lems:
            lk, lcl = verify_and_encode_lemma(lm, R, mode, emap, tmap, verified_cores)
            lkinds[lk] += 1
            tot_lems += 1
            if lk in ('core', 'dsos'):
                ref_cores.add(lm['core_id'])
            clauses.append(tuple(lcl))

        next_cid = len(clauses)
        got_empty = False
        trail = []
        trail_append = trail.append
        c_append = clauses.append
        v_arr = val

        add_match = _LRAT_ADD_RE.match
        del_match = _LRAT_DEL_RE.match

        while True:
            ln = next_line()
            if ln is None:
                raise CertError(f"LEAF[{lid}]: unexpected EOF before c END_LEAF")
            if ln.startswith('c END_LEAF '):
                elid = parse_strict_int_tok(ln[11:], 'END_LEAF.id')
                need(elid == lid, f"END_LEAF {elid} != {lid}")
                break
            if ln.startswith('c'):
                raise CertError(f"LEAF[{lid}]: unexpected comment line {ln[:40]!r}")
            if ln.startswith('d '):
                if del_match(ln) is None:
                    raise CertError(f"LEAF[{lid}]: malformed delete line")
                nums = [int(x) for x in ln[2:-2].split(' ')]
                for dc in nums:
                    if dc < 1 or dc >= next_cid:
                        raise CertError(f"LEAF[{lid}]: del cid {dc} OOB")
                    if clauses[dc] is None:
                        raise CertError(f"LEAF[{lid}]: double/missing delete of cid {dc}")
                    clauses[dc] = None
                    tot_dels += 1
                continue

            if got_empty:
                raise CertError(f"LEAF[{lid}]: extra addition after empty clause")
            if add_match(ln) is None:
                raise CertError(f"LEAF[{lid}]: malformed LRAT add line")
            nums = [int(x) for x in ln.split(' ')]
            cid = nums[0]
            if cid != next_cid:
                raise CertError(f"LEAF[{lid}]: non-consecutive cid {cid} != {next_cid}")

            zpos = nums.index(0, 1)

            # Parse clause literals and assign their negations on trail
            lits = nums[1:zpos]
            for lit in lits:
                v = lit if lit > 0 else -lit
                if v < 1 or v > nvars:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    raise CertError(f"LEAF[{lid}] cid={cid}: lit {lit} OOB")
                ns = -1 if lit > 0 else 1
                cur = v_arr[v]
                if cur != 0:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    if cur == ns:
                        raise CertError(f"LEAF[{lid}] cid={cid}: duplicate lit {lit}")
                    raise CertError(f"LEAF[{lid}] cid={cid}: tautology on var {v}")
                v_arr[v] = ns
                trail_append(v)

            # Strict forward unit propagation over hints
            conflict = False
            for hid in nums[zpos + 1:-1]:
                if conflict:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    raise CertError(f"LEAF[{lid}] cid={cid}: trailing hint after conflict")
                if hid < 1 or hid >= next_cid:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    raise CertError(f"LEAF[{lid}] cid={cid}: hint {hid} OOB/forward")
                hcl = clauses[hid]
                if hcl is None:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    raise CertError(f"LEAF[{lid}] cid={cid}: hint {hid} was deleted")
                unit_lit = 0
                sat = False
                for hl in hcl:
                    hv = hl if hl > 0 else -hl
                    hs = v_arr[hv]
                    if hs == 0:
                        if unit_lit != 0:
                            for tv in trail:
                                v_arr[tv] = 0
                            trail.clear()
                            raise CertError(f"LEAF[{lid}] cid={cid}: hint {hid} not unit (>=2 unassigned)")
                        unit_lit = hl
                    elif (hs == 1 and hl > 0) or (hs == -1 and hl < 0):
                        sat = True
                        break
                if sat:
                    for tv in trail:
                        v_arr[tv] = 0
                    trail.clear()
                    raise CertError(f"LEAF[{lid}] cid={cid}: hint {hid} already satisfied")
                if unit_lit == 0:
                    conflict = True
                else:
                    uv = unit_lit if unit_lit > 0 else -unit_lit
                    v_arr[uv] = 1 if unit_lit > 0 else -1
                    trail_append(uv)

            for tv in trail:
                v_arr[tv] = 0
            trail.clear()
            if not conflict:
                raise CertError(f"LEAF[{lid}] cid={cid}: hints did not reach conflict")

            c_append(tuple(lits))
            next_cid += 1
            tot_steps += 1
            if not lits:
                got_empty = True

        need(got_empty, f"LEAF[{lid}]: did not derive empty clause []")

    extra = next_line()
    if extra is not None:
        raise CertError(f"unexpected trailing data after final leaf: {extra[:40]!r}")
    need(len(seen_leaves) == num_leaves, "missing leaf(s)")
    return {
        'tag': tag, 'mode': mode, 'R': R, 'D': D, 'k_min': k_min,
        'leaves': num_leaves, 'lrat_steps': tot_steps, 'dels': tot_dels,
        'lemmas': tot_lems, 'lemma_kinds': dict(sorted(lkinds.items())),
        'ref_cores': sorted(ref_cores), 'n_cnf': n_cnf,
    }


def verify_lrat_file(path, verified_cores):
    p = Path(path)
    exp_tag = p.name[:-len('.lrat.gz')] if p.name.endswith('.lrat.gz') else p.stem
    with gzip.open(p, 'rb') as gz:
        return verify_streaming_lrat_stream(gz, verified_cores, expected_tag=exp_tag)


# ==================== 8. Hostile negative controls (`--selftest`) ====================

def expect_reject(fn, desc):
    try:
        fn()
    except CertError:
        return
    except Exception as ex:
        raise AssertionError(f"Negative control {desc!r} raised {type(ex).__name__} instead of CertError: {ex}")
    raise AssertionError(f"Negative control {desc!r} was NOT rejected!")


def run_negative_controls(sample_dsos, sample_pure_r5, sample_witnesses, sample_lrat_bytes, verified_cores):
    cnt = 0
    # A. 4-basis SOS sign flip
    expect_reject(lambda: verify_4basis_sos_lemma(mutate_sign=True), "4basis SOS sign flip"); cnt += 1

    # B. Bareiss integer SPD controls
    expect_reject(lambda: verify_int_spd_bareiss(2, [1, 1, 1], 's2'), "Bareiss 2x2 det=0"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(2, [1, 2, 1], 'i2'), "Bareiss 2x2 det<0"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(3, [2, 1, 0, 1, 1, 1], 'b3'), "Bareiss 3x3 det<=0"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(True, [1], 'bool'), "Bareiss bool size"); cnt += 1
    expect_reject(lambda: verify_int_spd_bareiss(1, [True], 'boolv'), "Bareiss bool entry"); cnt += 1

    # C. Pure dual cert controls — INCLUDING explicit Z_M: None (Round 5 audit minor note #3)!
    if sample_pure_r5 is None:
        # Minimal synthetic test dict for explicit Z_M: None & field rejection
        base_p = {'method': 'M_sdp', 'R': 3, 'edges': [[0, 1], [0, 2], [1, 2]], 'mu': []}
    else:
        base_p = sample_pure_r5
    m = copy.deepcopy(base_p); m['Z_M'] = None
    expect_reject(lambda: verify_core_cert(m), "pure cert explicit Z_M=None"); cnt += 1
    m = copy.deepcopy(base_p); m['Z_u'] = None
    expect_reject(lambda: verify_core_cert(m), "pure cert explicit Z_u=None"); cnt += 1
    m = copy.deepcopy(base_p); m['mu'] = None
    expect_reject(lambda: verify_core_cert(m), "pure cert explicit mu=None"); cnt += 1
    m = copy.deepcopy(base_p); m['nu'] = None
    expect_reject(lambda: verify_core_cert(m), "pure cert explicit nu=None"); cnt += 1
    m = copy.deepcopy(base_p); m['alpha'] = None
    expect_reject(lambda: verify_core_cert(m), "pure cert explicit alpha=None"); cnt += 1
    m = copy.deepcopy(base_p); m['method'] = 'M_lp'; m['Z_M'] = [1, 0, 1, 0, 0, 1]
    expect_reject(lambda: verify_core_cert(m), "M_lp with Z_M"); cnt += 1
    m = copy.deepcopy(base_p); m['method'] = 'forged_method'
    expect_reject(lambda: verify_core_cert(m), "unknown cert method"); cnt += 1
    m = copy.deepcopy(base_p); m['mu'] = [[0, 1, 2, -1]]
    expect_reject(lambda: verify_core_cert(m), "negative mu"); cnt += 1
    m = copy.deepcopy(base_p); m['nu'] = [[0, 1, 0, 2, -1]]
    expect_reject(lambda: verify_core_cert(m), "negative nu"); cnt += 1
    m = copy.deepcopy(base_p); m['beta'] = [[0, 0, 1, 1]]; m['tris'] = [[0, 1, 2]]
    expect_reject(lambda: verify_core_cert(m), "M_sdp with beta"); cnt += 1
    m = copy.deepcopy(base_p); m['Z_q'] = [{'edge': [0, 1], 'S': [2], 'upper': [1]}]
    expect_reject(lambda: verify_core_cert(m), "M_sdp with Z_q"); cnt += 1
    m = copy.deepcopy(base_p); m['R'] = True
    expect_reject(lambda: verify_core_cert(m), "bool R"); cnt += 1

    # D. `distinct_sos` hostile negative controls (18 controls!)
    if sample_dsos is not None:
        m = copy.deepcopy(sample_dsos); m['edges'] = m['edges'][1:]
        expect_reject(lambda: verify_core_cert(m), "dsos drop edge 0"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['edges'] = m['edges'][:-1]
        expect_reject(lambda: verify_core_cert(m), "dsos drop last edge"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['edges'].append(m['edges'][0])
        expect_reject(lambda: verify_core_cert(m), "dsos dup edge"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['base_tri'][2] = m['base_tri'][0]
        expect_reject(lambda: verify_core_cert(m), "dsos bad base_tri dup"); cnt += 1
        # Two real_pos seeds on SAME axis pair {1, 2} (invalid phase gauge!)
        m = copy.deepcopy(sample_dsos)
        s0 = m['seeds'][0]
        m['seeds'][1] = {'v': m['seeds'][1]['v'], 'perp_axis': s0['perp_axis'],
                         'one_axis': s0['one_axis'], 'param_axis': s0['param_axis'],
                         'kind': 'real_pos', 're_var': m['seeds'][1]['re_var']}
        expect_reject(lambda: verify_core_cert(m), "dsos duplicate gauge axis pair"); cnt += 1
        # Three real_pos seeds forming 3-cycle {0,1},{1,2},{0,2} on axes!
        m = copy.deepcopy(sample_dsos)
        m['R'] += 1; nv_new = m['R'] - 1; m['edges'].append([min(m['base_tri'][1], nv_new), max(m['base_tri'][1], nv_new)])
        m['vars'].append('r3')
        m['seeds'].append({'v': nv_new, 'perp_axis': 1, 'one_axis': 0, 'param_axis': 2, 'kind': 'real_pos', 're_var': len(m['vars'])-1})
        expect_reject(lambda: verify_core_cert(m), "dsos 3-cycle phase gauge"); cnt += 1
        # Seed unknown kind
        m = copy.deepcopy(sample_dsos); m['seeds'][0]['kind'] = 'magic'
        expect_reject(lambda: verify_core_cert(m), "dsos unknown seed kind"); cnt += 1
        # Seed real_pos with im_var
        m = copy.deepcopy(sample_dsos); m['seeds'][0]['im_var'] = 1
        expect_reject(lambda: verify_core_cert(m), "dsos real_pos with im_var"); cnt += 1
        # Unused variable
        m = copy.deepcopy(sample_dsos); m['vars'].append('extra')
        expect_reject(lambda: verify_core_cert(m), "dsos unused var"); cnt += 1
        # cross_step u1 == u2 (collinear!)
        m = copy.deepcopy(sample_dsos); m['cross_steps'][0]['u2'] = m['cross_steps'][0]['u1']
        expect_reject(lambda: verify_core_cert(m), "dsos cross u1==u2"); cnt += 1
        # cross_steps = None
        m = copy.deepcopy(sample_dsos); m['cross_steps'] = None
        expect_reject(lambda: verify_core_cert(m), "dsos cross_steps=None"); cnt += 1
        # Tampered multiplier coeff
        m = copy.deepcopy(sample_dsos); m['multipliers'][0]['re'][0][1] += 1
        expect_reject(lambda: verify_core_cert(m), "dsos tampered multiplier"); cnt += 1
        # Tampered rhs_pos_poly negative coeff
        m = copy.deepcopy(sample_dsos); m['rhs_pos_poly'][0][1] = -abs(m['rhs_pos_poly'][0][1])
        expect_reject(lambda: verify_core_cert(m), "dsos negative rhs coeff"); cnt += 1
        # rhs_pos_poly empty
        m = copy.deepcopy(sample_dsos); m['rhs_pos_poly'] = []
        expect_reject(lambda: verify_core_cert(m), "dsos empty rhs_pos_poly"); cnt += 1
        # rhs_pos_poly zero coeff term
        m = copy.deepcopy(sample_dsos); m['rhs_pos_poly'][0][1] = 0
        expect_reject(lambda: verify_core_cert(m), "dsos zero rhs coeff"); cnt += 1
        # rhs_pos_poly bool coeff
        m = copy.deepcopy(sample_dsos); m['rhs_pos_poly'][0][1] = True
        expect_reject(lambda: verify_core_cert(m), "dsos bool rhs coeff"); cnt += 1
        # rhs_sos = None and negative rhs_sos coeff
        m = copy.deepcopy(sample_dsos); m['rhs_sos'] = None
        expect_reject(lambda: verify_core_cert(m), "dsos rhs_sos=None"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['rhs_sos'] = [[-1, [[[0]*len(m['vars']), 1]]]]
        expect_reject(lambda: verify_core_cert(m), "dsos rhs_sos neg coeff"); cnt += 1
        # rhs_guard_factors invalid pos_int=0 and unknown kind and None
        m = copy.deepcopy(sample_dsos); m['rhs_guard_factors'] = None
        expect_reject(lambda: verify_core_cert(m), "dsos rhs_guard=None"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['rhs_guard_factors'] = [{'kind': 'pos_int', 'val': 0}]
        expect_reject(lambda: verify_core_cert(m), "dsos guard pos_int=0"); cnt += 1
        m = copy.deepcopy(sample_dsos); m['rhs_guard_factors'] = [{'kind': 'forged'}]
        expect_reject(lambda: verify_core_cert(m), "dsos guard unknown kind"); cnt += 1
        # Odd exponent on non-pos_var rejected by is_strict_pos_poly!
        need(not is_strict_pos_poly({(0, 1): 1, (0, 0): 1}, {0}, 2), "odd non-pos var check")
        need(not is_strict_pos_poly({(0, 2): 1}, {0}, 2), "no pure-pos term check")
        # Tampered cross_step quot if any div_factors present
        for idx_c, cs in enumerate(sample_dsos.get('cross_steps', [])):
            if cs.get('div_factors'):
                m = copy.deepcopy(sample_dsos)
                for cc in range(3):
                    if m['cross_steps'][idx_c]['quot'][cc][0]:
                        m['cross_steps'][idx_c]['quot'][cc][0][0][1] += 1
                        break
                expect_reject(lambda: verify_core_cert(m), "dsos tampered cross quot"); cnt += 1
                break

    # E. Exact algebraic ONB witness negative controls (Z and Z[q]/(minpoly))
    w_z = next((w for w in sample_witnesses if w.get('ring') == 'Z'), None)
    w_q = next((w for w in sample_witnesses if w.get('ring', '').startswith('Z[q]/')), None)
    if w_z is not None:
        m = copy.deepcopy(w_z); m['vecs_Z'][0] = [0, 0, 0]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness zero vec"); cnt += 1
        m = copy.deepcopy(w_z); m['vecs_Z'][0] = [True, 0, 0]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness bool coord"); cnt += 1
        m = copy.deepcopy(w_z); m['vecs_Z'][1] = [2*x for x in m['vecs_Z'][0]]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness collinear"); cnt += 1
        m = copy.deepcopy(w_z); m['vecs_Z'][0][1] += 1
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness non-orth"); cnt += 1
        m = copy.deepcopy(w_z); m['tris'][1] = list(reversed(m['tris'][0]))
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness dup tri"); cnt += 1
        m = copy.deepcopy(w_z); m['vecs_Z'] = None
        expect_reject(lambda: verify_exact_onb_witness(m), "Z witness vecs_Z=None"); cnt += 1
        m = copy.deepcopy(w_z); m['ring'] = 'C_approx'
        expect_reject(lambda: verify_exact_onb_witness(m), "witness bad ring"); cnt += 1
    if w_q is not None:
        m = copy.deepcopy(w_q); m['minpoly_asc'][-1] = 2
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness non-monic"); cnt += 1
        m = copy.deepcopy(w_q); m['root_bracket'] = [[1, 1], [2, 1]]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness bad IVT bracket"); cnt += 1
        m = copy.deepcopy(w_q); m['root_bracket'] = [[1, 1], [0, 1]]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness lo>=hi"); cnt += 1
        m = copy.deepcopy(w_q); m['vecs_poly'][3][2][0] += 1
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness non-orth"); cnt += 1
        m = copy.deepcopy(w_q); m['vecs_poly'][1] = copy.deepcopy(m['vecs_poly'][0])
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness collinear"); cnt += 1
        m = copy.deepcopy(w_q); m['vecs_poly'][0] = [[0]*6, [0]*6, [0]*6]
        expect_reject(lambda: verify_exact_onb_witness(m), "Z[q] witness zero vec"); cnt += 1
        # Reducible minpoly (q^2 - 1)(q) sharing factor with cross product -> gcd != 1!
        bad_red = {
            'tag': 'red', 'k': 1, 'R': 3, 'ring': 'Z[q]/(q^2-1)',
            'minpoly_asc': [-1, 0, 1], 'root_bracket': [[0, 1], [2, 1]],
            'tris': [[0, 1, 2]],
            'vecs_poly': [[[-1, 1], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]],
        }
        expect_reject(lambda: verify_exact_onb_witness(bad_red), "Z[q] witness non-unit zero at root"); cnt += 1

    # F. Token parser & streaming `.lrat.gz` controls (20+ controls!)
    for bad_t in ('', '+1', '01', '-0', '1.0', 'abc'):
        expect_reject(lambda bt=bad_t: parse_strict_int_tok(bt), f"bad int tok {bad_t!r}"); cnt += 1

    if sample_lrat_bytes is not None:
        raw_lines = sample_lrat_bytes.decode('ascii').splitlines(keepends=True)
        def run_lines(ls, exp_tag=None):
            return verify_streaming_lrat_stream(iter(ls), verified_cores, expected_tag=exp_tag)
        # Check positive first
        info0 = run_lines(raw_lines)
        # 1. Forged tag mismatch
        expect_reject(lambda: run_lines(raw_lines, exp_tag='forged_tag'), "lrat tag mismatch"); cnt += 1
        # 2. Bad format
        ls = list(raw_lines); ls[0] = ls[0].replace('proj13_ray_lrat_v2', 'proj13_v0')
        expect_reject(lambda: run_lines(ls), "lrat bad format"); cnt += 1
        # 3. Missing final empty clause (skip any trailing deletion `d ... 0` lines)
        lf_idx = next(i for i, s in enumerate(raw_lines) if s.startswith('c LEAF '))
        end_idx = next(i for i, s in enumerate(raw_lines) if s.startswith('c END_LEAF '))
        empty_idx = max(i for i in range(lf_idx + 1, end_idx) if not raw_lines[i].startswith('d '))
        ls = list(raw_lines); del ls[empty_idx]
        expect_reject(lambda: run_lines(ls), "lrat drop final []"); cnt += 1
        # 4. Trailing garbage line
        ls = list(raw_lines) + ['c extra\n']
        expect_reject(lambda: run_lines(ls), "lrat trailing garbage"); cnt += 1
        # 5. Unterminated line
        ls = list(raw_lines); ls[-1] = ls[-1].rstrip('\n')
        expect_reject(lambda: run_lines(ls), "lrat unterminated line"); cnt += 1
        # 6. lemmas = None
        ls = list(raw_lines); ls[lf_idx] = ls[lf_idx].replace('"lemmas":[', '"lemmas":null,"x":[')
        expect_reject(lambda: run_lines(ls), "lrat lemmas=None"); cnt += 1
        # 7. Cube mismatch
        ls = list(raw_lines); ls[lf_idx] = ls[lf_idx].replace('"cube":[]', '"cube":[1]') if '"cube":[]' in ls[lf_idx] else ls[lf_idx].replace('"cube":[', '"cube":[99999,')
        expect_reject(lambda: run_lines(ls), "lrat cube mismatch"); cnt += 1
        # 8. Non-consecutive cid
        add_idx = next(i for i in range(lf_idx + 1, end_idx) if not raw_lines[i].startswith('d '))
        toks = raw_lines[add_idx].rstrip('\n').split(' ')
        ls = list(raw_lines); toks_b = list(toks); toks_b[0] = str(int(toks[0]) + 1)
        ls[add_idx] = ' '.join(toks_b) + '\n'
        expect_reject(lambda: run_lines(ls), "lrat non-consecutive cid"); cnt += 1
        # 9. Self/forward hint
        ls = list(raw_lines); toks_b = list(toks); toks_b[-2] = toks[0]
        ls[add_idx] = ' '.join(toks_b) + '\n'
        expect_reject(lambda: run_lines(ls), "lrat self hint"); cnt += 1
        # 10. Tautology clause
        ls = list(raw_lines); ls[add_idx] = f"{toks[0]} 1 -1 0 1 0\n"
        expect_reject(lambda: run_lines(ls), "lrat tautology"); cnt += 1
        # 11. Duplicate literal in clause
        ls = list(raw_lines); ls[add_idx] = f"{toks[0]} 1 1 0 1 0\n"
        expect_reject(lambda: run_lines(ls), "lrat dup lit"); cnt += 1
        # 12. Out-of-order / empty hints
        ls = list(raw_lines); ls[add_idx] = f"{toks[0]} 0 0\n"
        expect_reject(lambda: run_lines(ls), "lrat empty hints"); cnt += 1
        # 13. Use deleted clause as hint!
        ls = list(raw_lines); ls.insert(add_idx, f"d {toks[-2]} 0\n")
        expect_reject(lambda: run_lines(ls), "lrat hint on deleted cid"); cnt += 1
        # 14. Double delete!
        ls = list(raw_lines); ls.insert(add_idx, "d 1 1 0\n")
        expect_reject(lambda: run_lines(ls), "lrat double delete"); cnt += 1
        # 15. Truncated hints (missing final conflict hint) + reversed non-commutative hint order
        multi_idx = next((i for i in range(lf_idx + 1, end_idx)
                          if not raw_lines[i].startswith('d ') and
                          len(raw_lines[i].rstrip('\n').split(' ')) - raw_lines[i].rstrip('\n').split(' ').index('0', 1) >= 4), None)
        if multi_idx is not None:
            mt = raw_lines[multi_idx].rstrip('\n').split(' ')
            zp = mt.index('0', 1)
            # Dropping final conflict hint must fail to reach conflict
            mt_drop = mt[:zp + 1] + mt[zp + 1:-2] + ['0']
            ls = list(raw_lines); ls[multi_idx] = ' '.join(mt_drop) + '\n'
            expect_reject(lambda: run_lines(ls), "lrat drop final hint"); cnt += 1
        # Find a >= 4-hint chain (strictly non-commutative forward unit propagation) and reverse hints
        chain_idx = next((i for i in range(lf_idx + 1, end_idx)
                          if not raw_lines[i].startswith('d ') and
                          len(raw_lines[i].rstrip('\n').split(' ')) - raw_lines[i].rstrip('\n').split(' ').index('0', 1) >= 6), None)
        if chain_idx is not None:
            mt = raw_lines[chain_idx].rstrip('\n').split(' ')
            zp = mt.index('0', 1)
            mt_rev = mt[:zp + 1] + list(reversed(mt[zp + 1:-1])) + ['0']
            ls = list(raw_lines); ls[chain_idx] = ' '.join(mt_rev) + '\n'
            expect_reject(lambda: run_lines(ls), "lrat reversed hint order"); cnt += 1
        # 16. END_LEAF id mismatch
        ls = list(raw_lines); ls[end_idx] = 'c END_LEAF 999\n'
        expect_reject(lambda: run_lines(ls), "lrat END_LEAF mismatch"); cnt += 1
        # 17. Lemma verifier controls
        R0 = info0['R']
        _, _, em0, tm0 = rebuild_cnf_v2(info0['mode'], R0, info0['D'], k_min=info0['k_min'])
        expect_reject(lambda: verify_and_encode_lemma({'kind': '01col', 'f': [0]*R0}, R0, 'onb_pack_d', em0, tm0, verified_cores),
                      "01col in onb_pack_d"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma({'kind': '01col', 'f': [2]+[0]*(R0-1)}, R0, 'ks_uncond_d', em0, tm0, verified_cores),
                      "01col bit=2"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma({'kind': '4basis', 'b0': [0,1,2], 'b1': [1,3,2], 'b2': [4,5,6], 'b3': [4,7,8]},
                                                      max(R0, 9), 'ks_uncond_d', em0, tm0, verified_cores),
                      "4basis overlapping b0/b1"); cnt += 1
        expect_reject(lambda: verify_and_encode_lemma({'kind': 'dsos', 'core_id': 'no_such', 'phi': [0, 1]},
                                                      R0, 'onb_pack_d', em0, tm0, verified_cores),
                      "dsos unknown core_id"); cnt += 1
        if verified_cores:
            first_cid = next(iter(verified_cores))
            cinf = verified_cores[first_cid]
            bad_phi = [0, 0] + list(range(2, cinf['R']))
            expect_reject(lambda: verify_and_encode_lemma({'kind': cinf['kind'], 'core_id': first_cid, 'phi': bad_phi},
                                                          max(R0, cinf['R']), 'onb_pack_d', em0, tm0, verified_cores),
                          "non-injective phi in dsos/core lemma"); cnt += 1
            wrong_k = 'core' if cinf['kind'] == 'dsos' else 'dsos'
            good_phi = list(range(cinf['R']))
            expect_reject(lambda: verify_and_encode_lemma({'kind': wrong_k, 'core_id': first_cid, 'phi': good_phi},
                                                          max(R0, cinf['R']), 'onb_pack_d', em0, tm0, verified_cores),
                          "lemma kind vs cert kind mismatch"); cnt += 1

    return cnt


# ==================== 9. Main entry point ====================

def main():
    if not __debug__:
        raise SystemExit("ERROR: Run with assertions enabled (do NOT pass -O).")
    ap = argparse.ArgumentParser(description="Standalone stdlib exact verifier for Round 6 proj13.")
    ap.add_argument('proofs', nargs='*', help='Compact streaming `.lrat.gz` proof files')
    ap.add_argument('--certs-dir', default=str(HERE / 'certs'), help='Directory of core certificate JSONs')
    ap.add_argument('--witnesses', default=str(HERE / 'results' / 'exact_onb_witnesses_r6.json'),
                    help='JSON list of exact algebraic ONB packing witnesses')
    ap.add_argument('--selftest', action='store_true', help='Run hostile negative controls')
    args = ap.parse_args()

    t0 = time.time()
    n_mon = verify_4basis_sos_lemma()
    print(f"[PASS] Exact 4-basis 10-ray SOS identity over Z[i] ({n_mon} positive even monomials + guards).")

    m0, m1 = verify_5x8_shared_ray_necessity()
    print(f"[PASS] Exact 5x8 shared-ray necessity at |Phi_3> (R=|A u B*|): max0={m0}, max1={m1}, 65+7*25=240<243 => sum E(a,b)>=2.")

    rm = verify_reiman_distinct_onbs()
    print("[PASS] Exact Reiman C4-free LBs (assuming k pairwise distinct ONBs): "
          + ", ".join(f"k={k}=>R>={v}" for k, v in sorted(rm.items())) + ".")

    dcab, dp33, dck = verify_classic_ks_positive_controls(selftest=args.selftest)
    print(f"[PASS] Exact classic KS positive controls (01-uncolorable & sym_v2 `ks_uncond_d` CNF SAT): "
          f"E57/Cabello 5x9 (33v/78e/14t, D={dcab}), Peres-33 Z[sqrt(2)] (33v/72e/16t, D={dp33}), "
          f"Conway-Kochen-31 Z^3 (31v/71e/17t, D={dck}).")

    # Verify all core certs in --certs-dir
    verified_cores = {}
    sample_dsos = None
    sample_pure = None
    cdir = Path(args.certs_dir)
    need(cdir.is_dir(), f"certs-dir not found: {cdir}")
    for cp in sorted(cdir.glob('*.json')):
        tc = time.time()
        cert = json.loads(cp.read_text())
        info = verify_core_cert(cert)
        cid = cp.stem
        need(cert.get('label') == cid, f"core cert label {cert.get('label')!r} != filename {cid!r}")
        verified_cores[cid] = info
        if info['kind'] == 'dsos' and sample_dsos is None:
            sample_dsos = cert
        elif info['kind'] == 'core' and sample_pure is None:
            sample_pure = cert
        extra = (f"vars={info['n_vars']} cons={info['n_cons']} rhs_terms={info['n_terms']}"
                 if info['kind'] == 'dsos' else f"spd={info['spd_blocks']} rhs={info['rhs']}")
        print(f"[PASS] cert {cp.name:34s} {info['R']:2d}v/{info['n_edges']:2d}e {info['method']:12s} {extra} ({time.time()-tc:.3f}s)")

    # Verify exact algebraic ONB witnesses + canonical `onb_pack_d` CNF satisfaction!
    alg_ub = {}
    wlist = []
    if args.witnesses:
        wp = Path(args.witnesses)
        need(wp.is_file(), f"witnesses file not found: {wp}")
        wlist = json.loads(wp.read_text())
        need_list(wlist, 'witnesses')
        need(len(wlist) >= 1, "witnesses must be nonempty")
        for rec in wlist:
            wi = verify_exact_onb_witness(rec)
            w_edges = sorted({(min(a,b), max(a,b)) for tr in wi['tris'] for a,b in ((tr[0],tr[1]),(tr[0],tr[2]),(tr[1],tr[2]))})
            dw = _check_graph_satisfies_sym_v2(wi['R'], w_edges, wi['tris'], 'onb_pack_d')
            prev = alg_ub.get(wi['k'])
            if prev is None or wi['R'] < prev:
                alg_ub[wi['k']] = wi['R']
            print(f"[PASS] witness {wi['tag']:14s} k={wi['k']:2d} R={wi['R']:2d} ring={wi['ring']:17s} "
                  f"max|c|={wi['max_abs']:2d} sym_v2(D={dw}) OK")

    # Verify all compact streaming `.lrat.gz` proof files
    ks_d_closed = defaultdict(set)
    onb_d_closed = defaultdict(set)
    sample_lrat_bytes = None
    tot_steps = 0
    tot_lems = 0
    tot_bytes = 0
    for pstr in args.proofs:
        tp = time.time()
        p = Path(pstr)
        sz = p.stat().st_size
        tot_bytes += sz
        info = verify_lrat_file(p, verified_cores)
        tot_steps += info['lrat_steps']
        tot_lems += info['lemmas']
        if sample_lrat_bytes is None and sz < 200_000 and info['lrat_steps'] >= 10:
            with gzip.open(p, 'rb') as gz:
                sample_lrat_bytes = gz.read()
        if info['mode'] == 'ks_uncond_d':
            ks_d_closed[info['R']].add(info['D'])
        elif info['mode'] == 'onb_pack_d':
            onb_d_closed[(info['k_min'], info['R'])].add(info['D'])
        print(f"[PASS] lrat {p.name:30s} {info['mode']:11s} R={info['R']:2d} D={info['D']} "
              f"k={str(info['k_min']):4s} lf={info['leaves']:2d} steps={info['lrat_steps']:7d} "
              f"lems={info['lemmas']:4d} {info['lemma_kinds']} ({time.time()-tp:.3f}s)")

    if args.proofs:
        print(f"[SUMMARY] Verified {len(args.proofs)} .lrat.gz proof(s): {tot_steps:,} LRAT steps, "
              f"{tot_lems:,} kept exact lemmas, {tot_bytes:,} bytes ({tot_bytes/1048576:.2f} MiB).")

    # D-partition completeness checks for `ks_uncond_d`
    ks_complete = []
    for R, ds in sorted(ks_d_closed.items()):
        req = {D for D in range(1, (R - 1) // 4 + 1) if (D >= 2 or R % 3 == 0)}
        if req <= ds:
            ks_complete.append(R)
            print(f"[THEOREM] ks_uncond R={R} COMPLETELY CLOSED across all valid D={sorted(req)} "
                  f"(D=1 {'included' if 1 in req else 'empty: 3 does not divide R'}; D>{(R-1)//4} empty: 4D+1>R).")
        else:
            print(f"[PARTIAL] ks_uncond R={R}: verified D={sorted(ds)}, remaining D={sorted(req - ds)}.")

    # D-partition completeness checks for `onb_pack_d`
    onb_lb = {}
    for (k, R), ds in sorted(onb_d_closed.items()):
        d_lo = (3 * k + R - 1) // R
        d_hi = (R - 1) // 2
        req = set(range(d_lo, d_hi + 1))
        if req <= ds:
            onb_lb[k] = max(onb_lb.get(k, 0), R + 1)
            ub = alg_ub.get(k)
            tag_eq = f" => R_min({k}) = {R+1} TWO-SIDED EXACT!" if ub == R + 1 else f" => R_min({k}) >= {R+1}"
            print(f"[THEOREM] onb_pack (k={k}, R={R}) COMPLETELY CLOSED across all D={d_lo}..{d_hi}{tag_eq}")
        else:
            print(f"[PARTIAL] onb_pack (k={k}, R={R}): verified D={sorted(ds)}, remaining D={sorted(req - ds)}.")

    if args.selftest:
        # Also test sample_lrat_bytes fallback if all files were >200KB
        if sample_lrat_bytes is None and args.proofs:
            smallest_p = min((Path(x) for x in args.proofs), key=lambda x: x.stat().st_size)
            with gzip.open(smallest_p, 'rb') as gz:
                sample_lrat_bytes = gz.read()
        neg_cnt = run_negative_controls(sample_dsos, sample_pure, wlist, sample_lrat_bytes, verified_cores)
        print(f"[PASS] All {neg_cnt} hostile negative controls rejected with CertError.")

    print(f"ALL ROUND 6 EXACT CHECKS PASSED in {time.time() - t0:.2f}s (stdlib Python {sys.version.split()[0]}).")


if __name__ == '__main__':
    main()
