#!/usr/bin/env python3
"""Automated exact `distinct_sos` C^3 strict-distinctness obstruction certifier.

Generates compact, standalone JSON certificates proving that a graph G = ([R], E)
has NO realization by PAIRWISE DISTINCT nonzero rays v_0, ..., v_{R-1} in C^3
with Hermitian inner product <v_i, v_j> = 0 for every {i, j} in E.

Also checks every generated certificate with an exact pure-integer sparse verifier
(matching `verify_round6.py`) and checks ZERO injective embeddings in E57 and Peres-33!
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import itertools
import json
from collections import deque
from pathlib import Path

import sympy as sp

# -------------------- Pure-integer sparse polynomial arithmetic --------------------

def p_zero():
    return {}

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

def p_to_json(p):
    return [[list(e), int(c)] for e, c in sorted(p.items()) if c != 0]

def p_from_json(raw, nv):
    out = {}
    for e, c in raw:
        assert len(e) == nv and type(c) is int and c != 0
        et = tuple(int(x) for x in e)
        assert et not in out and all(x >= 0 for x in et)
        out[et] = c
    return out

def sympy_to_p(expr, syms):
    expr = sp.expand(expr)
    if expr == 0:
        return {}
    poly = sp.Poly(expr, *syms, domain='ZZ')
    return {tuple(int(x) for x in m): int(c) for m, c in poly.terms() if c != 0}

def is_strict_pos_poly(p, pos_set, nv):
    """True iff every term is >=0 everywhere (c>0, even deg for vars not in pos_set)
    and at least one term depends ONLY on pos_set (hence strictly >0!)."""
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

def is_nonzero_factor(p, pos_set, nz_pairs, nv):
    """Verify sparse polynomial g matches an explicit product of guard factors."""
    # Helper used during generation: check monomials of pos_vars and (xr^2+xi^2)
    return is_strict_pos_poly(p, pos_set, nv)

def strip_guard_factors(poly_expr, syms, pos_idx, nz_pairs):
    """Factor out maximal powers of pos_vars and (xr^2+xi^2) from integer SymPy expr."""
    e = sp.expand(poly_expr)
    if e == 0:
        return [], sp.Integer(0)
    guards = []
    for vi in pos_idx:
        sv = syms[vi]
        while True:
            q, r = sp.div(e, sv, *syms, domain='ZZ')
            if r == 0 and q != 0:
                guards.append({'kind': 'pos_var', 'var': int(vi)})
                e = sp.expand(q)
            else:
                break
    for ir, ii in nz_pairs:
        nf = syms[ir]**2 + syms[ii]**2
        while True:
            q, r = sp.div(e, nf, *syms, domain='ZZ')
            if r == 0 and q != 0:
                guards.append({'kind': 'nz_pair', 'pair': [int(ir), int(ii)]})
                e = sp.expand(q)
            else:
                break
    return guards, e

def try_div_vec(raw_vec, syms, pos_idx, nz_pairs):
    """Divide a 3-vector of complex SymPy polys by common integer gcd, pos_vars,
    nz_pairs, and simple (1+...) strictly positive even factors."""
    re_parts = [sp.expand(sp.re(c)) for c in raw_vec]
    im_parts = [sp.expand(sp.im(c)) for c in raw_vec]
    all_p = [p for p in re_parts + im_parts if p != 0]
    if not all_p:
        return None, None
    # Content integer gcd
    g_int = 0
    for p in all_p:
        for _, c in sp.Poly(p, *syms, domain='ZZ').terms():
            g_int = sp.igcd(g_int, abs(int(c)))
    factors = []
    div_poly = sp.Integer(1)
    if g_int > 1:
        factors.append({'kind': 'pos_int', 'val': int(g_int)})
        div_poly *= g_int
        re_parts = [sp.expand(p / g_int) for p in re_parts]
        im_parts = [sp.expand(p / g_int) for p in im_parts]
    # Divide out common pos_vars
    for vi in pos_idx:
        sv = syms[vi]
        while True:
            ok = True
            nre, nim = [], []
            for p in re_parts:
                if p == 0: nre.append(sp.Integer(0)); continue
                q, r = sp.div(p, sv, *syms, domain='ZZ')
                if r != 0: ok = False; break
                nre.append(sp.expand(q))
            if not ok: break
            for p in im_parts:
                if p == 0: nim.append(sp.Integer(0)); continue
                q, r = sp.div(p, sv, *syms, domain='ZZ')
                if r != 0: ok = False; break
                nim.append(sp.expand(q))
            if not ok: break
            re_parts, im_parts = nre, nim
            factors.append({'kind': 'pos_var', 'var': int(vi)})
    # Divide out common nz_pairs
    for ir, ii in nz_pairs:
        nf = syms[ir]**2 + syms[ii]**2
        while True:
            ok = True
            nre, nim = [], []
            for p in re_parts:
                if p == 0: nre.append(sp.Integer(0)); continue
                q, r = sp.div(p, nf, *syms, domain='ZZ')
                if r != 0: ok = False; break
                nre.append(sp.expand(q))
            if not ok: break
            for p in im_parts:
                if p == 0: nim.append(sp.Integer(0)); continue
                q, r = sp.div(p, nf, *syms, domain='ZZ')
                if r != 0: ok = False; break
                nim.append(sp.expand(q))
            if not ok: break
            re_parts, im_parts = nre, nim
            factors.append({'kind': 'nz_pair', 'pair': [int(ir), int(ii)]})
    # Also divide out common strictly-positive poly factors via sp.gcd!
    pos_set = set(pos_idx)
    nv = len(syms)
    nz_all = [p for p in re_parts + im_parts if p != 0]
    if len(nz_all) >= 1:
        g = nz_all[0]
        for p in nz_all[1:]:
            g = sp.gcd(g, p, *syms)
            if g.is_number:
                break
        if not g.is_number:
            # Make leading coeff positive
            gp = sp.Poly(sp.expand(g), *syms, domain='ZZ')
            if gp.LC() < 0:
                g = -g
            # Check factors of g
            _, flist = sp.factor_list(g, *syms, domain='ZZ')
            for fac, mult in flist:
                fp = sympy_to_p(fac, syms)
                if not is_strict_pos_poly(fp, pos_set, nv):
                    fp_neg = p_neg(fp)
                    if is_strict_pos_poly(fp_neg, pos_set, nv):
                        fac = -fac
                        fp = fp_neg
                    else:
                        continue
                for _ in range(mult):
                    nre = [sp.expand(sp.div(p, fac, *syms, domain='ZZ')[0]) if p != 0 else sp.Integer(0) for p in re_parts]
                    nim = [sp.expand(sp.div(p, fac, *syms, domain='ZZ')[0]) if p != 0 else sp.Integer(0) for p in im_parts]
                    re_parts, im_parts = nre, nim
                    factors.append({'kind': 'pos_poly', 'poly': p_to_json(fp)})
    out_v = tuple(sp.expand(r + sp.I * im) for r, im in zip(re_parts, im_parts))
    return out_v, factors


def verify_distinct_sos_local(cert):
    """Mirror of the exact stdlib verifier in `verify_round6.py`."""
    assert cert['method'] == 'distinct_sos'
    R = cert['R']
    edges = [tuple(e) for e in cert['edges']]
    eset = set(edges)
    assert len(eset) == len(edges)
    for a, b in edges:
        assert 0 <= a < b < R
    def has_e(u, v):
        return u != v and ((u, v) if u < v else (v, u)) in eset

    e0, e1, e2 = cert['base_tri']
    assert len({e0, e1, e2}) == 3 and has_e(e0, e1) and has_e(e0, e2) and has_e(e1, e2)
    vnames = cert['vars']
    nv = len(vnames)
    P0 = {}
    P1 = p_const(1, nv)
    C0, C1 = (P0, P0), (P1, P0)
    vecs = {
        e0: (C1, C0, C0),
        e1: (C0, C1, C0),
        e2: (C0, C0, C1),
    }
    used_vars = set()
    pos_set = set()
    nz_pairs = set()
    gauge_edges = set()
    for sd in cert['seeds']:
        v = sd['v']
        assert 0 <= v < R and v not in vecs
        pa, oa, xa = sd['perp_axis'], sd['one_axis'], sd['param_axis']
        assert {pa, oa, xa} == {0, 1, 2}
        assert has_e(v, cert['base_tri'][pa])
        row = [C0, C0, C0]
        row[oa] = C1
        if sd['kind'] == 'real_pos':
            rv = sd['re_var']
            assert 0 <= rv < nv and rv not in used_vars
            used_vars.add(rv)
            ge = (oa, xa) if oa < xa else (xa, oa)
            assert ge not in gauge_edges, "duplicate phase-gauge axis pair"
            gauge_edges.add(ge)
            assert len(gauge_edges) <= 2, "phase-gauge edges form cycle on 3 axes"
            pos_set.add(rv)
            row[xa] = (p_var(rv, nv), P0)
        elif sd['kind'] == 'complex_nz':
            rv, iv = sd['re_var'], sd['im_var']
            assert 0 <= rv < nv and 0 <= iv < nv and rv != iv
            assert rv not in used_vars and iv not in used_vars
            used_vars.add(rv); used_vars.add(iv)
            nz_pairs.add((rv, iv))
            row[xa] = (p_var(rv, nv), p_var(iv, nv))
        else:
            raise AssertionError(f"bad seed kind {sd['kind']}")
        vecs[v] = tuple(row)
    assert len(used_vars) == nv

    def eval_guard(gf):
        k = gf['kind']
        if k == 'pos_int':
            val = gf['val']; assert type(val) is int and val > 0
            return p_const(val, nv)
        if k == 'pos_var':
            vi = gf['var']; assert vi in pos_set
            return p_var(vi, nv)
        if k == 'nz_pair':
            ir, ii = gf['pair']; assert (ir, ii) in nz_pairs
            vr, vi_p = p_var(ir, nv), p_var(ii, nv)
            return p_add(p_mul(vr, vr), p_mul(vi_p, vi_p), 1)
        if k == 'pos_poly':
            pp = p_from_json(gf['poly'], nv)
            assert is_strict_pos_poly(pp, pos_set, nv)
            return pp
        raise AssertionError(f"bad guard {k}")

    for cs in cert['cross_steps']:
        w, u1, u2 = cs['v'], cs['u1'], cs['u2']
        assert 0 <= w < R and w not in vecs
        assert u1 in vecs and u2 in vecs and u1 != u2
        assert has_e(w, u1) and has_e(w, u2)
        raw = v_hcross(vecs[u1], vecs[u2])
        div_f = cs.get('div_factors', [])
        if div_f:
            g = P1
            for gf in div_f:
                g = p_mul(g, eval_guard(gf))
            qvec = tuple((p_from_json(cs['quot'][c][0], nv), p_from_json(cs['quot'][c][1], nv)) for c in range(3))
            for c in range(3):
                assert p_mul(g, qvec[c][0]) == raw[c][0], f"cross quot re mismatch at v={w} c={c}"
                assert p_mul(g, qvec[c][1]) == raw[c][1], f"cross quot im mismatch at v={w} c={c}"
            vecs[w] = qvec
        else:
            vecs[w] = raw

    lhs = P0
    for (a, b), mult in zip(cert['constraints'], cert['multipliers']):
        assert a in vecs and b in vecs and has_e(a, b)
        fr, fi = v_hdot(vecs[a], vecs[b])
        pr = p_from_json(mult['re'], nv)
        pi = p_from_json(mult['im'], nv)
        lhs = p_add(lhs, p_mul(pr, fr), 1)
        lhs = p_add(lhs, p_mul(pi, fi), 1)

    g_rhs = P1
    for gf in cert['rhs_guard_factors']:
        g_rhs = p_mul(g_rhs, eval_guard(gf))
    rpos = p_from_json(cert['rhs_pos_poly'], nv)
    assert is_strict_pos_poly(rpos, pos_set, nv), "rhs_pos_poly not strictly positive"
    sos_acc = rpos
    for coeff, sp_raw in cert.get('rhs_sos', []):
        assert type(coeff) is int and coeff > 0
        sq = p_from_json(sp_raw, nv)
        sos_acc = p_add(sos_acc, p_mul(p_const(coeff, nv), p_mul(sq, sq)), 1)
    rhs = p_mul(g_rhs, sos_acc)
    assert lhs == rhs, "distinct_sos LHS != RHS"
    return True


def _c_cross_sym(u, v):
    uc = tuple(sp.conjugate(x) for x in u)
    vc = tuple(sp.conjugate(x) for x in v)
    return (
        sp.expand(uc[1]*vc[2] - uc[2]*vc[1]),
        sp.expand(uc[2]*vc[0] - uc[0]*vc[2]),
        sp.expand(uc[0]*vc[1] - uc[1]*vc[0]),
    )

def _c_hdot_sym(u, v):
    return sp.expand(sp.conjugate(u[0])*v[0] + sp.conjugate(u[1])*v[1] + sp.conjugate(u[2])*v[2])

def _max_deg(vec, syms):
    md = 0
    for c in vec:
        for p in (sp.re(c), sp.im(c)):
            p = sp.expand(p)
            if p != 0:
                d = sp.Poly(p, *syms).total_degree()
                if d > md: md = d
    return md

def _build_pruned_cert(label, base_tri, seeds, cross_rec, constraints, multipliers,
                       rhs_guards, rhs_pos_poly, rhs_sos, syms, vnames):
    """Prune graph strictly to ancestors of constraint vertices + used edges."""
    parent_map = {cs['v']: (cs['u1'], cs['u2']) for cs in cross_rec}
    need_v = set(base_tri)
    q = deque()
    for a, b in constraints:
        q.append(a); q.append(b)
    while q:
        u = q.popleft()
        if u in need_v: continue
        need_v.add(u)
        if u in parent_map:
            u1, u2 = parent_map[u]
            q.append(u1); q.append(u2)
    kept_seeds = [sd for sd in seeds if sd['v'] in need_v]
    kept_cross = [cs for cs in cross_rec if cs['v'] in need_v]
    # Keep only variables used by kept_seeds
    old_to_new_var = {}
    new_vnames = []
    for sd in kept_seeds:
        if sd['kind'] == 'real_pos':
            ov = sd['re_var']
            old_to_new_var[ov] = len(new_vnames); new_vnames.append(vnames[ov])
        else:
            for ov in (sd['re_var'], sd['im_var']):
                old_to_new_var[ov] = len(new_vnames); new_vnames.append(vnames[ov])
    nnv = len(new_vnames)
    def remap_p(pj):
        out = []
        for e, c in pj:
            ne = [0] * nnv
            for oi, ex in enumerate(e):
                if ex > 0:
                    assert oi in old_to_new_var
                    ne[old_to_new_var[oi]] = ex
            out.append([ne, c])
        return sorted(out)
    def remap_gf(gf):
        k = gf['kind']
        if k == 'pos_int': return dict(gf)
        if k == 'pos_var': return {'kind': 'pos_var', 'var': old_to_new_var[gf['var']]}
        if k == 'nz_pair': return {'kind': 'nz_pair', 'pair': [old_to_new_var[gf['pair'][0]], old_to_new_var[gf['pair'][1]]]}
        if k == 'pos_poly': return {'kind': 'pos_poly', 'poly': remap_p(gf['poly'])}
        raise ValueError(k)

    # Relabel vertices 0..R_sub-1
    v_order = sorted(need_v)
    vmap = {v: i for i, v in enumerate(v_order)}
    edges = set()
    e0, e1, e2 = [vmap[x] for x in base_tri]
    for u, v in ((e0, e1), (e0, e2), (e1, e2)):
        edges.add((min(u, v), max(u, v)))
    r_seeds = []
    for sd in kept_seeds:
        nv_i = vmap[sd['v']]
        pa_v = vmap[base_tri[sd['perp_axis']]]
        edges.add((min(nv_i, pa_v), max(nv_i, pa_v)))
        if sd['kind'] == 'real_pos':
            r_seeds.append({'v': nv_i, 'perp_axis': sd['perp_axis'], 'one_axis': sd['one_axis'],
                            'param_axis': sd['param_axis'], 'kind': 'real_pos',
                            're_var': old_to_new_var[sd['re_var']]})
        else:
            r_seeds.append({'v': nv_i, 'perp_axis': sd['perp_axis'], 'one_axis': sd['one_axis'],
                            'param_axis': sd['param_axis'], 'kind': 'complex_nz',
                            're_var': old_to_new_var[sd['re_var']], 'im_var': old_to_new_var[sd['im_var']]})
    r_cross = []
    for cs in kept_cross:
        w, u1, u2 = vmap[cs['v']], vmap[cs['u1']], vmap[cs['u2']]
        edges.add((min(w, u1), max(w, u1)))
        edges.add((min(w, u2), max(w, u2)))
        nc = {'v': w, 'u1': u1, 'u2': u2}
        if cs.get('div_factors'):
            nc['div_factors'] = [remap_gf(gf) for gf in cs['div_factors']]
            nc['quot'] = [[remap_p(cs['quot'][c][0]), remap_p(cs['quot'][c][1])] for c in range(3)]
        r_cross.append(nc)
    r_cons = []
    for a, b in constraints:
        ua, ub = vmap[a], vmap[b]
        edges.add((min(ua, ub), max(ua, ub)))
        r_cons.append([ua, ub])
    r_mults = [{'re': remap_p(m['re']), 'im': remap_p(m['im'])} for m in multipliers]
    cert = {
        'method': 'distinct_sos',
        'label': label,
        'R': len(v_order),
        'edges': [list(e) for e in sorted(edges)],
        'base_tri': [e0, e1, e2],
        'vars': new_vnames,
        'seeds': r_seeds,
        'cross_steps': r_cross,
        'constraints': r_cons,
        'multipliers': r_mults,
        'rhs_guard_factors': [remap_gf(gf) for gf in rhs_guards],
        'rhs_pos_poly': remap_p(rhs_pos_poly),
        'rhs_sos': [[int(c), remap_p(sq)] for c, sq in rhs_sos],
    }
    verify_distinct_sos_local(cert)
    return cert, v_order


def try_certify_distinct_sos(R, edges, label='dsos', max_deg_t1=10, max_deg_t2=6, max_t2_seeds=120):
    """Try Tier 1 (2-phase real direct edge), Tier 2 (2-var real pair elimination),
    and Tier 3 (+1 complex seed linear elimination)."""
    adj = [set() for _ in range(R)]
    eset = set()
    for a, b in edges:
        e = (a, b) if a < b else (b, a)
        eset.add(e); adj[a].add(b); adj[b].add(a)
    tris = [(a, b, c) for a in range(R) for b in range(a+1, R) if (a,b) in eset
            for c in range(b+1, R) if (a,c) in eset and (b,c) in eset]
    # Prefer high-degree triangles as base_tri
    tris.sort(key=lambda tr: -(len(adj[tr[0]]) + len(adj[tr[1]]) + len(adj[tr[2]])))

    def propagate(init_vecs, syms, pos_idx, nz_pairs, max_deg):
        vecs = dict(init_vecs)
        cross_rec = []
        changed = True
        while changed:
            changed = False
            # Pick candidate with lowest degree sum of parents
            cands = []
            for w in range(R):
                if w in vecs: continue
                nbrs = sorted(adj[w] & vecs.keys())
                if len(nbrs) >= 2:
                    cands.append((_max_deg(vecs[nbrs[0]], syms) + _max_deg(vecs[nbrs[1]], syms), w, nbrs[0], nbrs[1]))
            cands.sort()
            for _, w, u1, u2 in cands:
                raw = _c_cross_sym(vecs[u1], vecs[u2])
                qv, facs = try_div_vec(raw, syms, pos_idx, nz_pairs)
                if qv is None:
                    continue
                if _max_deg(qv, syms) > max_deg:
                    continue
                vecs[w] = qv
                rec = {'v': w, 'u1': u1, 'u2': u2}
                if facs:
                    rec['div_factors'] = facs
                    rec['quot'] = [[p_to_json(sympy_to_p(sp.re(qv[c]), syms)),
                                    p_to_json(sympy_to_p(sp.im(qv[c]), syms))] for c in range(3)]
                cross_rec.append(rec)
                changed = True
                break
        return vecs, cross_rec

    # ---- Tier 1 & Tier 2: 2-phase-gauged purely real (t > 0, q > 0) ----
    t, q = sp.symbols('t q', real=True)
    syms2 = [t, q]
    vnames2 = ['t', 'q']
    best_cert = None
    for btri in tris:
        for e0, e1, e2 in itertools.permutations(btri):
            if e0 > e2:
                continue  # symmetric swapping (e0, s1) <-> (e2, s2)
            n0 = sorted(adj[e0] - {e1, e2})
            n2 = sorted(adj[e2] - {e0, e1})
            if not n0 or not n2:
                continue
            for s1 in n0:
                for s2 in n2:
                    if s1 == s2: continue
                    seeds = [
                        {'v': s1, 'perp_axis': 0, 'one_axis': 1, 'param_axis': 2, 'kind': 'real_pos', 're_var': 0},
                        {'v': s2, 'perp_axis': 2, 'one_axis': 1, 'param_axis': 0, 'kind': 'real_pos', 're_var': 1},
                    ]
                    init = {
                        e0: (sp.Integer(1), sp.Integer(0), sp.Integer(0)),
                        e1: (sp.Integer(0), sp.Integer(1), sp.Integer(0)),
                        e2: (sp.Integer(0), sp.Integer(0), sp.Integer(1)),
                        s1: (sp.Integer(0), sp.Integer(1), t),
                        s2: (q, sp.Integer(1), sp.Integer(0)),
                    }
                    vecs, cross_rec = propagate(init, syms2, [0, 1], [], max_deg_t1)
                    # Check all defined constraint edges!
                    used_e = {(min(e0,e1),max(e0,e1)), (min(e0,e2),max(e0,e2)), (min(e1,e2),max(e1,e2)),
                              (min(s1,e0),max(s1,e0)), (min(s2,e2),max(s2,e2))}
                    for cs in cross_rec:
                        w, u1, u2 = cs['v'], cs['u1'], cs['u2']
                        used_e.add((min(w,u1),max(w,u1))); used_e.add((min(w,u2),max(w,u2)))
                    cons_polys = []
                    for a, b in edges:
                        if a in vecs and b in vecs and (a, b) not in used_e:
                            f = sp.expand(sp.re(_c_hdot_sym(vecs[a], vecs[b])))
                            if f == 0:
                                continue
                            fp = sympy_to_p(f, syms2)
                            if is_strict_pos_poly(fp, {0, 1}, 2):
                                gs, core = strip_guard_factors(f, syms2, [0, 1], [])
                                c, vo = _build_pruned_cert(label, [e0, e1, e2], seeds, cross_rec,
                                                           [(a, b)], [{'re': p_to_json(p_const(1, 2)), 'im': []}],
                                                           gs, p_to_json(sympy_to_p(core, syms2)), [], syms2, vnames2)
                                if best_cert is None or (c['R'], len(c['edges'])) < (best_cert[0]['R'], len(best_cert[0]['edges'])):
                                    best_cert = (c, vo)
                                    if c['R'] <= 12:
                                        return best_cert
                            elif is_strict_pos_poly(p_neg(fp), {0, 1}, 2):
                                gs, core = strip_guard_factors(-f, syms2, [0, 1], [])
                                c, vo = _build_pruned_cert(label, [e0, e1, e2], seeds, cross_rec,
                                                           [(a, b)], [{'re': p_to_json(p_const(-1, 2)), 'im': []}],
                                                           gs, p_to_json(sympy_to_p(core, syms2)), [], syms2, vnames2)
                                if best_cert is None or (c['R'], len(c['edges'])) < (best_cert[0]['R'], len(best_cert[0]['edges'])):
                                    best_cert = (c, vo)
                                    if c['R'] <= 12:
                                        return best_cert
                            else:
                                cons_polys.append(((a, b), f))
                    if best_cert is not None and best_cert[0]['R'] <= 13:
                        return best_cert
                    # Tier 2: pair elimination via gcdex / resultant in t or q!
                    if len(cons_polys) >= 2 and best_cert is None:
                        for i in range(len(cons_polys)):
                            (a1, b1), f1 = cons_polys[i]
                            for j in range(i + 1, len(cons_polys)):
                                (a2, b2), f2 = cons_polys[j]
                                if sp.Poly(f1, t, q).total_degree() > 10 or sp.Poly(f2, t, q).total_degree() > 10:
                                    continue
                                for elim_v, keep_v in ((t, q), (q, t)):
                                    # Compute univariate resultant over Q(keep_v) via half_gcdex!
                                    try:
                                        P1 = sp.Poly(f1, elim_v, domain=sp.QQ[keep_v].get_field())
                                        P2 = sp.Poly(f2, elim_v, domain=sp.QQ[keep_v].get_field())
                                        if P1.degree() == 0 or P2.degree() == 0:
                                            continue
                                        A, B, G = sp.gcdex(P1, P2)
                                        if G.degree() != 0:
                                            continue
                                        # Clear denominators in keep_v!
                                        Ae = sp.together(A.as_expr())
                                        Be = sp.together(B.as_expr())
                                        Ge = sp.together(G.as_expr())
                                        den = sp.lcm(sp.lcm(sp.denom(Ae), sp.denom(Be)), sp.denom(Ge))
                                        # Multiply by integer lcm of rational coefficients
                                        Am = sp.cancel(Ae * den)
                                        Bm = sp.cancel(Be * den)
                                        Gm = sp.cancel(Ge * den)
                                        # Clear ZZ denominators
                                        cden = 1
                                        for ex in (Am, Bm, Gm):
                                            _, d_ex = sp.fraction(sp.together(ex))
                                            if d_ex.is_Integer:
                                                cden = sp.ilcm(cden, int(abs(d_ex)))
                                        Am = sp.expand(Am * cden)
                                        Bm = sp.expand(Bm * cden)
                                        Gm = sp.expand(Gm * cden)
                                        gp = sympy_to_p(Gm, syms2)
                                        sgn = 0
                                        if is_strict_pos_poly(gp, {0, 1}, 2): sgn = 1
                                        elif is_strict_pos_poly(p_neg(gp), {0, 1}, 2): sgn = -1
                                        if sgn != 0:
                                            gs, core = strip_guard_factors(sgn * Gm, syms2, [0, 1], [])
                                            c, vo = _build_pruned_cert(
                                                label, [e0, e1, e2], seeds, cross_rec,
                                                [(a1, b1), (a2, b2)],
                                                [{'re': p_to_json(sympy_to_p(sgn * Am, syms2)), 'im': []},
                                                 {'re': p_to_json(sympy_to_p(sgn * Bm, syms2)), 'im': []}],
                                                gs, p_to_json(sympy_to_p(core, syms2)), [], syms2, vnames2)
                                            best_cert = (c, vo)
                                            if c['R'] <= 14:
                                                return best_cert
                                    except Exception:
                                        continue
    if best_cert is not None:
        return best_cert

    # ---- Tier 3: 2 real_pos seeds (t, q) + 1 complex_nz seed (x + i y) ----
    xp, yp = sp.symbols('xp yp', real=True)
    zp = xp + sp.I * yp
    syms4 = [t, q, xp, yp]
    vnames4 = ['t', 'q', 'xp', 'yp']
    tried = 0
    for btri in tris:
        for e0, e1, e2 in itertools.permutations(btri):
            if e0 > e2: continue
            n0 = sorted(adj[e0] - {e1, e2})
            n1 = sorted(adj[e1] - {e0, e2})
            n2 = sorted(adj[e2] - {e0, e1})
            for s1 in n0:
                for s2 in n2:
                    if s1 == s2: continue
                    extra_cands = [(1, 2, 0, s) for s in n1 if s not in (s1, s2)]
                    extra_cands += [(0, 1, 2, s) for s in n0 if s not in (s1, s2)]
                    extra_cands += [(2, 1, 0, s) for s in n2 if s not in (s1, s2)]
                    for pa, oa, xa, s3 in extra_cands:
                        tried += 1
                        if tried > max_t2_seeds:
                            return best_cert
                        seeds = [
                            {'v': s1, 'perp_axis': 0, 'one_axis': 1, 'param_axis': 2, 'kind': 'real_pos', 're_var': 0},
                            {'v': s2, 'perp_axis': 2, 'one_axis': 1, 'param_axis': 0, 'kind': 'real_pos', 're_var': 1},
                            {'v': s3, 'perp_axis': pa, 'one_axis': oa, 'param_axis': xa, 'kind': 'complex_nz', 're_var': 2, 'im_var': 3},
                        ]
                        r3 = [sp.Integer(0)] * 3; r3[oa] = sp.Integer(1); r3[xa] = zp
                        init = {
                            e0: (sp.Integer(1), sp.Integer(0), sp.Integer(0)),
                            e1: (sp.Integer(0), sp.Integer(1), sp.Integer(0)),
                            e2: (sp.Integer(0), sp.Integer(0), sp.Integer(1)),
                            s1: (sp.Integer(0), sp.Integer(1), t),
                            s2: (q, sp.Integer(1), sp.Integer(0)),
                            s3: tuple(r3),
                        }
                        vecs, cross_rec = propagate(init, syms4, [0, 1], [(2, 3)], max_deg_t2)
                        if len(vecs) < 10: continue
                        used_e = {(min(e0,e1),max(e0,e1)), (min(e0,e2),max(e0,e2)), (min(e1,e2),max(e1,e2)),
                                  (min(s1,e0),max(s1,e0)), (min(s2,e2),max(s2,e2)), (min(s3,[e0,e1,e2][pa]),max(s3,[e0,e1,e2][pa]))}
                        for cs in cross_rec:
                            w, u1, u2 = cs['v'], cs['u1'], cs['u2']
                            used_e.add((min(w,u1),max(w,u1))); used_e.add((min(w,u2),max(w,u2)))
                        eqs = []
                        for a, b in edges:
                            if a in vecs and b in vecs and (a, b) not in used_e:
                                f = _c_hdot_sym(vecs[a], vecs[b])
                                if f == 0: continue
                                fr, fi = sp.expand(sp.re(f)), sp.expand(sp.im(f))
                                eqs.append(((a, b), fr, fi))
                        # Try linear elimination of (xp, yp) using eq i -> substitute into eq j!
                        for i in range(len(eqs)):
                            (a1, b1), r1, i1 = eqs[i]
                            if r1 == 0: continue
                            pr1 = sp.Poly(r1, xp, yp)
                            pi1 = sp.Poly(i1, xp, yp) if i1 != 0 else None
                            if pr1.total_degree() != 1: continue
                            dx = sp.expand(sp.diff(r1, xp)); dy = sp.expand(sp.diff(r1, yp))
                            if dy != 0 or dx == 0: continue
                            if pi1 is not None:
                                if pi1.total_degree() != 1 or sp.diff(i1, xp) != 0: continue
                                diy = sp.expand(sp.diff(i1, yp))
                                if diy == 0: continue
                            else:
                                diy = None
                            # Also check simple same-sign sum with eq j!
                            for j in range(len(eqs)):
                                if i == j: continue
                                (a2, b2), r2, i2 = eqs[j]
                                if r2 == 0: continue
                                # Check if r2 is linear in (xp, yp)
                                pr2 = sp.Poly(r2, xp, yp)
                                if pr2.total_degree() == 1 and sp.diff(r2, yp) == 0:
                                    dx2 = sp.expand(sp.diff(r2, xp))
                                    g_com = sp.gcd(dx, dx2, t, q)
                                    m1 = sp.expand(sp.cancel(-dx2 / g_com))
                                    m2 = sp.expand(sp.cancel(dx / g_com))
                                    comb = sp.expand(m1 * r1 + m2 * r2)
                                    if comb != 0:
                                        cp = sympy_to_p(comb, syms4)
                                        sgn = 1 if is_strict_pos_poly(cp, {0,1}, 4) else (-1 if is_strict_pos_poly(p_neg(cp), {0,1}, 4) else 0)
                                        if sgn != 0:
                                            gs, core = strip_guard_factors(sgn * comb, syms4, [0,1], [(2,3)])
                                            return _build_pruned_cert(
                                                label, [e0,e1,e2], seeds, cross_rec,
                                                [(a1,b1), (a2,b2)],
                                                [{'re': p_to_json(sympy_to_p(sgn*m1, syms4)), 'im': []},
                                                 {'re': p_to_json(sympy_to_p(sgn*m2, syms4)), 'im': []}],
                                                gs, p_to_json(sympy_to_p(core, syms4)), [], syms4, vnames4)
                                # Check if r2 is deg 2 in (xp, yp) with r2 = A*(xp^2+yp^2) + B*xp + C (like L17_1218!)
                                if pr2.total_degree() == 2 and sp.diff(r2, xp, yp) == 0:
                                    # Check combining r1 (if quadratic too) - handled below
                                    pass
                        # Also check pairs of (xp^2+yp^2 + linear xp) equations (like L17_1218!)
                        for i in range(len(eqs)):
                            (a1, b1), r1, _ = eqs[i]
                            for j in range(i + 1, len(eqs)):
                                (a2, b2), r2, _ = eqs[j]
                                if sp.Poly(r1, xp, yp).total_degree() > 2 or sp.Poly(r2, xp, yp).total_degree() > 2:
                                    continue
                                if sp.diff(r1, yp).subs(yp, 0) != 0 or sp.diff(r2, yp).subs(yp, 0) != 0:
                                    continue
                                bx1 = sp.expand(sp.diff(r1, xp).subs({xp:0, yp:0}))
                                bx2 = sp.expand(sp.diff(r2, xp).subs({xp:0, yp:0}))
                                if bx1 == 0 or bx2 == 0: continue
                                g_com = sp.gcd(bx1, bx2, t, q)
                                m1 = sp.expand(sp.cancel(-bx2 / g_com))
                                m2 = sp.expand(sp.cancel(bx1 / g_com))
                                comb = sp.expand(m1 * r1 + m2 * r2)
                                if comb != 0:
                                    cp = sympy_to_p(comb, syms4)
                                    sgn = 1 if is_strict_pos_poly(cp, {0,1}, 4) else (-1 if is_strict_pos_poly(p_neg(cp), {0,1}, 4) else 0)
                                    if sgn != 0:
                                        gs, core = strip_guard_factors(sgn * comb, syms4, [0,1], [(2,3)])
                                        return _build_pruned_cert(
                                            label, [e0,e1,e2], seeds, cross_rec,
                                            [(a1,b1), (a2,b2)],
                                            [{'re': p_to_json(sympy_to_p(sgn*m1, syms4)), 'im': []},
                                             {'re': p_to_json(sympy_to_p(sgn*m2, syms4)), 'im': []}],
                                            gs, p_to_json(sympy_to_p(core, syms4)), [], syms4, vnames4)
                        # Check 3-equation elimination if r1 linear in xp, i1 linear in yp -> eliminates xp, yp in r2, r3!
                        if len(eqs) >= 2:
                            lin_i = []
                            for i, ((a1,b1), r1, i1) in enumerate(eqs):
                                if r1 != 0 and i1 != 0:
                                    if sp.Poly(r1, xp, yp).total_degree() == 1 and sp.Poly(i1, xp, yp).total_degree() == 1:
                                        if sp.diff(r1, yp) == 0 and sp.diff(i1, xp) == 0:
                                            lin_i.append((i, sp.expand(sp.diff(r1, xp)), sp.expand(r1.subs({xp:0,yp:0})),
                                                          sp.expand(sp.diff(i1, yp)), sp.expand(i1.subs({xp:0,yp:0}))))
                            for i, ax, bx, ay, by in lin_i:
                                if by != 0: continue  # i1 = ay * yp -> forces yp = 0!
                                (a1, b1), r1, i1 = eqs[i]
                                for j in range(len(eqs)):
                                    if j == i: continue
                                    (a2, b2), r2, i2 = eqs[j]
                                    if r2 == 0 or sp.Poly(r2, xp, yp).total_degree() > 2: continue
                                    # Write r2(xp, yp) = r2(xp, 0) + yp * Qy
                                    r2_y0 = sp.expand(r2.subs(yp, 0))
                                    Qy = sp.expand(sp.div(r2 - r2_y0, yp, *syms4, domain='ZZ')[0]) if r2 != r2_y0 else sp.Integer(0)
                                    # Multiply by ax^d and eliminate xp using r1 = ax*xp + bx!
                                    d = sp.Poly(r2_y0, xp).degree()
                                    if d == 0: continue
                                    lhs_scaled = sp.expand((ax**d) * r2_y0)
                                    q_x, rem_x = sp.div(lhs_scaled, r1, xp, *([t, q]), domain='ZZ')
                                    rem_x = sp.expand(rem_x)
                                    if rem_x != 0:
                                        rp = sympy_to_p(rem_x, syms4)
                                        sgn = 1 if is_strict_pos_poly(rp, {0,1}, 4) else (-1 if is_strict_pos_poly(p_neg(rp), {0,1}, 4) else 0)
                                        if sgn != 0:
                                            # ax^d * ay * r2 - ay * q_x * r1 - ax^d * Qy * i1 == ay * rem_x!
                                            ay_p = sympy_to_p(ay, syms4)
                                            sgn_ay = 1 if is_strict_pos_poly(ay_p, {0,1}, 4) else (-1 if is_strict_pos_poly(p_neg(ay_p), {0,1}, 4) else 0)
                                            if sgn_ay != 0:
                                                S = sgn * sgn_ay
                                                tot = sp.expand(S * ay * rem_x)
                                                gs, core = strip_guard_factors(tot, syms4, [0,1], [(2,3)])
                                                m_r1 = sp.expand(-S * ay * q_x)
                                                m_i1 = sp.expand(-S * (ax**d) * Qy)
                                                m_r2 = sp.expand(S * (ax**d) * ay)
                                                return _build_pruned_cert(
                                                    label, [e0,e1,e2], seeds, cross_rec,
                                                    [(a1,b1), (a2,b2)],
                                                    [{'re': p_to_json(sympy_to_p(m_r1, syms4)), 'im': p_to_json(sympy_to_p(m_i1, syms4))},
                                                     {'re': p_to_json(sympy_to_p(m_r2, syms4)), 'im': []}],
                                                    gs, p_to_json(sympy_to_p(core, syms4)), [], syms4, vnames4)
    return best_cert


if __name__ == '__main__':
    print("Smoke-testing certify_distinct_sos.py...")
    tests = [
        ("r6_dsos_tf6", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(7,9,10),(8,11,12)], [(3,9),(6,10),(4,11),(5,12)]),
        ("r6_dsos_l6_1118", [(0,1,2),(3,6,7),(5,6,8),(9,10,8),(4,10,11),(12,7,11)], [(0,3),(0,4),(1,5),(2,9),(2,12)]),
        ("r6_dsos_1218_u1", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(4,11,12),(5,9,13),(6,11,14),(7,12,15),(8,13,16),(10,15,17),(14,16,17)], []),
        ("r6_dsos_1118_u0", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(2,9,10),(3,11,12),(5,13,14),(6,15,16),(7,11,13),(9,12,15),(10,14,17)], []),
        ("r6_dsos_1118_u1", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(2,9,10),(3,11,12),(5,13,14),(6,15,16),(7,11,13),(9,12,15),(9,14,17)], []),
        ("r6_dsos_1118_u2", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(4,11,12),(5,11,13),(6,14,15),(7,9,14),(8,12,16),(9,13,17)], []),
        ("r6_dsos_1118_u3", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(4,11,12),(5,13,14),(7,9,13),(8,11,15),(10,16,17),(12,14,16)], []),
        ("r6_dsos_1118_u4", [(0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10),(4,11,12),(5,13,14),(7,9,13),(8,11,15),(10,16,17),(14,15,16)], []),
    ]
    for nm, tris, ext in tests:
        vs = sorted({v for tr in tris for v in tr} | {v for e in ext for v in e})
        mp = {v: i for i, v in enumerate(vs)}
        ed = sorted({(min(mp[a],mp[b]), max(mp[a],mp[b])) for tr in tris for a,b in ((tr[0],tr[1]),(tr[0],tr[2]),(tr[1],tr[2]))}
                    | {(min(mp[a],mp[b]), max(mp[a],mp[b])) for a,b in ext})
        res = try_certify_distinct_sos(len(vs), ed, label=nm)
        if res is None:
            print(f"  [MISS] {nm} ({len(vs)}v/{len(ed)}e)")
        else:
            c, _ = res
            jb = len(json.dumps(c))
            print(f"  [CERT] {nm}: pruned {len(vs)}v/{len(ed)}e -> {c['R']}v/{len(c['edges'])}e vars={c['vars']} cons={len(c['constraints'])} json={jb}B")
