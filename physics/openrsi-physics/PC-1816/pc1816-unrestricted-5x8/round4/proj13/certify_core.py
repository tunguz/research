#!/usr/bin/env python3
"""Automated exact C^3 pure-orthogonality core certifier (allowing vertex collapse!).

Given an undirected graph G = (V, E) (vertex IDs arbitrary ints), produces a
self-contained exact certificate proving that NO map v -> |psi_v> in C^3 \\ {0}
satisfies <psi_u | psi_v> = 0 for every (u, v) in E (WITHOUT assuming non-adjacent
vertices map to distinct rays!).

Tiers (tried in order of simplicity/speed):
  1. 'pole_4basis': exact combinatorial propagation using triangle poles
     (v perp a, b in triangle (a,b,c) => v || c) and the exact 4-basis 10-ray
     SOS lemma (verified over Z[i]), plus bounded exact case-splitting on C4
     and the 3x3 unitary 2-zero rule.
  2. 'M_lp': exact integer Farkas certificate on M_{uv} = Tr(P_u P_v) in [0, 1]
     with triangle sums E^(M)_{t,v} = 0, edge inequalities S_{ab,v} = 1 - M_{av} - M_{bv} >= 0,
     and virtual-completion inequalities Q_{ab,cd} = M_{ac}+M_{ad}+M_{bc}+M_{bd}-1 >= 0.
  3. 'M_sdp': adds the Frobenius Gram matrix block B_M = 3M - J >= 0.
  4. 'regamma_sdp': real-part tracial 3-projector moment SDP on M_{uv} and
     T_{uvw} = Re Tr(P_u P_v P_w) in [-1, 1] (totally symmetric in u,v,w), adding
     triangle sums E^(T)_{t,u,w} = sum_{a in t} T_{uaw} - M_{uw} = 0 and
     PSD blocks B_u = (T_{uvw})_{v,w in S_u} >= 0, where S_u = {v : (u,v) not in E}.
  5. 'regamma_qab_sdp': additionally adds PSD blocks
     B_{Q_{ab}} = (M_{vw} - T_{avw} - T_{bvw})_{v,w in S_{ab}} >= 0 for non-triangle
     edges (a, b) (since Q_{ab} = I_3 - P_a - P_b is a rank-1 projector).

All LP/SDP certificates are solved directly in bounded dual form minimizing the EXACT
interval/Cauchy-Schwarz upper bound:
    RHS = C_const + sum_{u<v non-edge} max(c_{uv}, 0) + sum_{u<v<w indep} |r_{uvw}|,
rounded to exact integers with strict diagonal bumps so every nonzero Z matrix is
strictly positive definite (checked via exact integer Bareiss leading principal minors),
and verified to satisfy RHS < 0 in exact Python integer arithmetic.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import itertools
import json
import math
import time
from collections import defaultdict
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


# --------------------- Graph normalization & Bareiss PD check ---------------------

def normalize_graph(edges):
    vs = sorted({int(v) for e in edges for v in e})
    mp = {v: i for i, v in enumerate(vs)}
    R = len(vs)
    eset = set()
    for a, b in edges:
        ia, ib = mp[int(a)], mp[int(b)]
        if ia == ib:
            eset.add((ia, ia))
        else:
            eset.add((min(ia, ib), max(ia, ib)))
    el = sorted(eset)
    adj = [set() for _ in range(R)]
    for a, b in el:
        adj[a].add(b)
        adj[b].add(a)
    tris = [t for t in itertools.combinations(range(R), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    tri_edges = {(a, b) for t in tris for a, b in itertools.combinations(t, 2)}
    non_tri_edges = [e for e in el if e not in tri_edges]
    return vs, R, el, adj, tris, non_tri_edges


def is_int_spd_bareiss(Z):
    """Exact Sylvester criterion via Bareiss integer-preserving elimination."""
    k = len(Z)
    if k == 0:
        return True
    for i in range(k):
        for j in range(i + 1, k):
            if Z[i][j] != Z[j][i]:
                return False
    A = [[int(Z[i][j]) for j in range(k)] for i in range(k)]
    prev = 1
    for p in range(k):
        piv = A[p][p]
        if piv <= 0:
            return False
        for i in range(p + 1, k):
            aip = A[i][p]
            for j in range(i, k):
                num = piv * A[i][j] - aip * A[p][j]
                if num % prev != 0:
                    return False
                val = num // prev
                A[i][j] = val
                A[j][i] = val
        prev = piv
    return True


def pack_upper(Z):
    """Store symmetric integer matrix as flat upper triangle list (row-major, i<=j)."""
    k = len(Z)
    return [int(Z[i][j]) for i in range(k) for j in range(i, k)]


def unpack_upper(k, flat):
    Z = [[0] * k for _ in range(k)]
    p = 0
    for i in range(k):
        for j in range(i, k):
            v = int(flat[p])
            Z[i][j] = v
            Z[j][i] = v
            p += 1
    return Z


# --------------------- Exact integer evaluator (matches verifier) ---------------------

def exact_eval_dual_bound(R, el, tris, non_tri_edges,
                          Z_M=None, Z_u_map=None, Z_q_map=None,
                          mu_list=None, nu_list=None,
                          alpha_list=None, beta_list=None):
    """Compute exact (C_const, max_pos_c, sum_abs_r, RHS) in pure Python int arithmetic."""
    adj = [set() for _ in range(R)]
    for a, b in el:
        adj[a].add(b)
        adj[b].add(a)
    eset = set(el)
    C_const = 0
    c_m = defaultdict(int)   # (u, v) non-edge u < v -> int
    c_t = defaultdict(int)   # (u, v, w) indep triple u < v < w -> int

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
        if u > v:
            u, v = v, u
        if v > w:
            v, w = w, v
        if u > v:
            u, v = v, u
        if u == v:
            add_m(u, w, coef)
            return
        if v == w:
            add_m(u, v, coef)
            return
        if (u, v) in eset or (u, w) in eset or (v, w) in eset:
            return
        c_t[(u, v, w)] += coef

    # 1. <Z_M, 3M - J>
    if Z_M is not None:
        for i in range(R):
            zii = int(Z_M[i][i])
            if zii:
                C_const += 2 * zii  # 3*M_ii - 1 = 2
            for j in range(i + 1, R):
                zij = int(Z_M[i][j])
                if zij:
                    w = 2 * zij
                    add_m(i, j, 3 * w)
                    C_const -= w

    # 2. sum_u <Z_u, B_u>
    if Z_u_map:
        for u, (Su, Zu) in Z_u_map.items():
            k = len(Su)
            for i in range(k):
                vi = Su[i]
                zii = int(Zu[i][i])
                if zii:
                    add_t(u, vi, vi, zii)
                for j in range(i + 1, k):
                    zij = int(Zu[i][j])
                    if zij:
                        add_t(u, vi, Su[j], 2 * zij)

    # 3. sum_{ab} <Z_q, B_{Q_{ab}}> where (B_{Q_{ab}})_{vw} = M_{vw} - T_{avw} - T_{bvw}
    if Z_q_map:
        for (a, b), (Sq, Zq) in Z_q_map.items():
            k = len(Sq)
            for i in range(k):
                vi = Sq[i]
                zii = int(Zq[i][i])
                if zii:
                    add_m(vi, vi, zii)
                    add_t(a, vi, vi, -zii)
                    add_t(b, vi, vi, -zii)
                for j in range(i + 1, k):
                    zij = int(Zq[i][j])
                    if zij:
                        vj = Sq[j]
                        w = 2 * zij
                        add_m(vi, vj, w)
                        add_t(a, vi, vj, -w)
                        add_t(b, vi, vj, -w)

    # 4. mu_{ab, v} * (1 - M_{av} - M_{bv})
    if mu_list:
        for a, b, v, val in mu_list:
            val = int(val)
            assert val >= 0
            if val:
                C_const += val
                add_m(a, v, -val)
                add_m(b, v, -val)

    # 5. nu_{ab, cd} * (M_{ac} + M_{ad} + M_{bc} + M_{bd} - 1)
    if nu_list:
        for a, b, c, d, val in nu_list:
            val = int(val)
            assert val >= 0
            if val:
                C_const -= val
                add_m(a, c, val)
                add_m(a, d, val)
                add_m(b, c, val)
                add_m(b, d, val)

    # 6. alpha_{t, v} * (M_{t0,v} + M_{t1,v} + M_{t2,v} - 1)
    if alpha_list:
        for ti, v, val in alpha_list:
            val = int(val)
            if val:
                t0, t1, t2 = tris[ti]
                C_const -= val
                add_m(t0, v, val)
                add_m(t1, v, val)
                add_m(t2, v, val)

    # 7. beta_{t, u, w} * (T_{u,t0,w} + T_{u,t1,w} + T_{u,t2,w} - M_{u,w})
    if beta_list:
        for ti, u, w, val in beta_list:
            val = int(val)
            if val:
                t0, t1, t2 = tris[ti]
                add_t(u, t0, w, val)
                add_t(u, t1, w, val)
                add_t(u, t2, w, val)
                add_m(u, w, -val)

    sum_pos_m = sum(v for v in c_m.values() if v > 0)
    sum_abs_t = sum(abs(v) for v in c_t.values())
    rhs = C_const + sum_pos_m + sum_abs_t
    return C_const, sum_pos_m, sum_abs_t, rhs


def round_to_spd(mat, scale, min_bump=1):
    """Round real symmetric PSD float matrix to exact symmetric SPD integer matrix."""
    k = mat.shape[0]
    sym = 0.5 * (mat + mat.T)
    Z = np.rint(sym * scale).astype(object)
    Z_list = [[int(Z[i, j]) for j in range(k)] for i in range(k)]
    # Make strictly symmetric
    for i in range(k):
        for j in range(i + 1, k):
            Z_list[j][i] = Z_list[i][j]
    # Check if negligible -> return None (zero block is trivially PSD!)
    max_abs = max(abs(Z_list[i][j]) for i in range(k) for j in range(k))
    if max_abs == 0:
        return None
    # Estimate min eigenvalue of rounded integer matrix
    Zf = np.array(Z_list, dtype=float)
    lam_min = float(np.linalg.eigvalsh(Zf)[0])
    bump = max(min_bump, int(math.ceil(-lam_min)) + 1) if lam_min <= 0.5 else 0
    while True:
        if bump > 0:
            Zt = [[Z_list[i][j] + (bump if i == j else 0) for j in range(k)] for i in range(k)]
        else:
            Zt = Z_list
        if is_int_spd_bareiss(Zt):
            return Zt
        bump = max(1, bump * 2 + 1)


# --------------------- Tier 1: Combinatorial (pole + 4-basis + split) ---------------------

def try_tier1_combinatorial(vs, R, el, max_depth=3):
    """Exact refutation using triangle-pole, 4-basis 10-ray SOS lemma, and optional
    case splits on C4 and 3x3 unitary 2-zero rule. Returns proof tree or None."""
    def solve_node(parent, depth):
        parent = list(parent)
        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        def union(x, y):
            rx, ry = find(x), find(y)
            if rx == ry:
                return False
            parent[max(rx, ry)] = min(rx, ry)
            return True

        steps = []
        while True:
            eset = set()
            for a, b in el:
                ra, rb = find(a), find(b)
                if ra == rb:
                    return {'kind': 'leaf', 'steps': steps, 'contra_edge': [a, b], 'rep': ra}
                eset.add((min(ra, rb), max(ra, rb)))
            verts = sorted({find(i) for i in range(R)})
            adj = {v: set() for v in verts}
            for a, b in eset:
                adj[a].add(b)
                adj[b].add(a)
            tris = [t for t in itertools.combinations(verts, 3)
                    if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
            changed = False
            # 1a. Triangle pole: x perp u, v in triangle (u, v, w) => x || w
            for a, b, c in tris:
                for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
                    for x in sorted(adj[u] & adj[v]):
                        if x != w and union(x, w):
                            steps.append({'rule': 'pole', 'x': x, 'w': w, 'tri': [u, v, w]})
                            changed = True
            if changed:
                continue
            # 1b. Exact 4-basis 10-ray SOS lemma
            sh_pairs = []
            for t1, t2 in itertools.combinations(tris, 2):
                sh = set(t1) & set(t2)
                if len(sh) == 1:
                    sh_pairs.append((t1, t2, next(iter(sh))))
            for t0, t1, e2 in sh_pairs:
                r0 = [v for v in t0 if v != e2]
                r1 = [v for v in t1 if v != e2]
                for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
                    for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                        for t2, t3, x in sh_pairs:
                            r2 = [v for v in t2 if v != x]
                            r3 = [v for v in t3 if v != x]
                            for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                                if not (e0 in adj[z] and u0 in adj[y]):
                                    continue
                                for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                                    if e1 in adj[t] and u1 in adj[w]:
                                        if union(u0, e1):
                                            steps.append({
                                                'rule': '4basis',
                                                'b0': [e0, e1, e2], 'b1': [u0, u1, e2],
                                                'b2': [x, y, z], 'b3': [x, w, t],
                                            })
                                            changed = True
                                        break
                                if changed:
                                    break
                            if changed:
                                break
                        if changed:
                            break
                    if changed:
                        break
                if changed:
                    break
            if changed:
                continue
            # 1c. Bounded case-splitting on C4 or 2-zero rule
            if depth <= 0:
                return None
            # Try C4 first
            for a, b in itertools.combinations(verts, 2):
                cn = sorted(adj[a] & adj[b])
                if len(cn) >= 2:
                    c, d = cn[0], cn[1]
                    p1 = list(parent); p1[max(a, b)] = min(a, b)
                    b1 = solve_node(p1, depth - 1)
                    if b1 is None:
                        continue
                    p2 = list(parent); p2[max(c, d)] = min(c, d)
                    b2 = solve_node(p2, depth - 1)
                    if b2 is not None:
                        return {'kind': 'split_c4', 'steps': steps,
                                'pair1': [a, b], 'pair2': [c, d], 'left': b1, 'right': b2}
            # Try 3x3 unitary 2-zero rule on disjoint triangles
            for t1, t2 in itertools.combinations(tris, 2):
                if set(t1) & set(t2):
                    continue
                for i, ip in itertools.combinations(range(3), 2):
                    for j, jp in itertools.permutations(range(3), 2):
                        if t2[j] in adj[t1[i]] and t2[jp] in adj[t1[ip]]:
                            a1, b1v = t1[ip], t2[j]
                            a2, b2v = t1[i], t2[jp]
                            p1 = list(parent); p1[max(a1, b1v)] = min(a1, b1v)
                            br1 = solve_node(p1, depth - 1)
                            if br1 is None:
                                continue
                            p2 = list(parent); p2[max(a2, b2v)] = min(a2, b2v)
                            br2 = solve_node(p2, depth - 1)
                            if br2 is not None:
                                return {'kind': 'split_2zero', 'steps': steps,
                                        't1': list(t1), 't2': list(t2),
                                        'e1': [t1[i], t2[j]], 'e2': [t1[ip], t2[jp]],
                                        'pair1': [a1, b1v], 'pair2': [a2, b2v],
                                        'left': br1, 'right': br2}
            return None

    tree = solve_node(range(R), max_depth)
    if tree is None:
        return None
    return {
        'method': 'pole_4basis',
        'R': R,
        'orig_verts': vs,
        'edges': [list(e) for e in el],
        'assumptions': {'allow_vertex_collapse': True, 'dim': 3, 'field': 'C'},
        'proof': tree,
    }


# --------------------- Tier 2: Pure LP (M_lp) via HiGHS ---------------------

def try_tier2_M_lp(vs, R, el, adj, tris, non_tri_edges, bound_box=1.0, scales=(10**4, 10**5, 10**6, 10**7)):
    """Solve the bounded dual LP directly using HiGHS and round to exact integers."""
    eset = set(el)
    m_pairs = [(u, v) for u in range(R) for v in range(u + 1, R) if (u, v) not in eset]
    m_idx = {p: i for i, p in enumerate(m_pairs)}
    nm = len(m_pairs)

    # Enumerate dual variables:
    #   mu: (a, b, v) for (a,b) in non_tri_edges, v not in {a,b} union N(a) union N(b)
    #   nu: (a, b, c, d) for pairs of disjoint non_tri_edges
    #   alpha: (ti, v) for ti in range(len(tris)), v not in tris[ti]
    mu_keys = [(a, b, v) for (a, b) in non_tri_edges for v in range(R)
               if v != a and v != b and v not in adj[a] and v not in adj[b]]
    nu_keys = [(a, b, c, d) for i, (a, b) in enumerate(non_tri_edges)
               for (c, d) in non_tri_edges[i + 1:] if len({a, b, c, d}) == 4]
    alpha_keys = [(ti, v) for ti, t in enumerate(tris) for v in range(R) if v not in t]

    n_mu, n_nu, n_al = len(mu_keys), len(nu_keys), len(alpha_keys)
    # Variables: [mu (n_mu >=0), nu (n_nu >=0), alpha (n_al in [-B, B]), p_m (nm >=0)]
    # Constraint: c_m[k] <= p_m[k]  <=>  c_m[k] - p_m[k] <= 0
    # Minimize: C_const + sum_k p_m[k]  subject to sum(mu) + sum(nu) <= 1, alpha in [-2, 2]
    n_tot = n_mu + n_nu + n_al + nm
    obj = np.zeros(n_tot)
    rows, cols, vals = [], [], []

    def add_coef(col, u, v, w):
        if u == v:
            obj[col] += w
        else:
            if u > v:
                u, v = v, u
            mi = m_idx.get((u, v))
            if mi is not None:
                rows.append(mi); cols.append(col); vals.append(w)

    off = 0
    for i, (a, b, v) in enumerate(mu_keys):
        c = off + i
        obj[c] += 1.0
        add_coef(c, a, v, -1.0)
        add_coef(c, b, v, -1.0)
    off += n_mu
    for i, (a, b, c_, d) in enumerate(nu_keys):
        col = off + i
        obj[col] -= 1.0
        add_coef(col, a, c_, 1.0); add_coef(col, a, d, 1.0)
        add_coef(col, b, c_, 1.0); add_coef(col, b, d, 1.0)
    off += n_nu
    for i, (ti, v) in enumerate(alpha_keys):
        col = off + i
        t0, t1, t2 = tris[ti]
        obj[col] -= 1.0
        add_coef(col, t0, v, 1.0); add_coef(col, t1, v, 1.0); add_coef(col, t2, v, 1.0)
    off += n_al
    for k in range(nm):
        rows.append(k); cols.append(off + k); vals.append(-1.0)
        obj[off + k] = 1.0

    # Normalization row: sum(mu) + sum(nu) <= bound_box
    norm_r = nm
    for c in range(n_mu + n_nu):
        rows.append(norm_r); cols.append(c); vals.append(1.0)

    A_ub = coo_matrix((vals, (rows, cols)), shape=(nm + 1, n_tot)).tocsr()
    b_ub = np.zeros(nm + 1)
    b_ub[norm_r] = bound_box
    bounds = ([(0.0, bound_box)] * (n_mu + n_nu)
              + [(-2.0 * bound_box, 2.0 * bound_box)] * n_al
              + [(0.0, None)] * nm)
    res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    if res.status != 0 or res.fun >= -1e-7:
        return None
    x = res.x
    mu_f = x[:n_mu]
    nu_f = x[n_mu:n_mu + n_nu]
    al_f = x[n_mu + n_nu:n_mu + n_nu + n_al]

    for sc in scales:
        mu_l = [[a, b, v, int(round(val * sc))] for (a, b, v), val in zip(mu_keys, mu_f) if round(val * sc) > 0]
        nu_l = [[a, b, c_, d, int(round(val * sc))] for (a, b, c_, d), val in zip(nu_keys, nu_f) if round(val * sc) > 0]
        al_l = [[ti, v, int(round(val * sc))] for (ti, v), val in zip(alpha_keys, al_f) if round(val * sc) != 0]
        C_c, spm, sat, rhs = exact_eval_dual_bound(R, el, tris, non_tri_edges,
                                                   mu_list=mu_l, nu_list=nu_l, alpha_list=al_l)
        if rhs < 0:
            return {
                'method': 'M_lp',
                'R': R, 'orig_verts': vs, 'edges': [list(e) for e in el],
                'tris': [list(t) for t in tris],
                'assumptions': {'allow_vertex_collapse': True, 'dim': 3, 'field': 'C'},
                'scale': sc,
                'float_obj': float(res.fun),
                'exact_summary': {'C_const': C_c, 'sum_pos_m': spm, 'sum_abs_t': sat, 'rhs': rhs},
                'mu': mu_l, 'nu': nu_l, 'alpha': al_l,
            }
    return None


# --------------------- Tiers 3, 4, 5: Bounded dual SDP ---------------------

def solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges,
                           mode='M_sdp', u_list=None, q_list=None,
                           trace_budget=10.0, eq_bound=10.0,
                           solver_name='CLARABEL', max_iter=200,
                           scales=(10**4, 10**5, 10**6, 10**7, 10**8),
                           prune_tol=1e-6, verbose=False):
    """Solve the bounded dual SDP directly minimizing exact Cauchy-Schwarz bound RHS,
    then round to exact integers with Bareiss-verified SPD matrices."""
    t0 = time.time()
    eset = set(el)
    m_pairs = [(u, v) for u in range(R) for v in range(u + 1, R) if (u, v) not in eset]
    m_idx = {p: i for i, p in enumerate(m_pairs)}
    nm = len(m_pairs)

    use_t = mode in ('regamma_sdp', 'regamma_qab_sdp')
    t_triples = []
    t_idx = {}
    if use_t:
        for u in range(R):
            for v in range(u + 1, R):
                if (u, v) in eset:
                    continue
                for w in range(v + 1, R):
                    if (u, w) in eset or (v, w) in eset:
                        continue
                    t_idx[(u, v, w)] = len(t_triples)
                    t_triples.append((u, v, w))
    nt = len(t_triples)

    mu_keys = [(a, b, v) for (a, b) in non_tri_edges for v in range(R)
               if v != a and v != b and v not in adj[a] and v not in adj[b]]
    nu_keys = [(a, b, c, d) for i, (a, b) in enumerate(non_tri_edges)
               for (c, d) in non_tri_edges[i + 1:] if len({a, b, c, d}) == 4]
    alpha_keys = [(ti, v) for ti, t in enumerate(tris) for v in range(R) if v not in t]
    beta_keys = []
    if use_t:
        for (u, w) in m_pairs:
            for ti, tri in enumerate(tris):
                if u in tri or w in tri:
                    continue
                # Skip if all 3 triples are already 0? No, then beta multiplies -M_{uw} (still valid: 0 = M_{uw}!)
                beta_keys.append((ti, u, w))

    # Build sparse coefficient map mapping flat scalar dual var vector y -> (C_const, c_m, c_t)
    # Using vectorized scipy sparse matrix for fast CVXPY canonicalization!
    ZM = cp.Variable((R, R), PSD=True)
    flat_vars = []
    cons = []
    trace_terms = [cp.trace(ZM)]

    # Pack upper triangle indices for ZM
    def sym_upper_vec(mat, k):
        # Row-major upper triangle as flat expression using cp.hstack or sparse extraction
        iu, ju = np.triu_indices(k)
        return mat[iu, ju]

    blocks_info = []
    # 0: ZM upper triangle
    iu_M, ju_M = np.triu_indices(R)
    flat_vars.append(ZM[iu_M, ju_M])
    blocks_info.append(('ZM', len(iu_M)))

    # 1: Zu blocks
    Zu_vars = {}
    Su_map = {}
    if use_t:
        if u_list is None:
            u_list = list(range(R))
        for u in u_list:
            Su = [v for v in range(R) if v == u or v not in adj[u]]
            if len(Su) <= 1:
                continue
            Su_map[u] = Su
            Zu = cp.Variable((len(Su), len(Su)), PSD=True)
            Zu_vars[u] = Zu
            trace_terms.append(cp.trace(Zu))
            iu, ju = np.triu_indices(len(Su))
            flat_vars.append(Zu[iu, ju])
            blocks_info.append(('Zu', u, len(iu)))

    # 2: Zq blocks (Q_{ab} = I - P_a - P_b)
    Zq_vars = {}
    Sq_map = {}
    if mode == 'regamma_qab_sdp':
        if q_list is None:
            q_list = list(non_tri_edges)
        for (a, b) in q_list:
            Sq = [v for v in range(R) if v != a and v != b and v not in adj[a] and v not in adj[b]]
            if len(Sq) <= 1:
                continue
            Sq_map[(a, b)] = Sq
            Zq = cp.Variable((len(Sq), len(Sq)), PSD=True)
            Zq_vars[(a, b)] = Zq
            trace_terms.append(cp.trace(Zq))
            iu, ju = np.triu_indices(len(Sq))
            flat_vars.append(Zq[iu, ju])
            blocks_info.append(('Zq', (a, b), len(iu)))

    # 3: mu, nu, alpha, beta
    mu_v = cp.Variable(len(mu_keys), nonneg=True) if mu_keys else None
    nu_v = cp.Variable(len(nu_keys), nonneg=True) if nu_keys else None
    al_v = cp.Variable(len(alpha_keys)) if alpha_keys else None
    be_v = cp.Variable(len(beta_keys)) if beta_keys else None
    if mu_v is not None:
        flat_vars.append(mu_v); trace_terms.append(cp.sum(mu_v))
        blocks_info.append(('mu', len(mu_keys)))
    if nu_v is not None:
        flat_vars.append(nu_v); trace_terms.append(cp.sum(nu_v))
        blocks_info.append(('nu', len(nu_keys)))
    if al_v is not None:
        flat_vars.append(al_v)
        cons.append(al_v <= eq_bound); cons.append(al_v >= -eq_bound)
        blocks_info.append(('al', len(alpha_keys)))
    if be_v is not None:
        flat_vars.append(be_v)
        cons.append(be_v <= eq_bound); cons.append(be_v >= -eq_bound)
        blocks_info.append(('be', len(beta_keys)))

    y_vec = cp.hstack(flat_vars)
    ny = int(y_vec.shape[0])
    cons.append(cp.sum(trace_terms) <= trace_budget)

    # Assemble sparse matrices: C_row (ny,), A_m (nm, ny), A_t (nt, ny)
    C_row = np.zeros(ny)
    mr, mc, mv = [], [], []
    tr_r, tr_c, tr_v = [], [], []

    def push_m(col, u, v, w):
        if u == v:
            C_row[col] += w
        else:
            if u > v:
                u, v = v, u
            mi = m_idx.get((u, v))
            if mi is not None:
                mr.append(mi); mc.append(col); mv.append(w)

    def push_t(col, u, v, w, coef):
        if u > v: u, v = v, u
        if v > w: v, w = w, v
        if u > v: u, v = v, u
        if u == v:
            push_m(col, u, w, coef)
        elif v == w:
            push_m(col, u, v, coef)
        else:
            ti_ = t_idx.get((u, v, w))
            if ti_ is not None:
                tr_r.append(ti_); tr_c.append(col); tr_v.append(coef)

    col_off = 0
    for bi in blocks_info:
        kind = bi[0]
        if kind == 'ZM':
            for p_idx, (i, j) in enumerate(zip(iu_M, ju_M)):
                col = col_off + p_idx
                if i == j:
                    C_row[col] += 2.0
                else:
                    push_m(col, int(i), int(j), 6.0)
                    C_row[col] -= 2.0
            col_off += bi[1]
        elif kind == 'Zu':
            u = bi[1]; Su = Su_map[u]
            iu, ju = np.triu_indices(len(Su))
            for p_idx, (i, j) in enumerate(zip(iu, ju)):
                col = col_off + p_idx
                vi, vj = Su[int(i)], Su[int(j)]
                push_t(col, u, vi, vj, 1.0 if i == j else 2.0)
            col_off += bi[2]
        elif kind == 'Zq':
            a, b = bi[1]; Sq = Sq_map[(a, b)]
            iu, ju = np.triu_indices(len(Sq))
            for p_idx, (i, j) in enumerate(zip(iu, ju)):
                col = col_off + p_idx
                vi, vj = Sq[int(i)], Sq[int(j)]
                w = 1.0 if i == j else 2.0
                push_m(col, vi, vj, w)
                push_t(col, a, vi, vj, -w)
                push_t(col, b, vi, vj, -w)
            col_off += bi[2]
        elif kind == 'mu':
            for i, (a, b, v) in enumerate(mu_keys):
                col = col_off + i
                C_row[col] += 1.0
                push_m(col, a, v, -1.0); push_m(col, b, v, -1.0)
            col_off += bi[1]
        elif kind == 'nu':
            for i, (a, b, c_, d) in enumerate(nu_keys):
                col = col_off + i
                C_row[col] -= 1.0
                push_m(col, a, c_, 1.0); push_m(col, a, d, 1.0)
                push_m(col, b, c_, 1.0); push_m(col, b, d, 1.0)
            col_off += bi[1]
        elif kind == 'al':
            for i, (ti_, v) in enumerate(alpha_keys):
                col = col_off + i
                t0_, t1_, t2_ = tris[ti_]
                C_row[col] -= 1.0
                push_m(col, t0_, v, 1.0); push_m(col, t1_, v, 1.0); push_m(col, t2_, v, 1.0)
            col_off += bi[1]
        elif kind == 'be':
            for i, (ti_, u, w) in enumerate(beta_keys):
                col = col_off + i
                t0_, t1_, t2_ = tris[ti_]
                push_t(col, u, t0_, w, 1.0); push_t(col, u, t1_, w, 1.0); push_t(col, u, t2_, w, 1.0)
                push_m(col, u, w, -1.0)
            col_off += bi[1]

    A_m = coo_matrix((mv, (mr, mc)), shape=(nm, ny)).tocsc()
    p_m = cp.Variable(nm, nonneg=True)
    cons.append(A_m @ y_vec <= p_m)
    obj_expr = C_row @ y_vec + cp.sum(p_m)
    if nt > 0:
        A_t = coo_matrix((tr_v, (tr_r, tr_c)), shape=(nt, ny)).tocsc()
        r_t = cp.Variable(nt, nonneg=True)
        t_expr = A_t @ y_vec
        cons.append(t_expr <= r_t)
        cons.append(-t_expr <= r_t)
        obj_expr = obj_expr + cp.sum(r_t)

    prob = cp.Problem(cp.Minimize(obj_expr), cons)
    try:
        if solver_name == 'CLARABEL':
            prob.solve(solver=cp.CLARABEL, max_iter=max_iter, equilibrate_enable=True)
        else:
            prob.solve(solver=cp.SCS, max_iters=8000, eps=1e-5)
    except Exception as ex:
        if verbose:
            print(f'  [{mode}] solver {solver_name} exception: {ex}', flush=True)
        return None

    if prob.value is None or prob.value >= -1e-5:
        if verbose:
            print(f'  [{mode}] val={prob.value} status={prob.status} ({time.time()-t0:.2f}s)', flush=True)
        return None

    if verbose:
        print(f'  [{mode}] FOUND float RHS={prob.value:.6f} status={prob.status} ({time.time()-t0:.2f}s), rounding...', flush=True)

    # Extract float arrays
    ZM_f = ZM.value
    Zu_f = {u: Zu_vars[u].value for u in Zu_vars if Zu_vars[u].value is not None}
    Zq_f = {k: Zq_vars[k].value for k in Zq_vars if Zq_vars[k].value is not None}
    mu_f = mu_v.value if mu_v is not None else np.zeros(0)
    nu_f = nu_v.value if nu_v is not None else np.zeros(0)
    al_f = al_v.value if al_v is not None else np.zeros(0)
    be_f = be_v.value if be_v is not None else np.zeros(0)

    # Prune tiny blocks before rounding
    if ZM_f is not None and np.max(np.abs(ZM_f)) < prune_tol:
        ZM_f = None
    Zu_f = {u: m for u, m in Zu_f.items() if np.max(np.abs(m)) >= prune_tol}
    Zq_f = {k: m for k, m in Zq_f.items() if np.max(np.abs(m)) >= prune_tol}

    for sc in scales:
        ZM_i = round_to_spd(ZM_f, sc) if ZM_f is not None else None
        Zu_i = {}
        for u, m in Zu_f.items():
            zi = round_to_spd(m, sc)
            if zi is not None:
                Zu_i[u] = (Su_map[u], zi)
        Zq_i = {}
        for k, m in Zq_f.items():
            zi = round_to_spd(m, sc)
            if zi is not None:
                Zq_i[k] = (Sq_map[k], zi)
        mu_l = [[a, b, v, int(round(val * sc))] for (a, b, v), val in zip(mu_keys, mu_f) if round(val * sc) > 0]
        nu_l = [[a, b, c_, d, int(round(val * sc))] for (a, b, c_, d), val in zip(nu_keys, nu_f) if round(val * sc) > 0]
        al_l = [[ti_, v, int(round(val * sc))] for (ti_, v), val in zip(alpha_keys, al_f) if round(val * sc) != 0]
        be_l = [[ti_, u, w, int(round(val * sc))] for (ti_, u, w), val in zip(beta_keys, be_f) if round(val * sc) != 0]

        C_c, spm, sat, rhs = exact_eval_dual_bound(
            R, el, tris, non_tri_edges,
            Z_M=ZM_i, Z_u_map=Zu_i, Z_q_map=Zq_i,
            mu_list=mu_l, nu_list=nu_l, alpha_list=al_l, beta_list=be_l
        )
        if verbose:
            print(f'    scale={sc}: C={C_c} +posM={spm} +absT={sat} => RHS={rhs}', flush=True)
        if rhs < 0:
            cert = {
                'method': mode,
                'R': R,
                'orig_verts': vs,
                'edges': [list(e) for e in el],
                'tris': [list(t) for t in tris],
                'assumptions': {'allow_vertex_collapse': True, 'dim': 3, 'field': 'C'},
                'scale': int(sc),
                'float_obj': float(prob.value),
                'solve_sec': round(time.time() - t0, 3),
                'exact_summary': {'C_const': C_c, 'sum_pos_m': spm, 'sum_abs_t': sat, 'rhs': rhs},
                'Z_M': pack_upper(ZM_i) if ZM_i is not None else None,
                'Z_u': [{'u': int(u), 'S': Su, 'upper': pack_upper(zi)} for u, (Su, zi) in sorted(Zu_i.items())],
                'Z_q': [{'edge': [int(k[0]), int(k[1])], 'S': Sq, 'upper': pack_upper(zi)}
                        for k, (Sq, zi) in sorted(Zq_i.items())],
                'mu': mu_l, 'nu': nu_l, 'alpha': al_l, 'beta': be_l,
            }
            return cert
    return None


def certify_core(edges, try_qab=True, verbose=False, label=''):
    """Run Tiers 1..5 in order and return exact certificate dict or None."""
    vs, R, el, adj, tris, non_tri_edges = normalize_graph(edges)
    if verbose:
        print(f'=== Certifying {label} ({R}v, {len(el)}e, {len(tris)} tris, {len(non_tri_edges)} non-tri e) ===', flush=True)

    # Tier 1: combinatorial pole + 4-basis + bounded split
    t0 = time.time()
    c1 = try_tier1_combinatorial(vs, R, el, max_depth=2)
    if c1 is not None:
        c1['solve_sec'] = round(time.time() - t0, 4)
        if label:
            c1['label'] = label
        if verbose:
            print(f'  -> CERTIFIED by Tier 1 (pole_4basis) in {c1["solve_sec"]}s!', flush=True)
        return c1

    # Tier 2: pure LP on M + Q_ab
    t0 = time.time()
    c2 = try_tier2_M_lp(vs, R, el, adj, tris, non_tri_edges)
    if c2 is not None:
        c2['solve_sec'] = round(time.time() - t0, 4)
        if label:
            c2['label'] = label
        if verbose:
            print(f'  -> CERTIFIED by Tier 2 (M_lp) rhs={c2["exact_summary"]["rhs"]} in {c2["solve_sec"]}s!', flush=True)
        return c2

    # Tier 3: M_sdp (adds 3M - J >> 0)
    c3 = solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges, mode='M_sdp', verbose=verbose)
    if c3 is not None:
        if label:
            c3['label'] = label
        if verbose:
            print(f'  -> CERTIFIED by Tier 3 (M_sdp) rhs={c3["exact_summary"]["rhs"]}!', flush=True)
        return c3

    # Tier 4a: regamma_sdp on triangle vertices only (faster, smaller cert!)
    in_tri = sorted({v for t in tris for v in t})
    if in_tri and len(in_tri) < R:
        c4a = solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges,
                                     mode='regamma_sdp', u_list=in_tri,
                                     trace_budget=20.0, eq_bound=20.0, verbose=verbose)
        if c4a is not None:
            if label:
                c4a['label'] = label
            if verbose:
                print(f'  -> CERTIFIED by Tier 4a (regamma_sdp, |Z_u|={len(c4a["Z_u"])}) rhs={c4a["exact_summary"]["rhs"]}!', flush=True)
            return c4a

    # Tier 4b: full regamma_sdp on all vertices
    c4 = solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges,
                                mode='regamma_sdp', u_list=list(range(R)),
                                trace_budget=20.0, eq_bound=20.0, verbose=verbose)
    if c4 is not None:
        if label:
            c4['label'] = label
        if verbose:
            print(f'  -> CERTIFIED by Tier 4b (regamma_sdp, |Z_u|={len(c4["Z_u"])}) rhs={c4["exact_summary"]["rhs"]}!', flush=True)
        return c4

    # Tier 4c: try larger eq_bound / SCS if CLARABEL struggled
    c4s = solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges,
                                 mode='regamma_sdp', u_list=list(range(R)),
                                 trace_budget=50.0, eq_bound=50.0, solver_name='CLARABEL',
                                 max_iter=300, verbose=verbose)
    if c4s is not None:
        if label:
            c4s['label'] = label
        return c4s

    # Tier 5: regamma_qab_sdp
    if try_qab and non_tri_edges:
        c5 = solve_bounded_dual_sdp(vs, R, el, adj, tris, non_tri_edges,
                                    mode='regamma_qab_sdp', u_list=in_tri or list(range(R)),
                                    trace_budget=25.0, eq_bound=25.0, verbose=verbose)
        if c5 is not None:
            if label:
                c5['label'] = label
            return c5
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--round3', action='store_true', help='Certify all 7 round3 Track 2 cores')
    ap.add_argument('--out-dir', default=str(Path(__file__).resolve().parent / 'certs'))
    ap.add_argument('--verbose', action='store_true')
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]

    if args.round3:
        summary = []
        for fn, tag in [('round3/track2_5x8.json', 'r3_5x8'), ('round3/track2_6x7.json', 'r3_6x7')]:
            d = json.loads((root / fn).read_text())
            for ci, c in enumerate(d['cores_non']):
                lbl = f'{tag}_core{ci}'
                cert = certify_core(c['cedges'], verbose=args.verbose, label=lbl)
                if cert is not None:
                    cert['source'] = {'file': fn, 'core_index': ci, 'round3_lm_cost': c['cost']}
                    p = out_dir / f'{lbl}.json'
                    p.write_text(json.dumps(cert, separators=(',', ':')))
                    summary.append({
                        'label': lbl, 'R': cert['R'], 'edges': len(cert['edges']),
                        'method': cert['method'], 'solve_sec': cert.get('solve_sec'),
                        'size_kb': round(p.stat().st_size / 1024, 1),
                        'rhs': cert.get('exact_summary', {}).get('rhs'),
                        'n_Zu': len(cert.get('Z_u', [])),
                    })
                else:
                    summary.append({'label': lbl, 'R': c['verts'], 'edges': c['edges'], 'method': 'FAILED'})
        print('\n=== ROUND 3 CORE CERTIFICATION SUMMARY ===')
        print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
