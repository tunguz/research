#!/usr/bin/env python3
"""Scaled symmetry-broken CEGAR engine for projective-both-sides two-qutrit
pseudo-telepathy games at |Phi_3> (5x8, 6x7, and structured sub-families).

Lazy exact filter cascade (all 100% sound for C^3, allowing vertex collapse):
  A. Exact 4-basis 10-ray SOS lemma (slot-level 7-literal clauses + quotient-graph closure).
  B. Exact certified core library embedding (C4-free triangle-guided subgraph search,
     emitting pure cross-basis negative clauses with zero E literals).
  C. Exact M_lp Farkas refutation via HiGHS (+ minimal core extraction & immediate
     standalone verification via verify_proj13_certs).
  D. Vectorized analytic-Jacobian Levenberg-Marquardt (6 fast starts; 48 deep starts
     whenever cost < 0.05; anything with 1e-12 <= cost < 1e-2 logged as unresolved!).
  E. On LM failures: optional minimal pure-orthogonality core extraction + automated
     exact certification (M_sdp / regamma_sdp / pole_4basis), verified by the standalone
     stdlib verifier and added live to the embedded core library!

In `--exact-only` mode, ONLY exact verified clauses are added (if a model fails LM and
core certification fails, the run stops with status INCOMPLETE_UNCERTIFIED instead of
adding a numerical clause), so any `UNSAT` in `--exact-only` mode is 100% exact.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import itertools
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import certify_core as CC
import run_control_5x9 as CTRL
import symbreak_proj as SB
import verify_proj13_certs as VER


# --------------------- Graph utilities & fast C4-free embedding ---------------------

def peel_deg2(edges):
    """Exact reduction: in C^3, any vertex of degree <= 2 can always be realized as
    a cross product (or arbitrary perp vector) once all other vertices are chosen."""
    cur = list(edges)
    while True:
        deg = defaultdict(int)
        for a, b in cur:
            deg[a] += 1
            deg[b] += 1
        bad = {v for v, d in deg.items() if d <= 2}
        if not bad:
            return cur
        cur = [(a, b) for a, b in cur if a not in bad and b not in bad]


def remap_edges(edges):
    vs = sorted({v for e in edges for v in e})
    mp = {v: i for i, v in enumerate(vs)}
    el = sorted({(min(mp[a], mp[b]), max(mp[a], mp[b])) for a, b in edges})
    return len(vs), el, vs


def nx_graph(R, edges):
    G = nx.Graph()
    G.add_nodes_from(range(R))
    G.add_edges_from(edges)
    return G


class CompiledCore:
    """Precomputed vertex ordering and invariants for fast C4-free subgraph embedding."""
    def __init__(self, name, R, edges, method='exact'):
        self.name = name
        self.R = R
        self.edges = sorted((min(a, b), max(a, b)) for a, b in edges)
        self.method = method
        self.adj = [set() for _ in range(R)]
        for a, b in self.edges:
            self.adj[a].add(b)
            self.adj[b].add(a)
        self.deg = [len(self.adj[v]) for v in range(R)]
        self.tri_deg = [0] * R
        tris = []
        for a, b, c in itertools.combinations(range(R), 3):
            if b in self.adj[a] and c in self.adj[a] and c in self.adj[b]:
                tris.append((a, b, c))
                self.tri_deg[a] += 1
                self.tri_deg[b] += 1
                self.tri_deg[c] += 1

        # Greedy ordering: pick best triangle first, then maximize (#placed neighbors, tri_deg, deg)
        order = []
        placed = set()
        if tris:
            best_t = max(tris, key=lambda t: (sum(self.tri_deg[v] for v in t), sum(self.deg[v] for v in t)))
            for v in sorted(best_t, key=lambda x: (-self.tri_deg[x], -self.deg[x])):
                order.append(v)
                placed.add(v)
        while len(order) < R:
            rem = [v for v in range(R) if v not in placed]
            nxt = max(rem, key=lambda v: (len(self.adj[v] & placed), self.tri_deg[v], self.deg[v]))
            order.append(nxt)
            placed.add(nxt)
        self.order = order
        self.prev_nbs = []
        seen = set()
        for v in order:
            self.prev_nbs.append(sorted(self.adj[v] & seen))
            seen.add(v)
        self.G_nx = nx_graph(R, self.edges)
        self.wl_hash = nx.weisfeiler_lehman_graph_hash(self.G_nx)

    def is_iso_to(self, other):
        if self.R != other.R or len(self.edges) != len(other.edges) or self.wl_hash != other.wl_hash:
            return False
        return nx.is_isomorphic(self.G_nx, other.G_nx)


def find_core_embeddings(core, R_g, adj_g, deg_g, tri_deg_g, cap=6, node_limit=40000):
    """Find up to `cap` injective subgraph embeddings phi: V(core) -> V(G).
    Sound for pure-orthogonality core blocking (every mapped edge is checked in G)."""
    if core.R > R_g:
        return []
    max_dg = max(deg_g) if deg_g else 0
    if max(core.deg) > max_dg:
        return []
    Rc = core.R
    order = core.order
    prev_nbs = core.prev_nbs
    cdeg = core.deg
    ctdeg = core.tri_deg

    # Pre-filter eligible target vertices by (deg, tri_deg)
    all_cands = [
        [g for g in range(R_g) if deg_g[g] >= cdeg[u] and tri_deg_g[g] >= ctdeg[u]]
        for u in range(Rc)
    ]
    if any(not c for c in all_cands):
        return []

    phi = [-1] * Rc
    used = [False] * R_g
    out = []
    seen_edge_sets = set()
    nodes = [0]

    def rec(k):
        if len(out) >= cap or nodes[0] >= node_limit:
            return
        nodes[0] += 1
        if k == Rc:
            es = frozenset((min(phi[a], phi[b]), max(phi[a], phi[b])) for a, b in core.edges)
            if es not in seen_edge_sets:
                seen_edge_sets.add(es)
                out.append(list(phi))
            return
        u = order[k]
        pns = prev_nbs[k]
        du = cdeg[u]
        tdu = ctdeg[u]
        if not pns:
            cands = all_cands[u]
        elif len(pns) == 1:
            cands = adj_g[phi[pns[0]]]
        else:
            # Intersection starting from smallest neighbor set
            sets = [adj_g[phi[p]] for p in pns]
            base = min(sets, key=len)
            cands = [g for g in base if all(g in s for s in sets)]
        for g in cands:
            if used[g] or deg_g[g] < du or tri_deg_g[g] < tdu:
                continue
            phi[u] = g
            used[g] = True
            rec(k + 1)
            used[g] = False
            phi[u] = -1
            if len(out) >= cap or nodes[0] >= node_limit:
                return

    rec(0)
    return out


def choose_best_slots_for_core(core_edges, phi, slots_of, Om):
    """For each core vertex u mapped to ray class phi[u], choose ONE concrete slot `sl[u]`
    in `slots_of[phi[u]]` maximizing the number of intra-basis edges in `core_edges`
    (which are unconditionally True and omitted from the blocking clause!).
    Returns pure cross-basis edge list [(sl_a, sl_b), ...] — ZERO E literals needed!"""
    Rc = len(phi)
    # Count which bases cover each triangle / edge
    c_adj = [set() for _ in range(Rc)]
    for a, b in core_edges:
        c_adj[a].add(b)
        c_adj[b].add(a)
    sl = [slots_of[phi[u]][0] for u in range(Rc)]
    # Two greedy passes to align adjacent vertices into shared bases whenever possible
    for _ in range(2):
        for u in range(Rc):
            opts = slots_of[phi[u]]
            if len(opts) <= 1:
                continue
            best_s = sl[u]
            best_sc = -1
            for cand in opts:
                cb = cand // 3
                sc = sum(1 for v in c_adj[u] if sl[v] // 3 == cb and sl[v] != cand)
                if sc > best_sc:
                    best_sc = sc
                    best_s = cand
            sl[u] = best_s
    cross = []
    seen = set()
    for a, b in core_edges:
        sa, sb = sl[a], sl[b]
        assert sa != sb and Om[sa][sb], "BUG: embedding edge not orthogonal in model!"
        if sa // 3 == sb // 3:
            continue
        pair = (sa, sb) if sa < sb else (sb, sa)
        if pair not in seen:
            seen.add(pair)
            cross.append(pair)
    return cross


def graph_invariants(R, edges):
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    deg = [len(adj[v]) for v in range(R)]
    tri_deg = [0] * R
    for a, b in edges:
        for c in (adj[a] & adj[b]):
            if c > b:
                tri_deg[a] += 1
                tri_deg[b] += 1
                tri_deg[c] += 1
    return adj, deg, tri_deg


# --------------------- Exact 4-basis 10-ray SOS lemma detector ---------------------

def find_all_4basis_slot_viols(m, n, Om, Em, cap=40):
    """Slot-level violations of the exact 4-basis 10-ray SOS lemma."""
    nb = m + n
    shared_pairs = []
    for b0, b1 in itertools.combinations(range(nb), 2):
        sh = [(i, j) for i in range(3) for j in range(3) if Em[3 * b0 + i][3 * b1 + j]]
        if len(sh) == 1:
            shared_pairs.append((b0, b1, sh[0][0], sh[0][1]))
    viols = []
    for b0, b1, i2, j2 in shared_pairs:
        e2 = 3 * b0 + i2; e2p = 3 * b1 + j2
        r0 = [3 * b0 + k for k in range(3) if k != i2]
        r1 = [3 * b1 + k for k in range(3) if k != j2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                if Em[u0][e1]:
                    continue
                for b2, b3, ix, jx in shared_pairs:
                    x = 3 * b2 + ix; xp = 3 * b3 + jx
                    r2 = [3 * b2 + k for k in range(3) if k != ix]
                    r3 = [3 * b3 + k for k in range(3) if k != jx]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (Om[z][e0] and Om[y][u0]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            if Om[t][e1] and Om[w][u1]:
                                viols.append((e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1))
                                if len(viols) >= cap:
                                    return viols
    return viols


def find_quotient_4basis_viols(R, edges, adj, cap=10):
    """Also catch 4-basis 10-ray violations that use NON-basis triangles in the quotient graph!
    Returns list of (req_edges_list, (u0, e1)) where all req_edges hold in G and u0 != e1."""
    tris = [t for t in itertools.combinations(range(R), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    sh_pairs = []
    for t0, t1 in itertools.combinations(tris, 2):
        sh = set(t0) & set(t1)
        if len(sh) == 1:
            sh_pairs.append((t0, t1, next(iter(sh))))
    out = []
    seen = set()
    for t0, t1, e2 in sh_pairs:
        r0 = [v for v in t0 if v != e2]
        r1 = [v for v in t1 if v != e2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                if u0 == e1:
                    continue
                for t2, t3, x in sh_pairs:
                    r2 = [v for v in t2 if v != x]
                    r3 = [v for v in t3 if v != x]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (e0 in adj[z] and u0 in adj[y]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            if e1 in adj[t] and u1 in adj[w]:
                                req = set()
                                for tri in (t0, t1, t2, t3):
                                    for a, b in itertools.combinations(tri, 2):
                                        req.add((min(a, b), max(a, b)))
                                for a, b in ((z, e0), (y, u0), (t, e1), (w, u1)):
                                    req.add((min(a, b), max(a, b)))
                                key = (frozenset(req), min(u0, e1), max(u0, e1))
                                if key not in seen:
                                    seen.add(key)
                                    out.append((sorted(req), (u0, e1)))
                                    if len(out) >= cap:
                                        return out
    return out


# --------------------- Minimal core extractors (M_lp and LM) ---------------------

def extract_minimal_mlp_core(edges):
    """Shrink an M_lp-infeasible graph to an inclusion-minimal M_lp-infeasible subgraph."""
    cur = peel_deg2(edges)
    if not cur:
        return None, None
    vs, R, el, adj, tris, nte = CC.normalize_graph(cur)
    cert = CC.try_tier2_M_lp(vs, R, el, adj, tris, nte)
    if cert is None:
        return None, None
    changed = True
    while changed:
        changed = False
        # Try dropping non-triangle edges first, then triangle edges
        for i in range(len(cur) - 1, -1, -1):
            trial = peel_deg2(cur[:i] + cur[i + 1:])
            if not trial:
                continue
            vst, Rt, elt, adjt, trist, ntet = CC.normalize_graph(trial)
            ct = CC.try_tier2_M_lp(vst, Rt, elt, adjt, trist, ntet)
            if ct is not None:
                cur = trial
                cert = ct
                changed = True
                break
    return cur, cert


def extract_minimal_lm_core(edges, seed0=1000, quick_starts=4, confirm_starts=24, time_cap=12.0):
    """Fast deletion filter producing a compact pure-orthogonality LM-unrealizable core."""
    t0 = time.time()
    cur = peel_deg2(edges)
    if not cur:
        return None, None
    rc, ec, _ = remap_edges(cur)
    _, _, ca, _ = CTRL.realize_vec_c3(rc, ec, starts=quick_starts, seed0=seed0, max_nfev=250)
    if ca < 1e-3:
        return None, None
    # Prefer attempting deletion of vertices/edges outside triangles first (faster shrinkage!)
    changed = True
    step = 0
    while changed and (time.time() - t0 < time_cap):
        changed = False
        # Try deleting lowest-degree non-triangle edges first
        adj_c = defaultdict(set)
        for a, b in cur:
            adj_c[a].add(b); adj_c[b].add(a)
        order_idx = sorted(
            range(len(cur)),
            key=lambda i: (len(adj_c[cur[i][0]] & adj_c[cur[i][1]]),
                           len(adj_c[cur[i][0]]) + len(adj_c[cur[i][1]]))
        )
        for i in order_idx:
            if time.time() - t0 >= time_cap:
                break
            trial = peel_deg2(cur[:i] + cur[i + 1:])
            if not trial:
                continue
            rt, et, _ = remap_edges(trial)
            step += 1
            _, _, cat, _ = CTRL.realize_vec_c3(rt, et, starts=quick_starts, seed0=seed0 + 13 * step, max_nfev=220)
            if cat > 1e-3:
                cur = trial
                changed = True
                break
    rc, ec, _ = remap_edges(cur)
    _, _, ca_fin, _ = CTRL.realize_vec_c3(rc, ec, starts=confirm_starts, seed0=seed0 + 99991, max_nfev=700)
    if ca_fin < 1e-3:
        return None, None
    return cur, float(ca_fin)


# --------------------- Core Library Management ---------------------

def load_certified_library(certs_dir):
    lib = []
    cdir = Path(certs_dir)
    if not cdir.is_dir():
        return lib
    for p in sorted(cdir.glob('*.json')):
        try:
            cert = json.loads(p.read_text())
            VER.verify_cert(cert)
            cc = CompiledCore(p.stem, cert['R'], cert['edges'], method=cert['method'])
            if not any(cc.is_iso_to(ex) for ex in lib):
                lib.append(cc)
        except Exception:
            continue
    lib.sort(key=lambda c: (c.R, len(c.edges)))
    return lib


def register_new_cert(cert, lib, certs_dir, tag_prefix, new_certs_log):
    VER.verify_cert(cert)  # STRICT self-check via standalone stdlib verifier!
    cc = CompiledCore(tag_prefix, cert['R'], cert['edges'], method=cert['method'])
    for ex in lib:
        if cc.is_iso_to(ex):
            return ex, False
    cdir = Path(certs_dir)
    cdir.mkdir(parents=True, exist_ok=True)
    p = cdir / f'{tag_prefix}.json'
    k = 1
    while p.exists():
        p = cdir / f'{tag_prefix}_{k}.json'
        k += 1
    cc.name = p.stem
    cert['label'] = p.stem
    p.write_text(json.dumps(cert, separators=(',', ':')))
    lib.append(cc)
    lib.sort(key=lambda c: (c.R, len(c.edges)))
    new_certs_log.append({
        'file': str(p.relative_to(HERE)),
        'R': cert['R'], 'edges': len(cert['edges']),
        'method': cert['method'],
        'rhs': cert.get('exact_summary', {}).get('rhs'),
        'size_kb': round(p.stat().st_size / 1024, 1),
    })
    return cc, True


# --------------------- Main CEGAR loop ---------------------

def run_cegar(m, n,
              time_limit=180.0,
              max_models=5000,
              use_symbreak=True,
              include_star=False,
              force_shared_ab=None,
              min_shared_ab_eq=None,
              max_rays=None,
              exact_rays=None,
              exact_ab_shared_eq=None,
              max_ab_shared_eq=None,
              min_ab_shared_pairs=None,
              certs_dir=None,
              max_lm_extract=6,
              extract_time_cap=10.0,
              certify_extracted=True,
              exact_only=False,
              lm_quick_starts=6,
              lm_deep_starts=48,
              out_path=None,
              run_tag=None,
              sat_conf_budget=None,
              verbose=True):
    t0 = time.time()
    if certs_dir is None:
        certs_dir = HERE / 'certs'
    if run_tag is None:
        run_tag = f'{m}x{n}'

    lib = load_certified_library(certs_dir)
    if verbose:
        print(f"\n=== CEGAR [{run_tag}]: {m}x{n} (prod {m*n}), sb={use_symbreak}, star={include_star}, "
              f"max_rays={max_rays}, exact_rays={exact_rays}, exact_ab={exact_ab_shared_eq}, "
              f"max_ab={max_ab_shared_eq}, min_ab_pairs={min_ab_shared_pairs}, "
              f"exact_only={exact_only}, limit={time_limit}s, preloaded_certs={len(lib)} ===", flush=True)

    tb = time.time()
    cnf, pool, O, E, meta = SB.build_sat_sym(
        m, n, no_dup_bases=True,
        force_shared_ab=force_shared_ab,
        min_shared_ab_eq=min_shared_ab_eq,
        use_symbreak=use_symbreak,
        include_star=include_star,
        max_rays=max_rays,
        exact_rays=exact_rays,
        exact_ab_shared_eq=exact_ab_shared_eq,
        max_ab_shared_eq=max_ab_shared_eq,
        min_ab_shared_pairs=min_ab_shared_pairs,
    )
    build_s = time.time() - tb
    if verbose:
        print(f"  SAT built in {build_s:.2f}s: vars={meta['vars']}, clauses={meta['clauses']} (sym={meta['sym_clauses']})", flush=True)

    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    stats = {
        'models': 0,
        'blocked_exact_4b_slot': 0,
        'blocked_exact_4b_quot': 0,
        'blocked_exact_embed': 0,
        'blocked_exact_mlp': 0,
        'blocked_exact_extracted': 0,
        'blocked_numerical_lm': 0,
        'clauses_exact': 0,
        'clauses_numerical': 0,
        'lm_tested': 0,
        'lm_deep_escalations': 0,
        'lm_cores_extracted': 0,
        'lm_cores_certified': 0,
        'embed_hits_by_core': defaultdict(int),
        'sat_time_sec': 0.0,
        'embed_time_sec': 0.0,
        'mlp_time_sec': 0.0,
        'lm_time_sec': 0.0,
        'cert_time_sec': 0.0,
    }
    min_lm_cost = float('inf')
    r_hist = defaultdict(int)
    ab_hist = defaultdict(int)
    new_certs_log = []
    uncertified_cores = []
    unresolved = []
    found = []
    status = 'TIME_LIMIT'
    num_extracted_done = 0

    def save_checkpoint(cur_status):
        if not out_path:
            return
        res = {
            'tag': run_tag,
            'm': m, 'n': n, 'product': m * n,
            'status': cur_status,
            'exact_only': exact_only,
            'all_blocks_exact': (stats['blocked_numerical_lm'] == 0),
            'constraints': {
                'use_symbreak': use_symbreak,
                'include_star': include_star,
                'force_shared_ab': meta['force_shared_ab'],
                'min_shared_ab_eq': min_shared_ab_eq,
                'max_rays': max_rays,
                'exact_rays': exact_rays,
                'exact_ab_shared_eq': exact_ab_shared_eq,
                'max_ab_shared_eq': max_ab_shared_eq,
                'min_ab_shared_pairs': min_ab_shared_pairs,
            },
            'sat_meta': meta,
            'build_sec': round(build_s, 3),
            'elapsed_sec': round(time.time() - t0, 2),
            'stats': {k: (dict(v) if isinstance(v, defaultdict) else round(v, 3) if isinstance(v, float) else v)
                      for k, v in stats.items()},
            'min_lm_cost': (None if min_lm_cost == float('inf') else float(min_lm_cost)),
            'R_histogram': {str(k): v for k, v in sorted(r_hist.items())},
            'ab_shared_eq_histogram': {str(k): v for k, v in sorted(ab_hist.items())},
            'library_size_final': len(lib),
            'new_certs': new_certs_log,
            'uncertified_cores': uncertified_cores[:20],
            'unresolved_count': len(unresolved),
            'unresolved': unresolved[:20],
            'found_count': len(found),
            'found': found,
        }
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)
        Path(out_path).write_text(json.dumps(res, indent=2))
        return res

    last_ckpt = t0
    S = 3 * (m + n)

    while stats['models'] < max_models and (time.time() - t0) < time_limit:
        ts = time.time()
        if sat_conf_budget is not None:
            solver.conf_budget(sat_conf_budget)
            sat = solver.solve_limited()
        else:
            # Guard long individual SAT calls with adaptive conflict chunks so time_limit is respected!
            sat = None
            while (time.time() - t0) < time_limit:
                solver.conf_budget(30000)
                sat = solver.solve_limited()
                if sat is not None:
                    break
        stats['sat_time_sec'] += time.time() - ts
        if sat is None:
            status = 'SAT_TIMEOUT' if sat_conf_budget is not None else 'TIME_LIMIT'
            break
        if not sat:
            status = 'EXACT_UNSAT' if stats['blocked_numerical_lm'] == 0 else 'NUMERICAL_UNSAT'
            if verbose:
                print(f"  *** [{run_tag}] {status} after {stats['models']} models ({time.time()-t0:.2f}s)! ***", flush=True)
            break

        stats['models'] += 1
        mdl = solver.get_model()
        Om, Em = SB.decode_model(mdl, m, n, O, E)
        s2r, R, edges, bases_rays = CTRL.collapse_classes(Om, Em)
        assert edges is not None, "BUG: self-orthogonal edge in SAT model!"
        r_hist[R] += 1
        ab_eq = sum(1 for p in range(3 * m) for q in range(3 * m, S) if Em[p][q])
        ab_hist[ab_eq] += 1

        slots_of = [[] for _ in range(R)]
        for sl, r in enumerate(s2r):
            slots_of[r].append(sl)

        # ---- Filter A1: Exact slot-level 4-basis 10-ray SOS lemma ----
        viols = find_all_4basis_slot_viols(m, n, Om, Em, cap=40)
        if viols:
            stats['blocked_exact_4b_slot'] += 1
            for (e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1) in viols:
                cl = [-E(e2, e2p), -E(x, xp), -O(z, e0), -O(y, u0), -O(t, e1), -O(w, u1), E(u0, e1)]
                solver.add_clause(cl)
                stats['clauses_exact'] += 1
            if verbose and (stats['models'] <= 5 or stats['models'] % 50 == 0):
                print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d} ab={ab_eq}: "
                      f"EXACT 4b-slot (+{len(viols)} cls) [{time.time()-t0:.1f}s]", flush=True)
            continue

        adj_g, deg_g, tri_deg_g = graph_invariants(R, edges)

        # ---- Filter A2: Exact quotient-level 4-basis 10-ray SOS lemma (catches non-basis tris!) ----
        qviols = find_quotient_4basis_viols(R, edges, adj_g, cap=10)
        if qviols:
            stats['blocked_exact_4b_quot'] += 1
            for req_edges, (u0, e1) in qviols:
                verts_q = sorted({v for e in req_edges for v in e} | {u0, e1})
                mp_q = {v: i for i, v in enumerate(verts_q)}
                ce_q = [(mp_q[a], mp_q[b]) for a, b in req_edges]
                phi_q = verts_q
                # Pick single slot per vertex
                sl_q = [slots_of[r][0] for r in phi_q]
                cl = [-O(sl_q[a], sl_q[b]) for a, b in ce_q if sl_q[a] // 3 != sl_q[b] // 3]
                cl.append(E(sl_q[mp_q[u0]], sl_q[mp_q[e1]]))
                solver.add_clause(cl)
                stats['clauses_exact'] += 1
            if verbose and (stats['models'] <= 10 or stats['models'] % 50 == 0):
                print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d}: EXACT 4b-quot (+{len(qviols)} cls) [{time.time()-t0:.1f}s]", flush=True)
            continue

        # ---- Filter B: Exact certified core library embedding ----
        te = time.time()
        emb_blocked = False
        added_emb = 0
        hit_name = None
        for cc in lib:
            embs = find_core_embeddings(cc, R, adj_g, deg_g, tri_deg_g, cap=6, node_limit=30000)
            if embs:
                hit_name = cc.name
                stats['embed_hits_by_core'][cc.name] += 1
                for phi in embs:
                    cross = choose_best_slots_for_core(cc.edges, phi, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['clauses_exact'] += 1
                    added_emb += 1
                emb_blocked = True
                break
        stats['embed_time_sec'] += time.time() - te
        if emb_blocked:
            stats['blocked_exact_embed'] += 1
            if verbose and (stats['models'] <= 15 or stats['models'] % 50 == 0):
                print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d}: EXACT embed({hit_name}) (+{added_emb} cls) [{time.time()-t0:.1f}s]", flush=True)
            continue

        # ---- Filter C: Exact M_lp Farkas check (pure LP, ~4ms!) ----
        tm = time.time()
        peeled = peel_deg2(edges)
        mlp_cert = None
        if peeled:
            vsp, Rp, elp, adjp, trisp, ntep = CC.normalize_graph(peeled)
            mlp_cert = CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trisp, ntep)
        if mlp_cert is not None:
            min_ed, min_cert = extract_minimal_mlp_core(peeled)
            if min_cert is None:
                min_ed, min_cert = peeled, mlp_cert
            cc_new, is_new = register_new_cert(
                min_cert, lib, certs_dir, f'r4_{run_tag}_mlp_m{stats["models"]}', new_certs_log
            )
            stats['mlp_time_sec'] += time.time() - tm
            stats['blocked_exact_mlp'] += 1
            # Block the extracted core directly AND any additional embeddings!
            vs_m, _, el_m, _, _, _ = CC.normalize_graph(min_ed)
            cross = choose_best_slots_for_core(el_m, vs_m, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cross])
            stats['clauses_exact'] += 1
            extra_embs = find_core_embeddings(cc_new, R, adj_g, deg_g, tri_deg_g, cap=5, node_limit=20000)
            for phi in extra_embs:
                cr = choose_best_slots_for_core(cc_new.edges, phi, slots_of, Om)
                if cr != cross:
                    solver.add_clause([-O(sa, sb) for sa, sb in cr])
                    stats['clauses_exact'] += 1
            if verbose and (is_new or stats['models'] <= 15 or stats['models'] % 25 == 0):
                print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d}: EXACT M_lp core "
                      f"({cc_new.R}v/{len(cc_new.edges)}e, new={is_new}, name={cc_new.name}) [{time.time()-t0:.1f}s]", flush=True)
            continue
        stats['mlp_time_sec'] += time.time() - tm

        # ---- Filter D: Fast vectorized LM realization ----
        tl = time.time()
        stats['lm_tested'] += 1
        ok_s, cs, ca, Vmat = CTRL.realize_vec_c3(
            R, edges, starts=lm_quick_starts, seed0=100 * stats['lm_tested'], max_nfev=300
        )
        if not ok_s and ca < 0.05:
            stats['lm_deep_escalations'] += 1
            ok_s2, cs2, ca2, Vmat2 = CTRL.realize_vec_c3(
                R, edges, starts=lm_deep_starts, seed0=500000 + 100 * stats['lm_tested'], max_nfev=1500
            )
            if ca2 < ca:
                ok_s, cs, ca, Vmat = ok_s2, cs2, ca2, Vmat2
        stats['lm_time_sec'] += time.time() - tl
        if ca < min_lm_cost:
            min_lm_cost = ca

        if ca < 1e-12:
            Vn = Vmat / np.linalg.norm(Vmat, axis=1, keepdims=True)
            ok_g, msg, max_oe, surv = CTRL.verify_game_num(Vn, m, n, bases_rays)
            if ok_g and surv == 0:
                print(f"  !!! [{run_tag}] REALIZED CANDIDATE m={stats['models']} R={R} |E|={len(edges)} "
                      f"strict={ok_s} ca={ca:.2e} max_oe={max_oe:.2e} {msg} !!!", flush=True)
                found.append({
                    'model': stats['models'], 'R': R, 'edges': edges,
                    'bases_rays': [list(b) for b in bases_rays],
                    'strict': bool(ok_s), 'cost': float(ca), 'max_orth_err': max_oe,
                    'surviving_words': surv,
                    'V_re': Vn.real.tolist(), 'V_im': Vn.imag.tolist(),
                })
                status = 'FOUND_CANDIDATE'
                break
            else:
                unresolved.append({
                    'model': stats['models'], 'R': R, 'edges': edges,
                    'bases_rays': [list(b) for b in bases_rays],
                    'cost': float(ca), 'msg': msg,
                })
                rep = [slots_of[r][0] for r in range(R)]
                if exact_only:
                    status = 'INCOMPLETE_UNRESOLVED'
                    break
                solver.add_clause([-O(rep[a], rep[b]) for a, b in edges if rep[a] // 3 != rep[b] // 3]
                                  + [E(rep[a], rep[b]) for a, b in itertools.combinations(range(R), 2)])
                stats['blocked_numerical_lm'] += 1
                stats['clauses_numerical'] += 1
                continue

        if ca < 1e-2:
            print(f"  [!] [{run_tag}] UNRESOLVED near-miss m={stats['models']} R={R} |E|={len(edges)} ca={ca:.3e}", flush=True)
            unresolved.append({
                'model': stats['models'], 'R': R, 'edges': edges,
                'bases_rays': [list(b) for b in bases_rays],
                'cost': float(ca),
            })
            if exact_only:
                status = 'INCOMPLETE_UNRESOLVED'
                break
            rep = [slots_of[r][0] for r in range(R)]
            solver.add_clause([-O(rep[a], rep[b]) for a, b in edges if rep[a] // 3 != rep[b] // 3])
            stats['blocked_numerical_lm'] += 1
            stats['clauses_numerical'] += 1
            continue

        # ---- Filter E: LM failure -> optionally extract minimal core & certify EXACTLY! ----
        should_extract = (exact_only or num_extracted_done < max_lm_extract) and (time.time() - t0 < time_limit - 5.0)
        certified_now = False
        if should_extract and peeled:
            tc = time.time()
            num_extracted_done += 1
            min_ed, min_ca = extract_minimal_lm_core(
                peeled, seed0=9000 + 37 * stats['models'],
                quick_starts=3, confirm_starts=20, time_cap=extract_time_cap
            )
            if min_ed is not None:
                stats['lm_cores_extracted'] += 1
                vs_m, Rm, el_m, _, _, _ = CC.normalize_graph(min_ed)
                cert = None
                if certify_extracted:
                    cert = CC.certify_core(min_ed, try_qab=exact_only, verbose=False,
                                           label=f'r4_{run_tag}_c{stats["lm_cores_extracted"]}')
                if cert is not None:
                    stats['lm_cores_certified'] += 1
                    cc_new, is_new = register_new_cert(
                        cert, lib, certs_dir,
                        f'r4_{run_tag}_{cert["method"]}_{Rm}v_{len(el_m)}e',
                        new_certs_log
                    )
                    cross = choose_best_slots_for_core(el_m, vs_m, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['clauses_exact'] += 1
                    extra_embs = find_core_embeddings(cc_new, R, adj_g, deg_g, tri_deg_g, cap=5, node_limit=20000)
                    for phi in extra_embs:
                        cr = choose_best_slots_for_core(cc_new.edges, phi, slots_of, Om)
                        if cr != cross:
                            solver.add_clause([-O(sa, sb) for sa, sb in cr])
                            stats['clauses_exact'] += 1
                    stats['blocked_exact_extracted'] += 1
                    certified_now = True
                    if verbose:
                        print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d} ca={ca:.3f}: "
                              f"NEW EXACT CORE ({Rm}v/{len(el_m)}e, {cert['method']}, new={is_new}, cls_len={len(cross)}) "
                              f"[cert {time.time()-tc:.1f}s, tot {time.time()-t0:.1f}s]", flush=True)
                else:
                    uncertified_cores.append({
                        'model': stats['models'], 'R': Rm, 'edges': len(el_m),
                        'lm_cost': min_ca, 'cedges': [list(e) for e in min_ed],
                    })
                    if not exact_only:
                        # Still block the smaller minimal core numerically!
                        cross = choose_best_slots_for_core(el_m, vs_m, slots_of, Om)
                        solver.add_clause([-O(sa, sb) for sa, sb in cross])
                        stats['blocked_numerical_lm'] += 1
                        stats['clauses_numerical'] += 1
                        certified_now = True  # handled (numerically)
                        if verbose:
                            print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d} ca={ca:.3f}: "
                                  f"num core ({Rm}v/{len(el_m)}e, cert=None) [{time.time()-tc:.1f}s]", flush=True)
            stats['cert_time_sec'] += time.time() - tc

        if not certified_now:
            if exact_only:
                # Try certifying full peeled graph directly before giving up!
                tc = time.time()
                cert = CC.certify_core(peeled if peeled else edges, try_qab=True, verbose=False,
                                       label=f'r4_{run_tag}_full_m{stats["models"]}')
                stats['cert_time_sec'] += time.time() - tc
                if cert is not None:
                    use_ed = peeled if peeled else edges
                    vs_m, Rm, el_m, _, _, _ = CC.normalize_graph(use_ed)
                    cc_new, _ = register_new_cert(cert, lib, certs_dir, f'r4_{run_tag}_full_{Rm}v', new_certs_log)
                    cross = choose_best_slots_for_core(el_m, vs_m, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['blocked_exact_extracted'] += 1
                    stats['clauses_exact'] += 1
                    continue
                status = 'INCOMPLETE_UNCERTIFIED'
                break
            use_ed = peeled if peeled else edges
            vs_p, _, el_p, _, _, _ = CC.normalize_graph(use_ed)
            cross = choose_best_slots_for_core(el_p, vs_p, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cross])
            stats['blocked_numerical_lm'] += 1
            stats['clauses_numerical'] += 1
            if verbose and (stats['lm_tested'] <= 15 or stats['lm_tested'] % 25 == 0):
                print(f"  m={stats['models']:4d} R={R:2d} |E|={len(edges):2d} peel={len(use_ed):2d} "
                      f"ca={ca:.3f} (exact={stats['blocked_exact_4b_slot']+stats['blocked_exact_4b_quot']+stats['blocked_exact_embed']+stats['blocked_exact_mlp']+stats['blocked_exact_extracted']}, "
                      f"num={stats['blocked_numerical_lm']}, lib={len(lib)}) [{time.time()-t0:.1f}s]", flush=True)

        if time.time() - last_ckpt > 20.0:
            save_checkpoint('RUNNING')
            last_ckpt = time.time()

    solver.delete()
    res = save_checkpoint(status)
    if verbose:
        tot_ex = (stats['blocked_exact_4b_slot'] + stats['blocked_exact_4b_quot']
                  + stats['blocked_exact_embed'] + stats['blocked_exact_mlp']
                  + stats['blocked_exact_extracted'])
        print(f"  DONE [{run_tag}]: status={status}, models={stats['models']}, exact_blocks={tot_ex} "
              f"(4b_sl={stats['blocked_exact_4b_slot']}, 4b_q={stats['blocked_exact_4b_quot']}, "
              f"emb={stats['blocked_exact_embed']}, mlp={stats['blocked_exact_mlp']}, "
              f"ext={stats['blocked_exact_extracted']}), num_lm={stats['blocked_numerical_lm']}, "
              f"min_cost={min_lm_cost if min_lm_cost < 1e9 else None}, "
              f"unres={len(unresolved)}, found={len(found)}, lib={len(lib)}, "
              f"elapsed={time.time()-t0:.1f}s", flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int)
    ap.add_argument('n', type=int)
    ap.add_argument('--time-limit', type=float, default=180.0)
    ap.add_argument('--max-models', type=int, default=5000)
    ap.add_argument('--no-symbreak', action='store_true')
    ap.add_argument('--star', action='store_true')
    ap.add_argument('--force-shared', type=int, default=-1, help='1=True, 0=False, -1=auto(True for 5x8)')
    ap.add_argument('--min-ab-eq', type=int, default=None)
    ap.add_argument('--max-rays', type=int, default=None)
    ap.add_argument('--exact-rays', type=int, default=None)
    ap.add_argument('--exact-ab-eq', type=int, default=None)
    ap.add_argument('--max-ab-eq', type=int, default=None)
    ap.add_argument('--min-ab-pairs', type=int, default=None)
    ap.add_argument('--max-extract', type=int, default=6)
    ap.add_argument('--extract-cap', type=float, default=10.0)
    ap.add_argument('--no-certify', action='store_true')
    ap.add_argument('--exact-only', action='store_true')
    ap.add_argument('--quick-starts', type=int, default=6)
    ap.add_argument('--deep-starts', type=int, default=48)
    ap.add_argument('--certs-dir', default=str(HERE / 'certs'))
    ap.add_argument('--out', default=None)
    ap.add_argument('--tag', default=None)
    args = ap.parse_args()

    fs = None if args.force_shared == -1 else bool(args.force_shared)
    min_ab = args.min_ab_eq
    if min_ab is None and args.m == 5 and args.n == 8 and (fs is None or fs) and args.exact_ab_eq is None and args.max_ab_eq is None:
        min_ab = 2

    run_cegar(
        args.m, args.n,
        time_limit=args.time_limit,
        max_models=args.max_models,
        use_symbreak=not args.no_symbreak,
        include_star=args.star,
        force_shared_ab=fs,
        min_shared_ab_eq=min_ab,
        max_rays=args.max_rays,
        exact_rays=args.exact_rays,
        exact_ab_shared_eq=args.exact_ab_eq,
        max_ab_shared_eq=args.max_ab_eq,
        min_ab_shared_pairs=args.min_ab_pairs,
        certs_dir=args.certs_dir,
        max_lm_extract=args.max_extract,
        extract_time_cap=args.extract_cap,
        certify_extracted=not args.no_certify,
        exact_only=args.exact_only,
        lm_quick_starts=args.quick_starts,
        lm_deep_starts=args.deep_starts,
        out_path=args.out,
        run_tag=args.tag,
    )


if __name__ == '__main__':
    main()
