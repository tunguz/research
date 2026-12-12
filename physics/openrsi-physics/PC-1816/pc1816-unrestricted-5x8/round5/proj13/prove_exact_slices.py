#!/usr/bin/env python3
"""Exact proof generator for ray-indexed C^3 UNSAT theorems with backward-trimmed LRAT
(hinted RUP) certificates replayable in stock stdlib Python 3.9 (zero solver trust!).

Supported exact theorem modes:
  1. 'ks_uncond': No C^3-realizable C4-free graph on R distinct rays with every vertex in
     >= 1 triangle and deg(v) >= 3 is 01-uncolorable (Kochen-Specker).
     Together with exact peeling induction (delete 0-triangle vertices via f(v)=0, delete
     deg-2 vertices of 1 triangle via f(v)=1-f(a)-f(b)), closing R=3..R_KS proves NO
     C^3 Kochen-Specker set — hence NO projective-both-sides two-qutrit pseudo-telepathy
     game at |Phi_3> of ANY shape (m, n), EVEN WITH REPEATED BASES — uses <= R_KS rays!
  2. 'onb_pack': No k pairwise distinct orthonormal bases in C^3 fit on R distinct rays.
     Uses `pure_tri_edges=True` (sound: dropping non-triangle edges preserves all k
     triangles, C4-freeness, 2-zero rule, 4-basis lemma, and C^3-realizability).
     Monotonicity: closing (k, R) implies (k, R') UNSAT for all R' <= R.
  3. 'ks_k': No C^3-realizable C4-free graph on R distinct rays with >= k triangles is
     01-uncolorable (keeps ALL edges, `pure_tri_edges=False`).

Supports exact binary cube-and-conquer trees (splitting on literal `lit` vs `-lit`)
for harder slices such as R_KS = 16, 17 and (k=12, R=18), (k=13, R=19, 20)!
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import gzip
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'round4' / 'proj13'))

import drup_to_lrat as D2L
import certify_core as CC
import run_control_5x9 as CTRL
import cegar_proj13 as CG


# --------------------- Deterministic pure-Python CNF spec ---------------------
# (Mirrored identically in standalone stdlib `verify_round5.py` with zero shared imports.)

def atleast_sinz(lits, k, new_var):
    """Exact sound & complete Sinz sequential counter for sum(lits) >= k."""
    n = len(lits)
    if k <= 0:
        return []
    if k > n:
        return [[]]
    s = {}
    cls = []
    for i in range(n):
        xi = lits[i]
        m = min(i + 1, k)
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
    """Exact logically-equivalent reduced CNF for xs <=_lex ys (False < True)."""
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


def build_ray_cnf(R, mode, k_min=None, include_star=False):
    """Deterministic base CNF builder matching `verify_round5.py` clause-for-clause!"""
    assert mode in ('ks_uncond', 'onb_pack', 'ks_k')
    assert R >= 3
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
    # 1. Triangle definitions
    for a, b, c in tris_all:
        tv = tmap[(a, b, c)]
        cls.append([-tv, e(a, b)])
        cls.append([-tv, e(a, c)])
        cls.append([-tv, e(b, c)])
        if mode != 'onb_pack':
            cls.append([tv, -e(a, b), -e(a, c), -e(b, c)])
        else:
            # Keeping the reverse direction too lets 2zero / 4basis use t(a,b,c) safely!
            cls.append([tv, -e(a, b), -e(a, c), -e(b, c)])

    # 2. Pure triangle edges (only for 'onb_pack')
    if mode == 'onb_pack':
        for u, v in edges_all:
            cls.append([-e(u, v)] + [t(u, v, w) for w in range(R) if w != u and w != v])

    # 3. C4-freeness
    for a, b, c, d in itertools.combinations(range(R), 4):
        cls.append([-e(a, b), -e(b, c), -e(c, d), -e(d, a)])
        cls.append([-e(a, b), -e(b, d), -e(d, c), -e(c, a)])
        cls.append([-e(a, c), -e(c, b), -e(b, d), -e(d, a)])

    # 4. Mode-specific base constraints
    if mode == 'ks_uncond':
        for v in range(R):
            others = [x for x in range(R) if x != v]
            cls.append([t(v, a, b) for a, b in itertools.combinations(others, 2)])
        for v in range(R):
            nbs = [e(v, u) for u in range(R) if u != v]
            cls.extend(atleast_sinz(nbs, 3, new_var))
    else:
        assert k_min is not None and k_min >= 1
        tvars = [tmap[tr] for tr in tris_all]
        cls.extend(atleast_sinz(tvars, k_min, new_var))

    # 5. Sound S_R lex-leader symmetry breaking on order = [(0,1),(0,2),(1,2), ...]
    order = [(0, 1), (0, 2), (1, 2)] + [p for p in edges_all if p not in ((0, 1), (0, 2), (1, 2))]
    xs = [-e(u, v) for u, v in order]
    gens = [(u, u + 1) for u in range(R - 1)]
    if include_star:
        gens += [(0, u) for u in range(3, R)]
    for u, v in gens:
        def sw(x, u=u, v=v):
            return v if x == u else (u if x == v else x)
        ys = [-e(sw(a), sw(b)) for a, b in order]
        cls.extend(lex_leq_red(xs, ys, new_var))

    # Since every feasible graph has >= 1 triangle, global S_R lex-min has triangle (0, 1, 2)
    cls.append([e(0, 1)])
    cls.append([e(0, 2)])
    cls.append([e(1, 2)])
    return cls, nv[0], emap, tmap, edges_all, tris_all


def lemma_to_clause(lem, emap, tmap, core_registry):
    def e(u, v):
        return emap[(u, v)] if u < v else emap[(v, u)]
    def t(a, b, c):
        return tmap[tuple(sorted((a, b, c)))]
    kind = lem['kind']
    if kind == '2zero':
        t1, t2, (a1, b1), (a2, b2) = lem['t1'], lem['t2'], lem['e1'], lem['e2']
        return [-t(*t1), -t(*t2), -e(a1, b1), -e(a2, b2)]
    elif kind == '4basis':
        b0, b1, b2, b3 = lem['b0'], lem['b1'], lem['b2'], lem['b3']
        e0, e1, e2 = b0
        u0, u1, e2p = b1
        x, y, z = b2
        xp, w, tt = b3
        assert e2 == e2p and x == xp and u0 != e1
        # Deduplicate literals preserving order
        raw = [-t(*b0), -t(*b1), -t(*b2), -t(*b3), -e(z, e0), -e(y, u0), -e(tt, e1), -e(w, u1)]
        out = []
        for l in raw:
            if l not in out:
                out.append(l)
        return out
    elif kind == '01col':
        f = lem['f']
        ones = [v for v, fv in enumerate(f) if fv == 1]
        zeros = [v for v, fv in enumerate(f) if fv == 0]
        return ([e(u, v) for u, v in itertools.combinations(ones, 2)]
                + [t(a, b, c) for a, b, c in itertools.combinations(zeros, 3)])
    elif kind == 'core':
        cid = lem['core_id']
        phi = lem['phi']
        c_edges = core_registry[cid]['edges']
        out = []
        seen = set()
        for a, b in c_edges:
            lit = -e(phi[a], phi[b])
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        return out
    raise ValueError(f"unknown lemma kind {kind}")


# --------------------- Static DRUP -> LRAT compiler for a leaf ---------------------

def compile_leaf_lrat(base_cls, cube_lits, lemmas, emap, tmap, core_registry, prefer_solver='glucose42', verbose=False):
    """Run a single-shot pure-DRUP solve on `base_cls + [[l] for l in cube_lits] + lemma_cls`,
    compile to backward-trimmed LRAT, and prune all unused lemmas!"""
    fixed_cls = list(base_cls) + [[l] for l in cube_lits]
    lem_cls = [lemma_to_clause(lm, emap, tmap, core_registry) for lm in lemmas]
    full_cls = fixed_cls + lem_cls

    drup = None
    used_solver = None
    order_solvers = [prefer_solver, 'cadical195' if prefer_solver == 'glucose42' else 'glucose42']
    for sname in order_solvers:
        t0 = time.time()
        try:
            with Solver(name=sname, bootstrap_with=full_cls, with_proof=True) as s:
                if sname == 'cadical195':
                    s.configure({
                        'elim': 0, 'block': 0, 'cover': 0, 'decompose': 0,
                        'ternary': 0, 'factor': 0, 'vivify': 0, 'sweep': 0,
                        'congruence': 0, 'probe': 0, 'condition': 0, 'subsume': 0,
                    })
                sat = s.solve()
                assert not sat, f"BUG: leaf became SAT under {sname}!"
                drup = s.get_proof()
                used_solver = sname
            t_solve = time.time() - t0
            tc = time.time()
            lrat = D2L.compile_drup_to_lrat(full_cls, drup, verbose=False)
            t_comp = time.time() - tc
            kept_lemmas, new_steps = D2L.prune_unused_lemmas(len(fixed_cls), lemmas, lrat)
            if verbose:
                print(f"    [leaf {sname}] cube={cube_lits} solve={t_solve:.2f}s compile={t_comp:.2f}s "
                      f"lemmas={len(lemmas)}->{len(kept_lemmas)} steps={lrat['raw_adds']}->{len(new_steps)}", flush=True)
            return {
                'kind': 'leaf',
                'solver': used_solver,
                'lemmas': kept_lemmas,
                'lrat_steps': new_steps,
                'raw_adds': lrat['raw_adds'],
            }
        except RuntimeError as ex:
            if verbose:
                print(f"    [leaf {sname}] RUP error ({ex}), trying fallback...", flush=True)
            continue
    raise RuntimeError("Failed to compile pure-RUP LRAT proof with all solvers!")


# --------------------- Iterative CEGAR lemma collector for a cube ---------------------

def collect_lemmas_and_prove(R, mode, k_min=None, include_star=False,
                             cube_lits=(), time_limit=120.0,
                             certs_dir=None, core_lib=None, core_registry=None,
                             certify_lm=True, prefer_solver='glucose42', verbose=True):
    """Collect exact sound lemmas until UNSAT (or return realized witness if SAT!),
    then compile a backward-trimmed LRAT proof."""
    t0 = time.time()
    base_cls, nvars, emap, tmap, edges_all, tris_all = build_ray_cnf(R, mode, k_min=k_min, include_star=include_star)
    def e(u, v):
        return emap[(u, v)] if u < v else emap[(v, u)]

    if core_registry is None:
        core_registry = {}
    if core_lib is None:
        core_lib = []

    lemmas = []
    seen_lem_cls = set()

    def add_lemma(lem, solver):
        cl = lemma_to_clause(lem, emap, tmap, core_registry)
        key = frozenset(cl)
        if key in seen_lem_cls:
            return False
        seen_lem_cls.add(key)
        lemmas.append(lem)
        solver.add_clause(cl)
        return True

    def register_core(cert, name_hint):
        cc = CG.CompiledCore(name_hint, cert['R'], cert['edges'], method=cert['method'])
        for ex in core_lib:
            if cc.is_iso_to(ex):
                return ex.name, ex
        cdir = Path(certs_dir)
        cdir.mkdir(parents=True, exist_ok=True)
        cid = name_hint
        p = cdir / f'{cid}.json'
        idx = 1
        while p.exists() or cid in core_registry:
            cid = f'{name_hint}_{idx}'
            p = cdir / f'{cid}.json'
            idx += 1
        cert['label'] = cid
        p.write_text(json.dumps(cert, separators=(',', ':')))
        cc.name = cid
        core_lib.append(cc)
        core_lib.sort(key=lambda c: (c.R, len(c.edges)))
        core_registry[cid] = cert
        return cid, cc

    init_cls = list(base_cls) + [[l] for l in cube_lits]
    with Solver(name='cadical195', bootstrap_with=init_cls) as s:
        counts = {'it': 0, '2zero': 0, '4basis': 0, '01col': 0, 'embed': 0, 'mlp': 0, 'sdp': 0}
        while time.time() - t0 < time_limit:
            s.conf_budget(50000)
            r = s.solve_limited()
            if r is None:
                continue
            if r is False:
                if verbose:
                    print(f"  [{mode} R={R} k={k_min} cube={list(cube_lits)}] UNSAT in {time.time()-t0:.2f}s {counts}, compiling LRAT...", flush=True)
                leaf = compile_leaf_lrat(base_cls, cube_lits, lemmas, emap, tmap, core_registry,
                                         prefer_solver=prefer_solver, verbose=verbose)
                return 'UNSAT', leaf, counts
            counts['it'] += 1
            ms = {l for l in s.get_model() if l > 0}
            el = [(u, v) for u, v in edges_all if emap[(u, v)] in ms]
            adj = [set() for _ in range(R)]
            for u, v in el:
                adj[u].add(v)
                adj[v].add(u)
            tris_l = [(a, b, c) for a, b, c in tris_all if b in adj[a] and c in adj[a] and c in adj[b]]

            # 1. Exact 3x3 unitary 2-zero rule on disjoint triangles
            added = 0
            for t1, t2 in itertools.combinations(tris_l, 2):
                if set(t1) & set(t2):
                    continue
                cr = [(a, b) for a in t1 for b in t2 if b in adj[a]]
                if len(cr) >= 2:
                    if add_lemma({'kind': '2zero', 't1': list(t1), 't2': list(t2),
                                  'e1': list(cr[0]), 'e2': list(cr[1])}, s):
                        added += 1
            if added:
                counts['2zero'] += 1
                continue

            # 2. Exact 4-basis 10-ray SOS lemma (u0 != e1 since all R vertices are distinct rays!)
            sh = [(t1, t2, next(iter(set(t1) & set(t2))))
                  for t1, t2 in itertools.combinations(tris_l, 2) if len(set(t1) & set(t2)) == 1]
            for t0_, t1_, e2 in sh:
                r0 = [v for v in t0_ if v != e2]
                r1 = [v for v in t1_ if v != e2]
                for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
                    for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                        for t2_, t3_, x in sh:
                            r2 = [v for v in t2_ if v != x]
                            r3 = [v for v in t3_ if v != x]
                            for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                                if not (e0 in adj[z] and u0 in adj[y]):
                                    continue
                                for w, tt in ((r3[0], r3[1]), (r3[1], r3[0])):
                                    if e1 in adj[tt] and u1 in adj[w]:
                                        lem = {'kind': '4basis',
                                               'b0': [e0, e1, e2], 'b1': [u0, u1, e2],
                                               'b2': [x, y, z], 'b3': [x, w, tt]}
                                        if add_lemma(lem, s):
                                            added += 1
            if added:
                counts['4basis'] += 1
                continue

            # 3. For KS modes: exact 01-coloring check (maximal independent set -> shorter clause!)
            if mode in ('ks_uncond', 'ks_k'):
                with Solver(name='minisat22') as cs:
                    for u, v in el:
                        cs.add_clause([-(u + 1), -(v + 1)])
                    for a, b, c in tris_l:
                        cs.add_clause([a + 1, b + 1, c + 1])
                    if cs.solve():
                        cms = {l for l in cs.get_model() if l > 0}
                        f = [1 if (v + 1) in cms else 0 for v in range(R)]
                        for v in range(R):
                            if f[v] == 0 and all(f[u] == 0 for u in adj[v]):
                                f[v] = 1
                        ok_add = add_lemma({'kind': '01col', 'f': f}, s)
                        assert ok_add, "BUG: repeated 01-coloring!"
                        counts['01col'] += 1
                        continue

            # 4. Certified core library embedding
            adj_g, deg_g, tdeg_g = CG.graph_invariants(R, el)
            for cc in core_lib:
                embs = CG.find_core_embeddings(cc, R, adj_g, deg_g, tdeg_g, cap=6, node_limit=15000)
                if embs:
                    for phi in embs:
                        if add_lemma({'kind': 'core', 'core_id': cc.name, 'phi': phi}, s):
                            added += 1
                    break
            if added:
                counts['embed'] += 1
                continue

            # 5. Exact M_lp check (+ shrink to minimal M_lp core!)
            peeled = CG.peel_deg2(el)
            if peeled:
                vsp, Rp, elp, adjp, trisp, ntep = CC.normalize_graph(peeled)
                mc = CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trisp, ntep)
                if mc is not None:
                    min_ed, min_cert = CG.extract_minimal_mlp_core(peeled)
                    if min_cert is None:
                        min_ed, min_cert = peeled, mc
                    vsm, Rm, elm, _, _, _ = CC.normalize_graph(min_ed)
                    cid, cc_obj = register_core(min_cert, f'r5_{mode}_mlp_{Rm}v_{len(elm)}e')
                    # Register exact embedding (if iso to existing, re-find embedding!)
                    embs = CG.find_core_embeddings(cc_obj, R, adj_g, deg_g, tdeg_g, cap=6, node_limit=20000)
                    assert embs, f"BUG: newly certified core {cid} failed to re-embed!"
                    for phi in embs:
                        add_lemma({'kind': 'core', 'core_id': cid, 'phi': phi}, s)
                    counts['mlp'] += 1
                    continue

            # 6. Vectorized LM check (see if genuinely realizable in C^3!)
            vs, Rn, eln, _, _, _ = CC.normalize_graph(el)
            ok_s, cs_cost, ca_cost, Vmat = CTRL.realize_vec_c3(Rn, eln, starts=24, seed0=100 * counts['it'], max_nfev=800)
            if ok_s:
                return 'REALIZED', {
                    'R': R, 'mode': mode, 'k_min': k_min, 'edges': [list(p) for p in el],
                    'tris': [list(tr) for tr in tris_l], 'cost': float(cs_cost),
                    'orig_verts': vs,
                    'V_re': Vmat.real.tolist(), 'V_im': Vmat.imag.tolist(),
                }, counts

            # 7. Unrealizable under LM -> shrink & certify via M_sdp / regamma_sdp / regamma_qab_sdp!
            if not certify_lm:
                return 'UNCERTIFIED', {'edges': el, 'ca': float(ca_cost)}, counts
            med, _ = CG.extract_minimal_lm_core(peeled if peeled else el, seed0=777 + counts['it'],
                                                quick_starts=4, confirm_starts=20, time_cap=8.0)
            target_ed = med if med is not None else (peeled if peeled else el)
            cert = CC.certify_core(target_ed, try_qab=True, verbose=False, label=f'r5_{mode}_sdp')
            if cert is None and med is not None:
                cert = CC.certify_core(peeled if peeled else el, try_qab=True, verbose=False, label=f'r5_{mode}_sdpfull')
                target_ed = peeled if peeled else el
            if cert is None:
                if verbose:
                    print(f"  [!] Could not certify core ({len(target_ed)}e, ca={ca_cost:.4f})!", flush=True)
                return 'UNCERTIFIED', {'edges': [list(p) for p in target_ed], 'ca': float(ca_cost)}, counts
            cid, cc_obj = register_core(cert, f'r5_{mode}_{cert["method"]}_{cert["R"]}v_{len(cert["edges"])}e')
            embs = CG.find_core_embeddings(cc_obj, R, adj_g, deg_g, tdeg_g, cap=6, node_limit=30000)
            assert embs, f"BUG: newly certified SDP core {cid} failed to re-embed!"
            for phi in embs:
                add_lemma({'kind': 'core', 'core_id': cid, 'phi': phi}, s)
            counts['sdp'] += 1
            if verbose:
                print(f"    + certified core {cid} ({cert['R']}v/{len(cert['edges'])}e, {cert['method']}, rhs={cert.get('exact_summary',{}).get('rhs')})", flush=True)

    return 'TIMEOUT', None, counts


def load_core_library(certs_dir, seed_r4=True):
    reg = {}
    lib = []
    # Optionally pre-seed with round4/proj13/certs in read-only fashion? Better: only save into round5/proj13/certs
    # any core actually referenced by a proof so round5/proj13/ is 100% self-contained!
    cdir = Path(certs_dir)
    cdir.mkdir(parents=True, exist_ok=True)
    for p in sorted(cdir.glob('*.json')):
        cert = json.loads(p.read_text())
        cc = CG.CompiledCore(p.stem, cert['R'], cert['edges'], method=cert['method'])
        if not any(cc.is_iso_to(ex) for ex in lib):
            lib.append(cc)
            reg[p.stem] = cert
    lib.sort(key=lambda c: (c.R, len(c.edges)))
    return lib, reg


def save_proof_gz(path, payload):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(payload, separators=(',', ':')).encode('utf-8')
    with gzip.open(path, 'wb', compresslevel=6) as f:
        f.write(raw)
    return path.stat().st_size


def prove_with_cube_tree(R, mode, k_min=None, include_star=False, split_edges=(),
                         time_per_leaf=90.0, certs_dir=None, core_lib=None, core_registry=None,
                         prefer_solver='glucose42', verbose=True):
    """Build an exact binary branching tree over `split_edges = [(u1,v1), (u2,v2), ...]`,
    with a compiled trimmed LRAT proof at every leaf."""
    _, _, emap, _, _, _ = build_ray_cnf(R, mode, k_min=k_min, include_star=include_star)
    split_lits = [emap[(min(u, v), max(u, v))] for u, v in split_edges]

    def rec(idx, cube_lits):
        if idx == len(split_lits):
            st, data, cnts = collect_lemmas_and_prove(
                R, mode, k_min=k_min, include_star=include_star, cube_lits=cube_lits,
                time_limit=time_per_leaf, certs_dir=certs_dir,
                core_lib=core_lib, core_registry=core_registry,
                prefer_solver=prefer_solver, verbose=verbose,
            )
            if st != 'UNSAT':
                return st, data, cnts
            return 'UNSAT', data, cnts
        lit = split_lits[idx]
        # True branch first, False branch second
        s1, d1, c1 = rec(idx + 1, list(cube_lits) + [lit])
        if s1 != 'UNSAT':
            return s1, d1, c1
        s2, d2, c2 = rec(idx + 1, list(cube_lits) + [-lit])
        if s2 != 'UNSAT':
            return s2, d2, c2
        merged = {k: c1[k] + c2[k] for k in c1}
        return 'UNSAT', {'kind': 'branch', 'lit': lit, 'edge': list(split_edges[idx]),
                         'pos': d1, 'neg': d2}, merged

    return rec(0, [])


def collect_referenced_cores(node, out_set):
    if node['kind'] == 'leaf':
        for lm in node['lemmas']:
            if lm['kind'] == 'core':
                out_set.add(lm['core_id'])
    elif node['kind'] == 'branch':
        collect_referenced_cores(node['pos'], out_set)
        collect_referenced_cores(node['neg'], out_set)


def count_tree_stats(node):
    if node['kind'] == 'leaf':
        lk = {}
        for lm in node['lemmas']:
            lk[lm['kind']] = lk.get(lm['kind'], 0) + 1
        return 1, len(node['lrat_steps']), len(node['lemmas']), lk
    l1, s1, m1, k1 = count_tree_stats(node['pos'])
    l2, s2, m2, k2 = count_tree_stats(node['neg'])
    km = dict(k1)
    for k, v in k2.items():
        km[k] = km.get(k, 0) + v
    return l1 + l2, s1 + s2, m1 + m2, km


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('suite', choices=['ks_low', 'ks_16', 'onb_7to11', 'onb_12to13', 'ks_k_slices', 'single'])
    ap.add_argument('--mode', default='ks_uncond')
    ap.add_argument('--R', type=int, default=15)
    ap.add_argument('--k', type=int, default=None)
    ap.add_argument('--star', action='store_true')
    ap.add_argument('--splits', default='', help='e.g. "0-4,0-5"')
    ap.add_argument('--time-limit', type=float, default=120.0)
    ap.add_argument('--solver', default='glucose42')
    ap.add_argument('--certs-dir', default=str(HERE / 'certs'))
    ap.add_argument('--proofs-dir', default=str(HERE / 'proofs'))
    args = ap.parse_args()

    certs_dir = Path(args.certs_dir)
    proofs_dir = Path(args.proofs_dir)
    lib, reg = load_core_library(certs_dir)
    summary = []
    witnesses = []

    def run_and_save(tag, R, mode, k_min=None, star=False, splits=(), tlim=120.0, solver=args.solver):
        t0 = time.time()
        st, data, cnts = prove_with_cube_tree(
            R, mode, k_min=k_min, include_star=star, split_edges=splits,
            time_per_leaf=tlim, certs_dir=certs_dir, core_lib=lib, core_registry=reg,
            prefer_solver=solver, verbose=True,
        )
        dt = round(time.time() - t0, 2)
        if st == 'UNSAT':
            ref_cores = set()
            collect_referenced_cores(data, ref_cores)
            n_leaves, n_steps, n_lems, lkinds = count_tree_stats(data)
            payload = {
                'format': 'proj13_ray_lrat_v1',
                'tag': tag,
                'mode': mode,
                'R': R,
                'k_min': k_min,
                'include_star': bool(star),
                'referenced_cores': sorted(ref_cores),
                'tree': data,
                'gen_counts': cnts,
                'gen_sec': dt,
            }
            out_p = proofs_dir / f'{tag}.json.gz'
            sz = save_proof_gz(out_p, payload)
            row = {'tag': tag, 'status': 'EXACT_UNSAT', 'R': R, 'k_min': k_min, 'mode': mode,
                   'leaves': n_leaves, 'lrat_steps': n_steps, 'kept_lemmas': n_lems,
                   'lemma_kinds': lkinds, 'ref_cores': sorted(ref_cores),
                   'size_kb': round(sz / 1024, 1), 'gen_sec': dt}
            print(f"==> SAVED {out_p.name}: {row['size_kb']} KB, {n_leaves} leaf(s), "
                  f"{n_steps} LRAT steps, {n_lems} kept lemmas ({lkinds}) [{dt}s]", flush=True)
            summary.append(row)
        elif st == 'REALIZED':
            data['tag'] = tag
            witnesses.append(data)
            row = {'tag': tag, 'status': 'REALIZED_WITNESS', 'R': R, 'k_min': k_min,
                   'edges': len(data['edges']), 'tris': len(data['tris']), 'cost': data['cost'], 'gen_sec': dt}
            print(f"==> WITNESS {tag}: R={R} k={len(data['tris'])} |E|={len(data['edges'])} cost={data['cost']:.2e} [{dt}s]", flush=True)
            summary.append(row)
        else:
            row = {'tag': tag, 'status': st, 'R': R, 'k_min': k_min, 'gen_sec': dt, 'counts': cnts}
            print(f"==> {tag}: {st} [{dt}s]", flush=True)
            summary.append(row)

    if args.suite == 'ks_low':
        for R in range(3, 16):
            run_and_save(f'ks_uncond_R{R:02d}', R, 'ks_uncond', star=(R >= 13), tlim=60.0)
        (HERE / 'results' / 'summary_ks_low.json').write_text(json.dumps(summary, indent=2))
    elif args.suite == 'ks_16':
        # Cube-and-conquer on R=16 using e(0,4), e(0,5) (splits d0=3, d0=4, d0>=5!)
        run_and_save('ks_uncond_R16', 16, 'ks_uncond', star=True, splits=[(0, 4), (0, 5)], tlim=90.0)
        (HERE / 'results' / 'summary_ks_16.json').write_text(json.dumps(summary, indent=2))
    elif args.suite == 'onb_7to11':
        for k, r_list in [(7, [12, 13]), (8, [13, 14, 15]), (9, [14, 15, 16]),
                          (10, [15, 16, 17]), (11, [16, 17, 18])]:
            for R in r_list:
                run_and_save(f'onb_k{k:02d}_R{R:02d}', R, 'onb_pack', k_min=k, star=False, tlim=90.0)
        (HERE / 'results' / 'summary_onb_7to11.json').write_text(json.dumps(summary, indent=2))
        if witnesses:
            (HERE / 'results' / 'witnesses_onb_7to11.json').write_text(json.dumps(witnesses, indent=2))
    elif args.suite == 'onb_12to13':
        for k, r_list in [(12, [17, 18, 19]), (13, [18, 19, 20])]:
            for R in r_list:
                run_and_save(f'onb_k{k:02d}_R{R:02d}', R, 'onb_pack', k_min=k, star=False, tlim=120.0)
        (HERE / 'results' / 'summary_onb_12to13.json').write_text(json.dumps(summary, indent=2))
        if witnesses:
            (HERE / 'results' / 'witnesses_onb_12to13.json').write_text(json.dumps(witnesses, indent=2))
    elif args.suite == 'ks_k_slices':
        for k, R in [(9, 16), (10, 17), (11, 18), (12, 19)]:
            run_and_save(f'ks_k{k:02d}_R{R:02d}', R, 'ks_k', k_min=k, star=False, tlim=90.0)
        (HERE / 'results' / 'summary_ks_k.json').write_text(json.dumps(summary, indent=2))
    elif args.suite == 'single':
        splits = [tuple(int(x) for x in tok.split('-')) for tok in args.splits.split(',') if tok.strip()]
        tag = f'{args.mode}_R{args.R:02d}' + (f'_k{args.k:02d}' if args.k is not None else '')
        run_and_save(tag, args.R, args.mode, k_min=args.k, star=args.star, splits=splits, tlim=args.time_limit)


if __name__ == '__main__':
    main()
