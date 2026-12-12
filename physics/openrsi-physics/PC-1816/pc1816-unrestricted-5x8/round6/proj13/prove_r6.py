#!/usr/bin/env python3
"""Round 6 compact streaming `.lrat.gz` exact proof generator (`proj13_ray_lrat_v2`).

Uses `cadical195` (with inprocessing disabled for 100% pure-DRUP emission) +
untrusted C backward-trimmer `drup2lrat.c` (compiled to `/tmp/proj13_r6_drup2lrat`)
to emit backward-trimmed LRAT proofs with streaming clause-deletion lines `d ... 0`.

Modes (both mirrored identically in standalone stdlib `verify_round6.py` with zero
shared imports):
  1. `ks_uncond_d` (R, D):
     No C^3-realizable C4-free graph on R pairwise distinct rays (counting steered /
     conjugated-Bob union R = |A union B*| for two-qutrit games at |Phi_3>) with
     every vertex in >= 1 complete triangle, deg(v) >= 3, and max_v tri_deg(v) = D
     is 01-uncolorable (complete-triple KS convention).
       - D == 1 (only possible if 3 | R, R >= 6): pins R/3 disjoint triangles +
         S_{R/3} wreath S_3 lex-leader.
       - D >= 2 (only possible if 4*D + 1 <= R by C4-freeness + deg >= 3): pins D
         edge-disjoint triangles on vertex 0, forbids other triangles on 0, pins a
         distinct neighbor matching e(k, 2D+k)=True for k=1..2D (sound by deg>=3
         and C4-freeness), and applies (S_D wreath Z_2) x S_{R-1-4D} lex-leader
         acting simultaneously on (k, 2D+k).
  2. `onb_pack_d` (R, k_min, D):
     Explicitly assuming k_min PAIRWISE DISTINCT orthonormal bases in C^3 on R
     pairwise distinct rays (pure_tri_edges=True, max_v tri_deg(v) = D; only possible
     for ceil(3*k_min/R) <= D <= (R-1)//2). Pins D edge-disjoint triangles on 0,
     sets e(0, u)=False for u > 2D, and applies (S_D wreath Z_2) x S_{R-1-2D} lex-leader.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import concurrent.futures
import gzip
import itertools
import json
import math
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import networkx as nx
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
PROOFS_DIR = HERE / 'proofs'
CERTS_DIR = HERE / 'certs'
RESULTS_DIR = HERE / 'results'
DRUP2LRAT_BIN = Path('/tmp/proj13_r6_drup2lrat')

CADICAL_PLAIN = {
    'elim': 0, 'block': 0, 'cover': 0, 'decompose': 0,
    'ternary': 0, 'factor': 0, 'vivify': 0, 'sweep': 0,
    'congruence': 0, 'probe': 0, 'condition': 0, 'subsume': 0,
}


# --------------------- Deterministic CNF builders (mirrored in verify_round6.py) ---------------------

def atmost_sinz(lits, k, new_var):
    """Exact sound & complete Sinz sequential counter for sum(lits) <= k."""
    n = len(lits)
    if k >= n:
        return []
    if k < 0:
        return [[]]
    if k == 0:
        return [[-x] for x in lits]
    s = {}
    cls = []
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
    cls = []
    prev = None
    for idx, (x, y) in enumerate(filt):
        if prev is None:
            cls.append([-x, y])
            if idx + 1 < len(filt):
                p = new_var()
                cls.append([x, y, p])
                cls.append([-x, -y, p])
                prev = p
        else:
            cls.append([-prev, -x, y])
            if idx + 1 < len(filt):
                p = new_var()
                cls.append([-prev, x, y, p])
                cls.append([-prev, -x, -y, p])
                prev = p
    return cls


def build_cnf_v2(mode, R, D, k_min=None):
    """Deterministic CNF specification for `ks_uncond_d` and `onb_pack_d`."""
    nv = [0]
    def new_var():
        nv[0] += 1
        return nv[0]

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
        cls.append([-tv, eab])
        cls.append([-tv, eac])
        cls.append([-tv, ebc])
        cls.append([-eab, -eac, -ebc, tv])
        t_inc[a].append(tv)
        t_inc[b].append(tv)
        t_inc[c].append(tv)
        if e_tris is not None:
            e_tris[(a, b)].append(tv)
            e_tris[(a, c)].append(tv)
            e_tris[(b, c)].append(tv)

    if mode == 'onb_pack_d':
        for e, tl in e_tris.items():
            cls.append([-emap[e]] + tl)

    # C4-free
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
        assert k_min is None and D >= 1
        for v in range(R):
            cls.append(t_inc[v][:])
            e_inc = [ev(v, u) for u in range(R) if u != v]
            cls.extend(atleast_sinz(e_inc, 3, new_var))
        if D == 1:
            assert R >= 6 and R % 3 == 0
            g = R // 3
            pinned = {(3 * i, 3 * i + 1, 3 * i + 2) for i in range(g)}
            for a, b, c in sorted(pinned):
                cls.append([emap[(a, b)]])
                cls.append([emap[(a, c)]])
                cls.append([emap[(b, c)]])
            for tri, tv in tmap.items():
                if tri not in pinned:
                    cls.append([-tv])
            # Sound S_g wreath S_3 lex-leader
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
            assert 4 * D + 1 <= R
            for v in range(1, R):
                cls.extend(atmost_sinz(t_inc[v], D, new_var))
            pinned = set()
            for i in range(D):
                a, b = 2 * i + 1, 2 * i + 2
                pinned.add((0, a, b))
                cls.append([emap[(0, a)]])
                cls.append([emap[(0, b)]])
                cls.append([emap[(a, b)]])
            for b in range(1, R):
                for c in range(b + 1, R):
                    if (0, b, c) not in pinned:
                        cls.append([-tmap[(0, b, c)]])
            # Sound distinct-neighbor matching pinning e(k, 2D+k)=True for k=1..2D
            for k in range(1, 2 * D + 1):
                cls.append([emap[(k, 2 * D + k)]])
            # Sound (S_D wreath Z_2) x S_{R-1-4D} lex-leader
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
        assert k_min is not None and k_min >= 1 and 2 * D + 1 <= R and 3 * k_min <= R * D
        cls.extend(atleast_sinz(list(tmap.values()), k_min, new_var))
        for v in range(1, R):
            cls.extend(atmost_sinz(t_inc[v], D, new_var))
        for i in range(D):
            a, b = 2 * i + 1, 2 * i + 2
            cls.append([emap[(0, a)]])
            cls.append([emap[(0, b)]])
            cls.append([emap[(a, b)]])
        # pure_tri_edges=True + tri_deg(0)=D => no edges (0, u) for u > 2D
        for u in range(2 * D + 1, R):
            cls.append([-emap[(0, u)]])
        # Sound (S_D wreath Z_2) x S_{R-1-2D} lex-leader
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
        raise ValueError(f"unknown mode {mode}")

    return cls, nv[0], emap, tmap


# --------------------- Lazy exact lemma finders & encoders ---------------------

def find_4basis(R, edges, tris):
    eset = set(edges)
    def orth(a, b):
        return a != b and ((a, b) if a < b else (b, a)) in eset
    by_v = [[] for _ in range(R)]
    for tr in tris:
        for v in tr:
            by_v[v].append(tr)
    for e2 in range(R):
        ts = by_v[e2]
        if len(ts) < 2:
            continue
        for i in range(len(ts)):
            a, b = [x for x in ts[i] if x != e2]
            for j in range(i + 1, len(ts)):
                c, d = [x for x in ts[j] if x != e2]
                for e0, e1 in ((a, b), (b, a)):
                    for u0, u1 in ((c, d), (d, c)):
                        for t2 in tris:
                            if e0 in t2 or e1 in t2 or e2 in t2 or u0 in t2 or u1 in t2:
                                continue
                            for z in t2:
                                if not orth(z, e0):
                                    continue
                                rem = [q for q in t2 if q != z]
                                for y, x in (rem, rem[::-1]):
                                    if not orth(y, u0):
                                        continue
                                    for t3 in by_v[x]:
                                        if t3 == t2:
                                            continue
                                        rem3 = [q for q in t3 if q != x]
                                        for tv, wv in (rem3, rem3[::-1]):
                                            if orth(tv, e1) and orth(wv, u1):
                                                return {
                                                    'kind': '4basis',
                                                    'b0': [e0, e1, e2],
                                                    'b1': [u0, u1, e2],
                                                    'b2': [x, y, z],
                                                    'b3': [x, tv, wv],
                                                }
    return None


def find_01col_max(R, edges, tris):
    adj = [0] * R
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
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
            f[v] = val
            ok = True
            for ti in t_inc[v]:
                a, b, c = tris[ti]
                ones = (f[a] == 1) + (f[b] == 1) + (f[c] == 1)
                if ones > 1 or (ones == 0 and f[a] != -1 and f[b] != -1 and f[c] != -1):
                    ok = False
                    break
            if ok and bt(idx + 1):
                return True
            f[v] = -1
        return False
    if not bt(0):
        return None
    return {'kind': '01col', 'f': f}


def encode_lemma(lem, emap, tmap, cert_edges_map):
    def ev(a, b):
        return emap[(a, b)] if a < b else emap[(b, a)]
    def tv(a, b, c):
        if a > b: a, b = b, a
        if b > c: b, c = c, b
        if a > b: a, b = b, a
        return tmap[(a, b, c)]
    k = lem['kind']
    if k == '4basis':
        e0, e1, e2 = lem['b0']
        u0, u1, _ = lem['b1']
        x, y, z = lem['b2']
        _, t_v, w_v = lem['b3']
        lits = [
            -tv(e0, e1, e2), -tv(u0, u1, e2), -tv(x, y, z), -tv(x, t_v, w_v),
            -ev(z, e0), -ev(y, u0), -ev(t_v, e1), -ev(w_v, u1),
        ]
        return sorted(set(lits))
    if k == '01col':
        f = lem['f']
        ones = [i for i, v in enumerate(f) if v == 1]
        zeros = [i for i, v in enumerate(f) if v == 0]
        lits = [emap[(u, v)] for i, u in enumerate(ones) for v in ones[i + 1:]]
        for a, b, c in itertools.combinations(zeros, 3):
            lits.append(tmap[(a, b, c)])
        return sorted(set(lits))
    if k in ('core', 'dsos'):
        cid = lem['core_id']
        phi = lem['phi']
        el = cert_edges_map[cid]
        return sorted({-ev(phi[a], phi[b]) for a, b in el})
    raise ValueError(f"bad lemma kind {k}")


def ensure_drup2lrat():
    if not DRUP2LRAT_BIN.is_file():
        src = HERE / 'drup2lrat.c'
        subprocess.run(['/usr/bin/clang', '-O3', '-Wall', '-Wextra', str(src), '-o', str(DRUP2LRAT_BIN)], check=True)


def solve_and_compile_leaf(args_tuple):
    """Worker function: solve one cube leaf with lazy exact lemmas, emit DRUP via plain
    cadical195, trim with C `drup2lrat`, and save leaf file inside `work_dir`."""
    leaf_id, mode, R, D, k_min, cube_lits, cert_paths, use_dsos_in_ks, work_dir, time_limit = args_tuple
    t0 = time.time()
    leaf_meta_p = Path(work_dir) / f'leaf_{leaf_id:04d}.meta.json'
    leaf_lrat_p = Path(work_dir) / f'leaf_{leaf_id:04d}.lrat'
    if leaf_meta_p.is_file() and leaf_lrat_p.is_file():
        return json.loads(leaf_meta_p.read_text())

    # Load certs
    lib = []
    cert_edges_map = {}
    for cp in cert_paths:
        d = json.loads(Path(cp).read_text())
        cid = Path(cp).stem
        el = [tuple(e) for e in d['edges']]
        cert_edges_map[cid] = el
        if mode == 'onb_pack_d' or use_dsos_in_ks:
            G = nx.Graph(); G.add_nodes_from(range(d['R'])); G.add_edges_from(el)
            lkind = 'dsos' if d['method'] == 'distinct_sos' else 'core'
            lib.append((cid, lkind, el, G))
    lib.sort(key=lambda x: (x[3].number_of_nodes(), len(x[2])))

    base_cls, nvars, emap, tmap = build_cnf_v2(mode, R, D, k_min=k_min)
    fixed_cls = list(base_cls) + [[l] for l in cube_lits]
    n_fixed = len(fixed_cls)

    lemmas = []
    lem_cls = []
    seen = set()
    counts = {'4basis': 0, '01col': 0, 'dsos': 0, 'core': 0}

    with Solver(name='cadical195', bootstrap_with=fixed_cls) as s:
        while True:
            if time.time() - t0 > time_limit:
                raise TimeoutError(f"Leaf {leaf_id} cube={cube_lits} hit time_limit={time_limit}s {counts}")
            s.conf_budget(50000)
            r = s.solve_limited()
            if r is None:
                continue
            if r is False:
                break
            mset = {x for x in s.get_model() if x > 0}
            edges = [e for e, v in emap.items() if v in mset]
            tris = [tr for tr, v in tmap.items() if v in mset]

            lm = find_4basis(R, edges, tris)
            if lm is not None:
                cl = encode_lemma(lm, emap, tmap, cert_edges_map)
                key = tuple(cl)
                if key not in seen:
                    seen.add(key); lemmas.append(lm); lem_cls.append(cl); s.add_clause(cl); counts['4basis'] += 1
                continue

            if mode == 'onb_pack_d' or use_dsos_in_ks:
                G = nx.Graph(); G.add_nodes_from(range(R)); G.add_edges_from(edges)
                hit = False
                for cid, lkind, el, HG in lib:
                    if HG.number_of_nodes() > R:
                        continue
                    gm = nx.algorithms.isomorphism.GraphMatcher(G, HG)
                    if gm.subgraph_is_monomorphic():
                        inv = {hv: gv for gv, hv in gm.mapping.items()}
                        phi = [inv[i] for i in range(HG.number_of_nodes())]
                        lm = {'kind': lkind, 'core_id': cid, 'phi': phi}
                        cl = encode_lemma(lm, emap, tmap, cert_edges_map)
                        key = tuple(cl)
                        if key not in seen:
                            seen.add(key); lemmas.append(lm); lem_cls.append(cl); s.add_clause(cl); counts[lkind] += 1
                        hit = True
                        break
                if hit:
                    continue

            if mode == 'ks_uncond_d':
                lm = find_01col_max(R, edges, tris)
                if lm is not None:
                    cl = encode_lemma(lm, emap, tmap, cert_edges_map)
                    key = tuple(cl)
                    if key not in seen:
                        seen.add(key); lemmas.append(lm); lem_cls.append(cl); s.add_clause(cl); counts['01col'] += 1
                    continue

            raise RuntimeError(f"UNCERTIFIED model on leaf {leaf_id} ({mode} R={R} D={D} k={k_min}): |E|={len(edges)} |T|={len(tris)} tris={tris}")

    t_cegar = time.time() - t0
    full_cls = fixed_cls + lem_cls

    # Static plain-CaDiCaL DRUP solve
    ts = time.time()
    with Solver(name='cadical195', bootstrap_with=full_cls, with_proof=True) as sp_slv:
        sp_slv.configure(CADICAL_PLAIN)
        sat = sp_slv.solve()
        assert sat is False, f"BUG: leaf {leaf_id} SAT under plain cadical195!"
        drup_lines = sp_slv.get_proof()
    t_drup = time.time() - ts

    # Trim with C drup2lrat
    tc = time.time()
    with tempfile.TemporaryDirectory(dir='/tmp') as td:
        cnf_p = f'{td}/l.cnf'
        drup_p = f'{td}/l.drup'
        used_p = f'{td}/l.used'
        with open(cnf_p, 'w') as fc:
            fc.write(f'p cnf {nvars} {len(full_cls)}\n')
            for cl in full_cls:
                if cl:
                    fc.write(' '.join(map(str, cl)) + ' 0\n')
                else:
                    fc.write('0\n')
        with open(drup_p, 'w') as fd:
            for ln in drup_lines:
                fd.write(ln)
                if not ln.endswith('\n'):
                    fd.write('\n')
        del drup_lines
        tmp_lrat = f'{td}/l.lrat'
        res = subprocess.run([str(DRUP2LRAT_BIN), cnf_p, drup_p, tmp_lrat, used_p, str(n_fixed)],
                             capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"drup2lrat failed rc={res.returncode}: {res.stderr.strip()}")
        # Parse summary line: OK base=... raw_adds=... trimmed_adds=...
        parts = dict(tok.split('=') for tok in res.stdout.strip().split()[1:])
        raw_adds = int(parts['raw_adds'])
        trimmed_adds = int(parts['trimmed_adds'])
        used_ids = [int(x) for x in Path(used_p).read_text().split()]
        kept_lemmas = [lemmas[cid - n_fixed - 1] for cid in used_ids if cid > n_fixed]
        os.replace(tmp_lrat, str(leaf_lrat_p))
    t_trim = time.time() - tc

    lkinds = {}
    ref_cores = sorted({lm['core_id'] for lm in kept_lemmas if lm['kind'] in ('core', 'dsos')})
    for lm in kept_lemmas:
        lkinds[lm['kind']] = lkinds.get(lm['kind'], 0) + 1

    meta = {
        'leaf_id': leaf_id,
        'cube': list(cube_lits),
        'lemmas': kept_lemmas,
        'n_lemmas_raw': len(lemmas),
        'n_lemmas_kept': len(kept_lemmas),
        'lemma_kinds': lkinds,
        'ref_cores': ref_cores,
        'raw_adds': raw_adds,
        'trimmed_adds': trimmed_adds,
        'cegar_sec': round(t_cegar, 3),
        'drup_sec': round(t_drup, 3),
        'trim_sec': round(t_trim, 3),
    }
    leaf_meta_p.write_text(json.dumps(meta, separators=(',', ':')))
    print(f"    [leaf {leaf_id:2d}] cube={list(cube_lits)} cegar={t_cegar:.2f}s drup={t_drup:.2f}s trim={t_trim:.2f}s "
          f"lems={len(lemmas)}->{len(kept_lemmas)} steps={raw_adds}->{trimmed_adds}", flush=True)
    return meta


def make_binary_tree(split_lits):
    """Build full binary tree + leaf cube list for `split_lits`."""
    cubes = []
    def rec(idx, path):
        if idx == len(split_lits):
            lid = len(cubes)
            cubes.append(list(path))
            return {'kind': 'leaf', 'id': lid}
        lit = split_lits[idx]
        return {
            'kind': 'branch',
            'lit': int(lit),
            'pos': rec(idx + 1, path + [lit]),
            'neg': rec(idx + 1, path + [-lit]),
        }
    tree = rec(0, [])
    return tree, cubes


def prove_slice(tag, mode, R, D, k_min=None, split_edges=(), cert_paths=(),
                use_dsos_in_ks=False, workers=1, time_limit=300.0, gz_level=6):
    ensure_drup2lrat()
    PROOFS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    _, _, emap, _ = build_cnf_v2(mode, R, D, k_min=k_min)
    split_lits = [emap[(u, v) if u < v else (v, u)] for u, v in split_edges]
    tree, cubes = make_binary_tree(split_lits)
    work_dir = Path(f'/tmp/proj13_r6_work_{tag}')
    work_dir.mkdir(parents=True, exist_ok=True)

    tasks = [
        (lid, mode, R, D, k_min, cube, [str(p) for p in cert_paths], use_dsos_in_ks, str(work_dir), time_limit)
        for lid, cube in enumerate(cubes)
    ]
    print(f"=== Proving {tag} ({mode} R={R} D={D} k={k_min}, {len(cubes)} leaf(s), workers={workers}) ===", flush=True)
    if workers > 1 and len(tasks) > 1:
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(tasks), 6)) as ex:
            metas = list(ex.map(solve_and_compile_leaf, tasks))
    else:
        metas = [solve_and_compile_leaf(t) for t in tasks]
    metas.sort(key=lambda m: m['leaf_id'])

    # Assemble streaming `.lrat.gz`
    out_p = PROOFS_DIR / f'{tag}.lrat.gz'
    tmp_p = PROOFS_DIR / f'.{tag}.lrat.gz.tmp'
    header = {
        'format': 'proj13_ray_lrat_v2',
        'tag': tag,
        'mode': mode,
        'R': int(R),
        'D': int(D),
        'k_min': (None if k_min is None else int(k_min)),
        'num_leaves': len(metas),
    }
    with gzip.open(tmp_p, 'wb', compresslevel=gz_level) as gz:
        gz.write(('c META ' + json.dumps(header, separators=(',', ':')) + '\n').encode('ascii'))
        gz.write(('c TREE ' + json.dumps(tree, separators=(',', ':')) + '\n').encode('ascii'))
        for m in metas:
            lid = m['leaf_id']
            lhdr = {'cube': m['cube'], 'lemmas': m['lemmas']}
            gz.write((f'c LEAF {lid} ' + json.dumps(lhdr, separators=(',', ':')) + '\n').encode('ascii'))
            lp = work_dir / f'leaf_{lid:04d}.lrat'
            with open(lp, 'rb') as fl:
                while True:
                    chunk = fl.read(1 << 20)
                    if not chunk:
                        break
                    gz.write(chunk)
            gz.write(f'c END_LEAF {lid}\n'.encode('ascii'))
    os.replace(tmp_p, out_p)

    # Clean work_dir
    for f in work_dir.iterdir():
        f.unlink()
    work_dir.rmdir()

    tot_steps = sum(m['trimmed_adds'] for m in metas)
    tot_raw = sum(m['raw_adds'] for m in metas)
    tot_lems = sum(m['n_lemmas_kept'] for m in metas)
    lkinds = {}
    ref_cores = set()
    for m in metas:
        for k, v in m['lemma_kinds'].items():
            lkinds[k] = lkinds.get(k, 0) + v
        ref_cores.update(m['ref_cores'])
    sz = out_p.stat().st_size
    dt = time.time() - t0
    rec = {
        'tag': tag, 'status': 'EXACT_UNSAT', 'mode': mode, 'R': R, 'D': D, 'k_min': k_min,
        'split_edges': [list(e) for e in split_edges],
        'leaves': len(metas),
        'raw_adds': tot_raw,
        'lrat_steps': tot_steps,
        'kept_lemmas': tot_lems,
        'lemma_kinds': lkinds,
        'ref_cores': sorted(ref_cores),
        'bytes': sz,
        'size_mib': round(sz / 1048576.0, 3),
        'gen_sec': round(dt, 2),
    }
    print(f"==> SAVED {out_p.name}: {sz} B ({sz/1048576:.2f} MiB), {len(metas)} leaf(s), "
          f"{tot_steps} steps (raw {tot_raw}), {tot_lems} lems {lkinds} [{dt:.2f}s]", flush=True)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('suite', choices=['onb_12_13', 'ks_17', 'ks_18_fast', 'ks_18_d2', 'single'])
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--tag', default='')
    ap.add_argument('--mode', default='ks_uncond_d')
    ap.add_argument('--R', type=int, default=17)
    ap.add_argument('--D', type=int, default=2)
    ap.add_argument('--k-min', type=int, default=None)
    ap.add_argument('--split', default='', help='comma-separated u-v edges, e.g. 5-9,6-9')
    ap.add_argument('--use-dsos', action='store_true')
    ap.add_argument('--time-limit', type=float, default=400.0)
    ap.add_argument('--gz-level', type=int, default=6)
    args = ap.parse_args()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    w = max(1, min(args.workers, 6))
    cert_paths = sorted(CERTS_DIR.glob('*.json'))

    if args.suite == 'onb_12_13':
        out = []
        # k=12, R=19 (D in ceil(36/19)=2 .. 9) -> proves R_min(12) >= 20 (exact with Z^3 R=20!)
        for D in range(2, 10):
            sp_e = [(1, 5), (2, 6)] if D == 2 else ()
            out.append(prove_slice(f'onb_k12_R19_D{D}', 'onb_pack_d', 19, D, k_min=12,
                                   split_edges=sp_e, cert_paths=cert_paths, workers=w, gz_level=args.gz_level))
        # k=13, R=20 (D in ceil(39/20)=2 .. 9) -> proves R_min(13) >= 21 (exact with Z[q] R=21!)
        for D in range(2, 10):
            sp_e = [(1, 5), (2, 6)] if D == 2 else ([(1, 7), (2, 8)] if D == 3 else ())
            out.append(prove_slice(f'onb_k13_R20_D{D}', 'onb_pack_d', 20, D, k_min=13,
                                   split_edges=sp_e, cert_paths=cert_paths, workers=w, gz_level=args.gz_level))
        (RESULTS_DIR / 'summary_onb_12_13_r6.json').write_text(json.dumps(out, indent=2))
    elif args.suite == 'ks_17':
        out = []
        # R=17: D=1 empty (3 does not divide 17); D>=5 empty (4D+1>17); prove D=4, 3, 2!
        out.append(prove_slice('ks_uncond_R17_D4', 'ks_uncond_d', 17, 4, cert_paths=cert_paths,
                               use_dsos_in_ks=args.use_dsos, workers=1, gz_level=args.gz_level))
        out.append(prove_slice('ks_uncond_R17_D3', 'ks_uncond_d', 17, 3, cert_paths=cert_paths,
                               use_dsos_in_ks=args.use_dsos, workers=1, gz_level=args.gz_level))
        # Split D=2 into 8 leaves on symmetric low-index non-pinned edges!
        # Pinned for D=2: (0,1,2),(0,3,4), (1,5),(2,6),(3,7),(4,8).
        # Free edges connecting (1,9),(2,9),(3,9) -> wait (1,9) & (2,9) are C4-forbidden! So (1,9),(5,9),(5,6) are independent!
        sp_e = [(1, 9), (3, 9), (5, 9)]
        out.append(prove_slice('ks_uncond_R17_D2', 'ks_uncond_d', 17, 2, split_edges=sp_e,
                               cert_paths=cert_paths, use_dsos_in_ks=args.use_dsos, workers=w, gz_level=args.gz_level))
        (RESULTS_DIR / 'summary_ks_17_r6.json').write_text(json.dumps(out, indent=2))
    elif args.suite == 'ks_18_fast':
        out = []
        out.append(prove_slice('ks_uncond_R18_D1', 'ks_uncond_d', 18, 1, cert_paths=cert_paths,
                               use_dsos_in_ks=args.use_dsos, workers=1, gz_level=args.gz_level))
        out.append(prove_slice('ks_uncond_R18_D4', 'ks_uncond_d', 18, 4, cert_paths=cert_paths,
                               use_dsos_in_ks=args.use_dsos, workers=1, gz_level=args.gz_level))
        out.append(prove_slice('ks_uncond_R18_D3', 'ks_uncond_d', 18, 3, split_edges=[(1, 13), (3, 13)],
                               cert_paths=cert_paths, use_dsos_in_ks=args.use_dsos, workers=w, gz_level=args.gz_level))
        (RESULTS_DIR / 'summary_ks_18_fast_r6.json').write_text(json.dumps(out, indent=2))
    elif args.suite == 'single':
        sp_e = []
        if args.split.strip():
            for tok in args.split.split(','):
                a, b = tok.strip().split('-')
                sp_e.append((int(a), int(b)))
        rec = prove_slice(args.tag, args.mode, args.R, args.D, k_min=args.k_min,
                          split_edges=sp_e, cert_paths=cert_paths, use_dsos_in_ks=args.use_dsos,
                          workers=w, time_limit=args.time_limit, gz_level=args.gz_level)
        (RESULTS_DIR / f'summary_{args.tag}.json').write_text(json.dumps([rec], indent=2))


if __name__ == '__main__':
    main()
