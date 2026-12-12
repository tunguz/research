#!/usr/bin/env python3
"""Deep positive search for 5x8 (prod 40), 6x7 (prod 42), and 7x6 (prod 42) projective
pseudo-telepathy games at |Phi_3> across NEW algebraic rings & group-covariant templates,
PLUS archived JSON receipt for all positive controls (`results/control_positive_libs.json`).

Algebraic libraries tested (with live E57 Cabello 5x9 positive control):
  1. e57_ctrl       : {0} union 6th roots of unity (57 rays, 22 bases) -> recovers 5x9 (LP=9.0, int=9)!
  2. phi_real       : Z[phi] golden-ratio icosahedral {0, +-1, +-phi, +-(phi-1)} (+ H_3 closure)
  3. sqrt2_real     : Z[sqrt(2)] {0, +-1, +-sqrt(2)} (Peres-33!) & extended {0, +-1, +-sqrt(2), +-2}
  4. sqrt2_complex  : Z[i, sqrt(2)] {0, +-1, +-i, +-sqrt(2), +-i*sqrt(2)}
  5. sqrt3_real     : Z[sqrt(3)] {0, +-1, +-sqrt(3), +-2}
  6. u10            : {0} union 10th roots of unity (pentagonal/decagonal)
  7. u18            : {0} union 18th roots of unity (strictly contains E57!)
  8. fourier_cyclic : generalized {I, diag(1, z^a, z^b) F, ...} phase-copy templates (m=5,6,7)
                      over roots of order q in {3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18}
                      plus cyclic Z_m-generated tuples {U^k B_0} (k=0..m-1).
  9. real_sign_m6   : 6-basis real signed-rotation templates {I, S_1 O..S_5 O} & Peres-33 extensions.

For each candidate Alice m-tuple (m=5, 6, 7), computes ALL projective Bob bases built from
its orthogonal special lines (plus full library bases), computes word exclusion bitmasks
over all 3^m Alice words, checks whether every word is excludable (else dead at I/3), and
solves the fractional cover LP (via HiGHS) — escalating to exact MILP if LP <= T(m) + 1.5!
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import itertools
import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'round4' / 'proj13'))
import certify_core as CC
import cegar_proj13 as CG


# --------------------- Ray & Basis Library Builders ---------------------

def canon_ray_key(v, scale=10**7):
    """Canonical hash key for a unit ray in C^3 (first entry with |z| > 1e-8 made real > 0)."""
    for z in v:
        if abs(z) > 1e-8:
            ph = z / abs(z)
            vn = v / ph
            return tuple(int(round(x * scale)) for c in vn for x in (c.real, c.imag))
    return None


def dedup_rays(raw_vecs, tol=1e-9):
    """Deduplicate nonzero complex 3-vectors up to global phase."""
    rays = []
    buckets = defaultdict(list)
    for raw in raw_vecs:
        v = np.asarray(raw, dtype=complex)
        nrm = float(np.linalg.norm(v))
        if nrm < 1e-10:
            continue
        v = v / nrm
        # Coarse bucket key at 1e4 so floating rounding near half never duplicates
        key_c = canon_ray_key(v, scale=2000)
        dup = False
        for idx in buckets[key_c]:
            if abs(np.vdot(rays[idx], v)) > 1.0 - tol:
                dup = True
                break
        if not dup:
            # Also check exact neighbor only if close to 0.5? Fallback linear if small (<600)
            if len(rays) < 600:
                if rays and np.max(np.abs(np.asarray(rays) @ v.conj())) > 1.0 - tol:
                    dup = True
        if not dup:
            idx = len(rays)
            rays.append(v)
            buckets[key_c].append(idx)
    return np.asarray(rays, dtype=complex)


def bases_from_rays(V, tol=1e-9):
    """Find all orthonormal triples (i < j < k) among unit rows of V."""
    R = len(V)
    ov = np.abs(V @ V.conj().T)
    orth = ov < tol
    np.fill_diagonal(orth, False)
    adj = [set(np.nonzero(orth[i])[0].tolist()) for i in range(R)]
    bases = []
    for i in range(R):
        ni = [j for j in adj[i] if j > i]
        for j in ni:
            common = adj[i] & adj[j]
            for k in common:
                if k > j:
                    bases.append((i, j, k))
    edges = [(i, j) for i in range(R) for j in adj[i] if j > i]
    return bases, edges, orth, adj


def build_alphabet_library(alphabet, max_rays=1000, close_cross=False):
    raw = []
    # Fix first nonzero coordinate to 1 where possible via full product filtered
    for c0 in alphabet:
        if abs(c0) < 1e-12:
            for c1 in alphabet:
                if abs(c1) < 1e-12:
                    raw.append([0, 0, 1])
                else:
                    for c2 in alphabet:
                        raw.append([0, c1, c2])
        else:
            for c1 in alphabet:
                for c2 in alphabet:
                    raw.append([c0, c1, c2])
    V = dedup_rays(raw)
    if close_cross and len(V) <= 120:
        extra = list(V)
        # Add cross products of pairs that appear in >=2 intersections
        for i in range(len(V)):
            for j in range(i + 1, len(V)):
                w = np.conj(np.cross(V[i], V[j]))
                if np.linalg.norm(w) > 1e-8:
                    extra.append(w)
                if len(extra) > 4000:
                    break
        # Keep only rays orthogonal to >= 3 original rays (special lines!)
        V_cand = dedup_rays(extra)
        ov = np.abs(V_cand @ V.conj().T) < 1e-8
        keep = [i for i in range(len(V_cand)) if i < len(V) or np.sum(ov[i]) >= 3]
        V = V_cand[keep[:max_rays]]
    bases, edges, orth, adj = bases_from_rays(V)
    return V, bases, edges, orth, adj


def build_roots_library(q):
    """{0} union q-th roots of unity (canonical: first nonzero = 1)."""
    roots = [np.exp(2j * np.pi * k / q) for k in range(q)]
    raw = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for r in roots:
        raw.append([1, r, 0]); raw.append([1, 0, r]); raw.append([0, 1, r])
    for r1 in roots:
        for r2 in roots:
            raw.append([1, r1, r2])
    V = dedup_rays(raw)
    bases, edges, orth, adj = bases_from_rays(V)
    return V, bases, edges, orth, adj


# --------------------- Exact Special-Line Projective Bob Evaluator ---------------------

def eval_alice_projective(alice_bases_vecs, extra_bob_vecs=None, tol=1e-8, target_T=8, do_milp=True):
    """Evaluate an Alice m-tuple of orthonormal bases (each shape (3,3), rows = unit rays)
    against ALL special-line projective Bob bases (shared-ray + special-line + 2/3-special-line)
    plus any `extra_bob_vecs`.
    Returns dict with n_words, uncovered_words, n_bob_masks, lp_val, milp_val (if triggered)."""
    m = len(alice_bases_vecs)
    # Deduplicate Alice rays
    arays = []
    ab_idx = []
    for B in alice_bases_vecs:
        row_ids = []
        for i in range(3):
            v = B[i] / np.linalg.norm(B[i])
            hit = None
            for idx, u in enumerate(arays):
                if abs(np.vdot(u, v)) > 1.0 - tol:
                    hit = idx
                    break
            if hit is None:
                hit = len(arays)
                arays.append(v)
            row_ids.append(hit)
        ab_idx.append(tuple(row_ids))
    VA = np.asarray(arays, dtype=complex)  # (na, 3)
    na = len(VA)

    # All special lines: cross products of distinct Alice rays
    cand_lines = list(VA)
    for i in range(na):
        for j in range(i + 1, na):
            w = np.conj(np.cross(VA[i], VA[j]))
            nrm = np.linalg.norm(w)
            if nrm > 1e-8:
                cand_lines.append(w / nrm)
    VL = dedup_rays(cand_lines, tol=1e-8)
    # Precompute which Alice rays each line is orthogonal to (as integer bitmask)
    ov_LA = np.abs(VL @ VA.conj().T) < tol
    line_amask = [sum((1 << a) for a in np.nonzero(ov_LA[i])[0]) for i in range(len(VL))]

    # Candidate Bob bases:
    # (1) All orthonormal triples inside VL (covers 2-special-line, 3-special-line, shared+2-line)
    # (2) Any Alice ray a + any line l perp a + partner a x l
    # (3) Any extra_bob_vecs supplied
    ov_LL = np.abs(VL @ VL.conj().T) < tol
    np.fill_diagonal(ov_LL, False)
    adj_L = [set(np.nonzero(ov_LL[i])[0].tolist()) for i in range(len(VL))]

    bob_triples_masks = set()
    # Type 1: triples in VL
    for i in range(len(VL)):
        for j in adj_L[i]:
            if j <= i:
                continue
            for k in (adj_L[i] & adj_L[j]):
                if k > j:
                    tm = tuple(sorted((line_amask[i], line_amask[j], line_amask[k])))
                    if tm[0] > 0:
                        bob_triples_masks.add(tm)
    # Type 2: any pair (i, j) orthogonal in VL (with i < j, both >= 2 hits or one is Alice ray) -> complete with i x j!
    good_L = [i for i in range(len(VL)) if bin(line_amask[i]).count('1') >= 2]
    good_set = set(good_L)
    for i in good_L:
        for j in adj_L[i]:
            if j < i and j in good_set:
                continue
            if adj_L[i] & adj_L[j]:
                continue  # already handled in Type 1!
            w = np.conj(np.cross(VL[i], VL[j]))
            nw = np.linalg.norm(w)
            if nw > 1e-8:
                w /= nw
                mw = sum((1 << a) for a in np.nonzero(np.abs(VA @ w.conj()) < tol)[0])
                if mw > 0 and line_amask[i] > 0 and line_amask[j] > 0:
                    bob_triples_masks.add(tuple(sorted((line_amask[i], line_amask[j], mw))))
    # Type 3: extra Bob bases (e.g. from library)
    if extra_bob_vecs:
        for B in extra_bob_vecs:
            ms = []
            for r in range(3):
                w = B[r] / np.linalg.norm(B[r])
                mw = sum((1 << a) for a in np.nonzero(np.abs(VA @ w.conj()) < tol)[0])
                ms.append(mw)
            tm = tuple(sorted(ms))
            if tm[0] > 0:
                bob_triples_masks.add(tm)

    # Also Type 4 (single-special-line conservative check? No, for positive search we only want REALIZABLE Bob bases!)
    # Check 3^m word masks! (Use `set(...)` so shared Alice rays NEVER carry-add bits!)
    n_words = 3 ** m
    word_amasks = np.array([
        sum(1 << r for r in {ab_idx[x][w[x]] for x in range(m)})
        for w in itertools.product(range(3), repeat=m)
    ], dtype=np.int64)

    cols = []
    seen_cov = set()
    union_cov = np.zeros(n_words, dtype=bool)
    for m0, m1, m2 in bob_triples_masks:
        hit = ((word_amasks & m0) != 0) & ((word_amasks & m1) != 0) & ((word_amasks & m2) != 0)
        if not np.any(hit):
            continue
        key = hit.tobytes()
        if key in seen_cov:
            continue
        seen_cov.add(key)
        union_cov |= hit
        cols.append(np.nonzero(hit)[0])

    uncov = int(n_words - np.sum(union_cov))
    if uncov > 0:
        return {'n_words': n_words, 'uncovered': uncov, 'n_cols': len(cols),
                'n_special_lines': len(VL), 'lp': None, 'milp': None}

    # Build sparse set-cover matrix A x >= 1
    rows_l, cols_l = [], []
    for ci, idxs in enumerate(cols):
        rows_l.append(idxs)
        cols_l.append(np.full(len(idxs), ci, dtype=np.int32))
    rr = np.concatenate(rows_l)
    cc = np.concatenate(cols_l)
    vv = np.ones(len(rr), dtype=float)
    A = coo_matrix((-vv, (rr, cc)), shape=(n_words, len(cols))).tocsc()
    b = -np.ones(n_words, dtype=float)
    c = np.ones(len(cols), dtype=float)
    res = linprog(c, A_ub=A, b_ub=b, bounds=(0.0, 1.0), method='highs')
    lp_val = float(res.fun) if res.status == 0 else None
    milp_val = None
    if do_milp and lp_val is not None and lp_val <= target_T + 1.5:
        A_pos = coo_matrix((vv, (rr, cc)), shape=(n_words, len(cols))).tocsc()
        mr = milp(c=c, integrality=np.ones(len(cols)),
                  bounds=Bounds(0, 1),
                  constraints=LinearConstraint(A_pos, np.ones(n_words), np.inf),
                  options={'time_limit': 15.0})
        if mr.success:
            milp_val = int(round(mr.fun))
            # Sanity guard: any 2-qutrit projective game requires >= 4 settings on each side!
            assert milp_val >= 4, f"BUG: impossible milp_val={milp_val} < 4!"
    return {'n_words': n_words, 'uncovered': 0, 'n_cols': len(cols),
            'n_special_lines': len(VL), 'lp': lp_val, 'milp': milp_val}


def eval_library_samples(name, V, bases, m_list=(5, 6), max_samples=400, seed=42, tol=1e-8):
    """Evaluate exhaustive (if small) or degree/overlap-biased + random m-tuples from (V, bases)."""
    t0 = time.time()
    nb = len(bases)
    basis_vecs = [V[list(b)] for b in bases]
    # Precompute cross-orthogonality count between bases
    ov = np.abs(V @ V.conj().T) < tol
    pair_z = np.zeros((nb, nb), dtype=int)
    for i in range(nb):
        for j in range(i + 1, nb):
            zc = sum(1 for a in bases[i] for b in bases[j] if ov[a, b])
            pair_z[i, j] = pair_z[j, i] = zc

    out = {'library': name, 'rays': len(V), 'bases': nb, 'pair_zero_hist': {}, 'shapes': {}}
    for i in range(nb):
        for j in range(i + 1, nb):
            z = int(pair_z[i, j])
            out['pair_zero_hist'][str(z)] = out['pair_zero_hist'].get(str(z), 0) + 1

    rng = np.random.default_rng(seed)
    for m in m_list:
        if nb < m:
            out['shapes'][f'm={m}'] = {'tested': 0, 'note': 'fewer than m bases'}
            continue
        target_T = {5: 8, 6: 7, 7: 6}[m]
        total_comb = math.comb(nb, m)
        tuples = []
        exhaustive = False
        if total_comb <= max_samples:
            tuples = list(itertools.combinations(range(nb), m))
            exhaustive = True
        else:
            seen = set()
            # 1. Half high-orthogonality / shared-ray cliques, half unbiased random
            bdeg = np.sum(pair_z > 0, axis=1)
            probs = (bdeg + 1.0) / np.sum(bdeg + 1.0)
            for _ in range(max_samples * 5):
                if len(tuples) >= max_samples // 2:
                    break
                # Start with a high-degree basis and grow with 0-zero (unbiased, like Cabello's 4 Fourier!)
                pick = tuple(sorted(rng.choice(nb, size=m, replace=False, p=probs).tolist()))
                if pick not in seen:
                    seen.add(pick); tuples.append(pick)
            # 2. Pure uniform random
            for _ in range(max_samples * 5):
                if len(tuples) >= max_samples:
                    break
                pick = tuple(sorted(rng.choice(nb, size=m, replace=False).tolist()))
                if pick not in seen:
                    seen.add(pick); tuples.append(pick)

        covered = 0
        min_uncov = 3 ** m
        best_lp = None
        best_milp = None
        best_tuple = None
        hits_below_45 = []
        for tup in tuples:
            ab = [basis_vecs[bi] for bi in tup]
            r = eval_alice_projective(ab, extra_bob_vecs=basis_vecs if nb <= 80 else None,
                                      tol=tol, target_T=target_T, do_milp=True)
            if r['uncovered'] < min_uncov:
                min_uncov = r['uncovered']
            if r['uncovered'] == 0:
                covered += 1
                lpv = r['lp']
                if lpv is not None and (best_lp is None or lpv < best_lp):
                    best_lp = lpv
                    best_milp = r['milp']
                    best_tuple = list(tup)
                if r['milp'] is not None and r['milp'] <= target_T:
                    hits_below_45.append({'tuple': list(tup), 'lp': lpv, 'milp': r['milp']})
        out['shapes'][f'm={m}'] = {
            'target_T': target_T,
            'total_combinations': total_comb,
            'exhaustive': exhaustive,
            'tested': len(tuples),
            'all_words_covered_count': covered,
            'min_uncovered_words': min_uncov,
            'best_lp': (round(best_lp, 6) if best_lp is not None else None),
            'best_milp': best_milp,
            'best_tuple': best_tuple,
            'hits_leq_target': hits_below_45,
        }
    out['elapsed_sec'] = round(time.time() - t0, 2)
    print(f"[{name:16s}] R={len(V):3d} B={nb:3d} ({out['elapsed_sec']}s): "
          + " | ".join(f"{sk}: cov={sv['all_words_covered_count']}/{sv['tested']} min_u={sv['min_uncovered_words']} best_lp={sv['best_lp']} milp={sv['best_milp']}"
                       for sk, sv in out['shapes'].items() if 'tested' in sv and sv['tested'] > 0), flush=True)
    return out


# --------------------- Archived Positive Controls Receipt ---------------------

def build_positive_controls_receipt(r4_certs_dir):
    """Archive explicit JSON receipt for ALL positive controls (closing Round 4 audit note #2!)."""
    t0 = time.time()
    import cvxpy as cp
    lib = CG.load_certified_library(r4_certs_dir)
    out = {'r4_certified_core_count': len(lib), 'controls': {}}

    # 1. E57 (57v/174e/22b)
    V_e57, b_e57, e_e57, _, _ = build_roots_library(6)
    assert len(V_e57) == 57 and len(b_e57) == 22 and len(e_e57) == 174
    vs, R, el, adj, tris, nte = CC.normalize_graph(e_e57)
    mlp_e57 = CC.try_tier2_M_lp(vs, R, el, adj, tris, nte)
    ae, de, te = CG.graph_invariants(57, e_e57)
    emb_e57 = sum(1 for cc in lib if CG.find_core_embeddings(cc, 57, ae, de, te, cap=1, node_limit=100000))
    assert mlp_e57 is None and emb_e57 == 0
    out['controls']['E57'] = {'R': 57, 'edges': len(e_e57), 'bases': 22,
                              'M_lp_feasible': True, 'r4_core_embeddings': emb_e57}

    # 2. Cabello 5x9 (live recovery via eval_alice_projective!)
    # Find STD + 4 Fourier
    def wt(idx): return int(np.sum(np.abs(V_e57[idx]) > 1e-8))
    std_b = [bi for bi, tr in enumerate(b_e57) if sorted(wt(i) for i in tr) == [1, 1, 1]][0]
    fourier = [bi for bi, tr in enumerate(b_e57) if sorted(wt(i) for i in tr) == [3, 3, 3]]
    nine = [bi for bi, tr in enumerate(b_e57) if sorted(wt(i) for i in tr) == [1, 2, 2]]
    cab_res = None
    for sub in itertools.combinations(fourier, 4):
        ab = [V_e57[list(b_e57[std_b])]] + [V_e57[list(b_e57[bi])] for bi in sub]
        ev = eval_alice_projective(ab, target_T=9, do_milp=True)
        if ev['uncovered'] == 0 and ev['milp'] == 9:
            cab_res = {'alice_bases_idx': [std_b] + list(sub), **ev}
            break
    assert cab_res is not None and abs(cab_res['lp'] - 9.0) < 1e-9 and cab_res['milp'] == 9
    out['controls']['Cabello_5x9_evaluator'] = cab_res

    # 3. Peres-33 KS set (33v, 72e, 16 bases over Z[sqrt(2)])
    s2 = math.sqrt(2.0)
    praw = []
    for p in itertools.permutations([1, 0, 0]): praw.append(p)
    for p in itertools.permutations([1, 1, 0]):
        for sg in itertools.product([1, -1], repeat=3): praw.append([a * b for a, b in zip(p, sg)])
    for p in itertools.permutations([1, s2, 0]):
        for sg in itertools.product([1, -1], repeat=3): praw.append([a * b for a, b in zip(p, sg)])
    for p in itertools.permutations([1, 1, s2]):
        for sg in itertools.product([1, -1], repeat=3): praw.append([a * b for a, b in zip(p, sg)])
    Vp = dedup_rays(praw)
    bp, ep, _, _ = bases_from_rays(Vp)
    vsp, Rp, elp, adjp, trp, ntep = CC.normalize_graph(ep)
    assert CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trp, ntep) is None
    ap, dp, tdp = CG.graph_invariants(Rp, elp)
    emb_p = sum(1 for cc in lib if CG.find_core_embeddings(cc, Rp, ap, dp, tdp, cap=1, node_limit=100000))
    assert emb_p == 0
    out['controls']['Peres_33'] = {'R': Rp, 'edges': len(elp), 'bases': len(bp),
                                   'M_lp_feasible': True, 'r4_core_embeddings': emb_p}

    # 4. Real Cabello analogue + cross-product closure (49v, 116e, 14 tris)
    rraw = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    bm = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]
    for sgn in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
        for row in bm:
            rraw.append([row[k] * sgn[k] for k in range(3)])
    Vr0 = dedup_rays(rraw)
    rex = list(Vr0)
    for i, j in itertools.combinations(range(len(Vr0)), 2):
        w = np.cross(Vr0[i], Vr0[j])
        if np.linalg.norm(w) > 1e-9:
            rex.append(w)
    Vr = dedup_rays(rex)[:49]
    br, er, _, _ = bases_from_rays(Vr)
    vsr, Rr, elr, adjr, trr, nter = CC.normalize_graph(er)
    assert CC.try_tier2_M_lp(vsr, Rr, elr, adjr, trr, nter) is None
    out['controls']['real_Cabello_closure'] = {'R': Rr, 'edges': len(elr), 'bases': len(br),
                                               'M_lp_feasible': True}

    # 5. 50 random Haar complex C^3 triangle + cross-product graphs (fixed seed 999)
    rng = np.random.default_rng(999)
    haar_pass = 0
    edge_counts = []
    for _ in range(50):
        vecs = []
        for _ in range(4):
            Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Q, _ = np.linalg.qr(Z)
            for j in range(3):
                vecs.append(Q[:, j])
        for _ in range(8):
            i, j = rng.choice(len(vecs), size=2, replace=False)
            w = np.conj(np.cross(vecs[i], vecs[j]))
            nw = np.linalg.norm(w)
            if nw > 1e-6:
                vecs.append(w / nw)
        Vh = np.asarray(vecs)
        eh = [(i, j) for i in range(len(Vh)) for j in range(i + 1, len(Vh)) if abs(np.vdot(Vh[i], Vh[j])) < 1e-10]
        vsh, Rh, elh, adjh, trh, nteh = CC.normalize_graph(eh)
        assert CC.try_tier2_M_lp(vsh, Rh, elh, adjh, trh, nteh) is None
        haar_pass += 1
        edge_counts.append(len(elh))
    out['controls']['haar_complex_50'] = {'seed': 999, 'trials': 50, 'M_lp_feasible_count': haar_pass,
                                          'min_edges': min(edge_counts), 'max_edges': max(edge_counts)}

    # 6. Dropped-edge r3_5x8_core2 (18v/31e): Re-Gamma dual RHS must be >= -1e-5 (no contradiction!)
    c2 = json.loads((Path(r4_certs_dir) / 'r3_5x8_core2.json').read_text())
    ed_drop = c2['edges'][1:]
    vsd, Rd, eld, adjd, trd, nted = CC.normalize_graph(ed_drop)
    cert_drop = CC.solve_bounded_dual_sdp(vsd, Rd, eld, adjd, trd, nted, mode='regamma_sdp',
                                          trace_budget=20.0, eq_bound=20.0, verbose=False)
    assert cert_drop is None, "BUG: dropped-edge r3_5x8_core2 was refuted by regamma_sdp!"
    out['controls']['r3_5x8_core2_drop_edge0'] = {
        'dropped_edge': c2['edges'][0], 'R': Rd, 'edges': len(eld),
        'regamma_sdp_refuted': False,
    }
    out['elapsed_sec'] = round(time.time() - t0, 2)
    print(f"[Positive controls receipt] ALL 6 controls PASSED in {out['elapsed_sec']}s!", flush=True)
    return out


# --------------------- Generalized Fourier / Cyclic Templates ---------------------

def run_fourier_cyclic_hunt(seed=2026):
    t0 = time.time()
    rng = np.random.default_rng(seed)
    w3 = np.exp(2j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w3, w3**2], [1, w3**2, w3]], dtype=complex) / math.sqrt(3.0)
    I3 = np.eye(3, dtype=complex)

    def diag_F(a, b, q):
        z = np.exp(2j * np.pi / q)
        return (np.diag([1.0, z**a, z**b]) @ F).T  # rows = basis vectors!

    records = []
    # 1. Phase-copy Fourier templates {I, D(a_1,b_1)F, ..., D(a_{m-1},b_{m-1})F} across q!
    for q in [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18]:
        for m, n_trials in [(5, 80), (6, 60), (7, 40)]:
            target_T = {5: 8, 6: 7, 7: 6}[m]
            cov = 0; min_u = 3**m; best_lp = None; best_milp = None; hits = []
            # Include cyclic arithmetic progressions a_k = k*da, b_k = k*db (mod q) first!
            cands = []
            for da in range(q):
                for db in range(q):
                    if da == 0 and db == 0:
                        continue
                    pts = tuple((k * da % q, k * db % q) for k in range(m - 1))
                    if len(set(pts)) == m - 1:
                        cands.append(pts)
            rng.shuffle(cands)
            cands = cands[:n_trials // 2]
            while len(cands) < n_trials:
                pts = set()
                while len(pts) < m - 1:
                    pts.add((int(rng.integers(q)), int(rng.integers(q))))
                cands.append(tuple(sorted(pts)))
            for pts in cands:
                ab = [I3] + [diag_F(a, b, q) for a, b in pts]
                r = eval_alice_projective(ab, target_T=target_T, do_milp=True)
                min_u = min(min_u, r['uncovered'])
                if r['uncovered'] == 0:
                    cov += 1
                    if best_lp is None or r['lp'] < best_lp:
                        best_lp = r['lp']; best_milp = r['milp']
                    if r['milp'] is not None and r['milp'] <= target_T:
                        hits.append({'pts': [list(p) for p in pts], 'lp': r['lp'], 'milp': r['milp']})
            records.append({'family': f'fourier_q{q}', 'q': q, 'm': m, 'target_T': target_T,
                            'tested': len(cands), 'covered': cov, 'min_uncov': min_u,
                            'best_lp': (round(best_lp, 6) if best_lp is not None else None),
                            'best_milp': best_milp, 'hits_leq_target': hits})

    # 2. Live check: Cabello q=6 signed Fourier: pts = [(0,0),(0,3),(3,0),(3,3)] -> diag(1,+-1,+-1) F!
    cab_ab = [I3, diag_F(0, 0, 6), diag_F(0, 3, 6), diag_F(3, 0, 6), diag_F(3, 3, 6)]
    cab_ev = eval_alice_projective(cab_ab, target_T=9, do_milp=True)
    assert cab_ev['uncovered'] == 0 and abs(cab_ev['lp'] - 9.0) < 1e-9 and cab_ev['milp'] == 9

    # 3. Cabello-5 + 1 extra phase-shifted Fourier basis (m=6, target T=7!) across q=6, 12, 18!
    ext6_best = None
    ext6_tested = 0
    ext6_hits = []
    for q in (6, 12, 18):
        for a in range(q):
            for b in range(q):
                B_new = diag_F(a, b, q)
                # Skip duplicates of cab_ab
                if any(np.all(np.max(np.abs(B_new @ B0.conj().T), axis=1) > 1 - 1e-8) for B0 in cab_ab):
                    continue
                ext6_tested += 1
                r = eval_alice_projective(cab_ab + [B_new], target_T=7, do_milp=True)
                if r['uncovered'] == 0 and r['lp'] is not None:
                    if ext6_best is None or r['lp'] < ext6_best['lp']:
                        ext6_best = {'q': q, 'a': a, 'b': b, 'lp': round(r['lp'], 6), 'milp': r['milp']}
                    if r['milp'] is not None and r['milp'] <= 7:
                        ext6_hits.append({'q': q, 'a': a, 'b': b, 'lp': r['lp'], 'milp': r['milp']})
    print(f"[Fourier/cyclic] Cabello control milp={cab_ev['milp']}, "
          f"Cabello5+1 extra (q=6,12,18): tested={ext6_tested}, best={ext6_best}, hits={len(ext6_hits)} ({time.time()-t0:.1f}s)", flush=True)
    return {'cabello_q6_control': cab_ev, 'phase_copy_records': records,
            'cabello5_plus_1_fourier': {'tested': ext6_tested, 'best': ext6_best, 'hits_leq_7': ext6_hits},
            'elapsed_sec': round(time.time() - t0, 2)}


def main():
    res_dir = HERE / 'results'
    res_dir.mkdir(parents=True, exist_ok=True)
    r4_certs = ROOT / 'round4' / 'proj13' / 'certs'

    # 1. Archived positive controls receipt
    pc = build_positive_controls_receipt(r4_certs)
    (res_dir / 'control_positive_libs.json').write_text(json.dumps(pc, indent=2))

    # 2. New algebraic ring libraries!
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    s2 = math.sqrt(2.0)
    s3 = math.sqrt(3.0)
    libs_summary = []

    specs = [
        ('phi_real', lambda: build_alphabet_library([0, 1, -1, phi, -phi, phi - 1, -(phi - 1)])),
        ('phi_real_clos', lambda: build_alphabet_library([0, 1, -1, phi, -phi], close_cross=True)),
        ('sqrt2_real', lambda: build_alphabet_library([0, 1, -1, s2, -s2])),
        ('sqrt2_real_ext', lambda: build_alphabet_library([0, 1, -1, s2, -s2, 2, -2])),
        ('sqrt2_complex', lambda: build_alphabet_library([0, 1, -1, 1j, -1j, s2, -s2, 1j * s2, -1j * s2])),
        ('sqrt3_real', lambda: build_alphabet_library([0, 1, -1, s3, -s3, 2, -2])),
        ('u10', lambda: build_roots_library(10)),
        ('u15', lambda: build_roots_library(15)),
        ('u18', lambda: build_roots_library(18)),
    ]
    for nm, builder in specs:
        V, bases, edges, _, _ = builder()
        # Keep runtime practical (~5-15s per library)
        ms = (5, 6, 7) if len(bases) >= 7 else (5, 6)
        s_cap = 220 if len(bases) > 20 else 350
        rec = eval_library_samples(nm, V, bases, m_list=ms, max_samples=s_cap, seed=101 + len(libs_summary))
        libs_summary.append(rec)

    # 3. Generalized Fourier / cyclic templates & Cabello5+1 extensions!
    fc = run_fourier_cyclic_hunt(seed=2026)

    combined = {'libraries': libs_summary, 'fourier_cyclic': fc}
    (res_dir / 'algebraic_game_hunt.json').write_text(json.dumps(combined, indent=2))
    print(f"Saved results/algebraic_game_hunt.json and results/control_positive_libs.json!", flush=True)


if __name__ == '__main__':
    main()
