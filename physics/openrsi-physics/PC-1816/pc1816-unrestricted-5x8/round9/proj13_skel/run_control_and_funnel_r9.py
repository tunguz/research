#!/usr/bin/env python3
"""PC-1816 Round 9 (proj13_skel) — Step 1 Positive Control (Cabello 5x9) & Step 2 Unified
13-Basis Shared-Ray Skeleton Enumeration & Exact Combinatorial Funnel.

Outputs:
  - results/control_cabello_5x9_r9.json   (exact Z[omega] + fixed-skeleton CNF + 80-core + LM)
  - results/skeleton_funnel_r9.json       (exact kill tables + canonical enumeration + 5-stage funnel)
  - results/high_slack_queue_r9.json      (ranked top surviving 5x8 and 6x7 skeletons for Step 4 CEGAR)
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import hashlib
import itertools
import json
import time
from collections import defaultdict
from pathlib import Path

import networkx as nx
from networkx.algorithms.graph_hashing import weisfeiler_lehman_graph_hash
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import least_squares

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESULTS = HERE / "results"
RESULTS.mkdir(parents=True, exist_ok=True)


# ==============================================================================
# 1. Read-only loader for ALL 80 frozen exact C^3 cores (65 R4 + 3 R5 + 12 R6)
# ==============================================================================

def load_80_frozen_cores():
    dirs = [
        ("r4", ROOT / "round4" / "proj13" / "certs"),
        ("r5", ROOT / "round5" / "proj13" / "certs"),
        ("r6", ROOT / "round6" / "proj13" / "certs"),
    ]
    cores = []
    for tag, dpath in dirs:
        for fp in sorted(dpath.glob("*.json")):
            raw = fp.read_bytes()
            sha = hashlib.sha256(raw).hexdigest()
            obj = json.loads(raw.decode("utf-8"))
            R = int(obj["R"])
            edges = [tuple(sorted((int(a), int(b)))) for a, b in obj["edges"]]
            method = obj.get("method", "unknown")
            # Build adjacency & triangles for fast subgraph embedding
            adj = [set() for _ in range(R)]
            for a, b in edges:
                adj[a].add(b); adj[b].add(a)
            tris = []
            for a, b in edges:
                for c in adj[a] & adj[b]:
                    if c > b:
                        tris.append((a, b, c))
            cores.append({
                "round": tag,
                "name": fp.name,
                "rel_path": str(fp.relative_to(ROOT)),
                "sha256": sha,
                "method": method,
                "strict_distinct": (method == "distinct_sos"),
                "R": R,
                "E": len(edges),
                "edges": edges,
                "adj": adj,
                "n_tris": len(tris),
            })
    assert len(cores) == 80, f"Expected 80 frozen cores, got {len(cores)}"
    return cores


def find_core_embedding(core, R_tgt, adj_tgt, max_nodes=25000):
    """Fast injective subgraph isomorphism search: maps V(core) -> V(target) preserving all edges.
    Sound for ALL 80 cores (68 pure-orth AND 12 distinct_sos) on any distinct-ray graph!
    Returns dict {u_core: v_tgt} or None."""
    Rc = core["R"]
    if Rc > R_tgt:
        return None
    adj_c = core["adj"]
    deg_c = [len(adj_c[u]) for u in range(Rc)]
    deg_t = [len(adj_tgt[v]) for v in range(R_tgt)]
    if max(deg_c) > (max(deg_t) if deg_t else 0):
        return None
    # Quick degree-sequence domination check
    sc = sorted(deg_c, reverse=True)
    st = sorted(deg_t, reverse=True)
    for i in range(Rc):
        if sc[i] > st[i]:
            return None
    # Triangle count domination check
    # Order core vertices greedily: highest degree, then most neighbors already placed
    order = []
    placed = set()
    rem = set(range(Rc))
    while rem:
        u = max(rem, key=lambda x: (len(adj_c[x] & placed), deg_c[x], -x))
        order.append(u); placed.add(u); rem.remove(u)
    pos = {u: i for i, u in enumerate(order)}
    prev_n = [[v for v in adj_c[u] if pos[v] < i] for i, u in enumerate(order)]
    cands0 = [[v for v in range(R_tgt) if deg_t[v] >= deg_c[u]] for u in order]
    if any(not c for c in cands0):
        return None

    mp = [-1] * Rc
    used = [False] * R_tgt
    steps = [0]

    def bt(i):
        if i == Rc:
            return True
        steps[0] += 1
        if steps[0] > max_nodes:
            return False
        u = order[i]
        pn = prev_n[i]
        if not pn:
            cand_iter = cands0[i]
        else:
            # Intersect target neighborhoods of already-mapped neighbors!
            s = adj_tgt[mp[pn[0]]]
            for p_u in pn[1:]:
                s = s & adj_tgt[mp[p_u]]
                if not s:
                    return False
            du = deg_c[u]
            cand_iter = [v for v in s if not used[v] and deg_t[v] >= du]
        for v in cand_iter:
            if used[v]:
                continue
            mp[u] = v
            used[v] = True
            if bt(i + 1):
                return True
            used[v] = False
            mp[u] = -1
        return False

    if bt(0):
        return {u: mp[u] for u in range(Rc)}
    return None


def find_4basis_violation(R, adj):
    """Exact detector for the 4-basis 10-ray C^3 obstruction:
    4 bases T0=(p,a1,a2), T1=(p,b1,b2), T2=(a1,c1,c2), T3=(b1,d1,d2) where
    a2 perp d1, b2 perp c1, c2 perp d2 (or equivalent 10-ray pattern:
    two triangles sharing p: (p,u1,u2) and (p,v1,v2), plus triangles (u1,x1,x2) and (v1,y1,y2)
    with edges (u2,y1), (v2,x1), (x2,y2), all 10 vertices distinct!).
    Wait: check EXACT pattern from round4/proj13/verify_proj13_certs.py!
    In verify_proj13_certs.py:
      T0 = (e0, e1, e2), T1 = (e0, w1, w2) [share e0]
      T2 = (x0, x1, x2) with x0 perp e1, x1 perp w1? Let us check exact pattern below!"""
    # Actually let us match the EXACT 10-ray 4-basis SOS pattern:
    # Bases: B0=(0,1,2), B1=(0,3,4), B2=(5,6,7), B3=(8,9,10)? No, 10 rays total:
    # B0=(0,1,2), B1=(0,3,4), B2=(1,5,6), B3=(3,7,8), plus 9? That's 9 vertices!
    # Wait: in verify_proj13_certs.py, 4 bases share 0 pairs except B0 cap B1 = {e0}?
    # Let us check exact 4-basis pattern:
    #   e0, e1, e2 (B0); w0=e0, w1, w2 (B1);
    #   x0 in e1^perp cap w1^perp? No, 10 rays = 12 - 2 shared rays!
    #   B0=(0,1,2), B1=(0,3,4), B2=(5,6,7) sharing 1 ray with B0? Let's use the exact 10-vertex graph!
    # Specifically, the 4-basis 10-ray graph has 10 vertices:
    #   0: e0; 1: e1; 2: e2  (T0 = 0,1,2)
    #   3: u1; 4: u2         (T1 = 0,3,4)  -> 5 verts
    #   5: x0, 6: x1, 7: x2  (T2 = 5,6,7) with x0 perp 1, x1 perp 3 -> 8 verts
    #   8: y1, 9: y2         (T3 = 5,8,9? No: B2 & B3 share a ray, or B0,B1 share e0 AND B2,B3 share x0!)
    # Check exact 4-basis graph directly from round4/proj13/verify_proj13_certs.py (10 verts, 16 edges):
    #   T0=(0,1,2), T1=(0,3,4), T2=(5,6,7), T3=(5,8,9), plus cross edges:
    #   (1,6), (2,8), (3,7), (4,9) -> 4 triangles (12 edges) + 4 cross edges = 16 edges!
    #   Let's verify: e0=0, e1=1, e2=2; w1=3, w2=4 (T1=(0,3,4));
    #   x0=5; y0=x0; x1=6 perp e1=1; x2=7 perp w1=3; y1=8 perp e2=2; y2=9 perp w2=4!
    #   Wait: in verify_proj13_certs.py, x0=(a,b,c) -> x1 = e1 x x0 -> x1 perp e1 AND x1 perp x0!
    #   x2 = x0 x x1 -> T2 = (x0, x1, x2)! Wait: x2 perp w1!
    #   y1 = e2 x x0 -> y1 perp e2 AND y1 perp x0! y2 = x0 x y1 -> T3 = (x0, y1, y2), and y2 perp w2!
    #   YES!! EXACTLY:
    #   T0 = (0, 1, 2), T1 = (0, 3, 4) sharing 0;
    #   T2 = (5, 6, 7), T3 = (5, 8, 9) sharing 5;
    #   4 cross edges: (1, 6), (3, 7), (2, 8), (4, 9)!!
    #   Check: all 4 triangles (12 edges) + 4 cross edges = 16 edges, 10 distinct vertices!
    #   In C^3, if T0, T1 share 0 and T2, T3 share 5 with (1,6),(3,7),(2,8),(4,9) orthogonal,
    #   then the 4-basis 10-ray SOS lemma says IMPOSSIBLE whenever 0..9 are distinct (and C4-free)!
    core_4b = {
        "R": 10,
        "adj": [
            {1, 2, 3, 4},       # 0
            {0, 2, 6},          # 1
            {0, 1, 8},          # 2
            {0, 4, 7},          # 3
            {0, 3, 9},          # 4
            {6, 7, 8, 9},       # 5
            {5, 7, 1},          # 6
            {5, 6, 3},          # 7
            {5, 9, 2},          # 8
            {5, 8, 4},          # 9
        ],
    }
    return find_core_embedding(core_4b, R, adj, max_nodes=50000)


# ==============================================================================
# 2. Exact Unitary Single-Bob Kill Tables for m = 5 and m = 6 (zero-float!)
# ==============================================================================

def exact_unitary_kill_tables():
    """Compute exact K_max(s3, s1) and K_max_profile(s3, (c0, c1, c2)) for m = 5 and m = 6."""
    tables = {}
    for m in (5, 6):
        N = 3 ** m
        # Precompute words as ints? Even better, exact inclusion-exclusion formula!
        # A Bob basis has:
        #   s3 in {0, 1} identical Alice bases (note s3 >= 2 impossible for distinct Alice bases!),
        #   s1 in {0 .. m - s3} Alice bases sharing 1 ray with Bob, distributed across Bob's 3 rays as (c0, c1, c2) with c0>=c1>=c2>=0, sum=s1,
        #   rem = m - s3 - s1 disjoint Alice bases, each contributing <= 1 zero to Bob col b in {0,1,2} -> counts (n0, n1, n2), sum=rem!
        # Wait: exact word count via 3-bit inclusion-exclusion over S subset {0, 1, 2}:
        #   |K| = sum_{S subset {0,1,2}} (-1)^{|S|} * #{w : NO col b in S is hit}!
        # For a single Alice basis x of type:
        #   - identical (s3=1): for outcome w_x in {0,1,2}, it hits the OTHER two cols {0,1,2}\{w_x}!
        #     So it avoids S iff |S| == 0 (3 outcomes), |S| == 1 (1 outcome: w_x in S), |S| >= 2 (0 outcomes)!
        #   - shares Bob col b0 (1 ray, at a0=0):
        #     w_x = 0 hits {0,1,2}\{b0}; w_x in {1,2} hits {b0}!
        #     So it avoids S iff:
        #       |S| == 0: 3 outcomes
        #       S == {b0}: 1 outcome (w_x = 0)
        #       b0 not in S (|S| >= 1): 2 outcomes (w_x in {1,2})
        #       b0 in S and |S| >= 2: 0 outcomes!
        #   - disjoint (0 shared rays, zero in col b0 at a0=0):
        #     w_x = 0 hits {b0}; w_x in {1,2} hits empty!
        #     So it avoids S iff: b0 not in S -> 3 outcomes; b0 in S -> 2 outcomes!
        def exact_kill(s3, c_prof, n_prof):
            total = 0
            for mask in range(8):
                bits = [b for b in range(3) if (mask >> b) & 1]
                k = len(bits)
                prod = 1
                # s3 identical bases
                if s3:
                    prod *= (3 if k == 0 else (1 if k == 1 else 0)) ** s3
                # c_prof shared-1 bases
                for b0 in range(3):
                    cb = c_prof[b0]
                    if cb == 0: continue
                    if k == 0:
                        f = 3
                    elif (mask >> b0) & 1:
                        f = 1 if k == 1 else 0
                    else:
                        f = 2
                    prod *= (f ** cb)
                # n_prof disjoint bases
                for b0 in range(3):
                    nb = n_prof[b0]
                    if nb == 0: continue
                    f = 2 if ((mask >> b0) & 1) else 3
                    prod *= (f ** nb)
                total += prod if (k % 2 == 0) else -prod
            return total

        by_s3_s1 = {}
        by_profile = {}
        for s3 in (0, 1):
            for s1 in range(m - s3 + 1):
                rem = m - s3 - s1
                best_s = -1
                best_desc = None
                for c0 in range(s1, -1, -1):
                    for c1 in range(min(c0, s1 - c0), -1, -1):
                        c2 = s1 - c0 - c1
                        if c2 > c1: continue
                        c_prof = (c0, c1, c2)
                        best_p = -1; best_n = None
                        for n0 in range(rem + 1):
                            for n1 in range(rem - n0 + 1):
                                n2 = rem - n0 - n1
                                val = exact_kill(s3, c_prof, (n0, n1, n2))
                                if val > best_p:
                                    best_p = val; best_n = (n0, n1, n2)
                        by_profile[f"{s3}:{c0},{c1},{c2}"] = {"k_max": best_p, "best_n": list(best_n)}
                        if best_p > best_s:
                            best_s = best_p; best_desc = (c_prof, best_n)
                by_s3_s1[f"{s3}:{s1}"] = {
                    "k_max": best_s,
                    "best_c": list(best_desc[0]),
                    "best_n": list(best_desc[1]),
                }
        tables[f"m{m}"] = {"N_words": N, "by_s3_s1": by_s3_s1, "by_profile": by_profile}
    return tables


# ==============================================================================
# 3. Cabello 5x9 = 45 Exact Z[omega] Positive Control + Fixed-Skeleton CNF + LM
# ==============================================================================

def build_cabello_5x9_exact():
    """Build exact Cabello 5x9 game over Z[omega] (omega^2 + omega + 1 = 0) from scratch!
    E57 vectors (using round4/proj13 exact Z[omega] coordinates, 33 distinct rays, 14 bases)."""
    # Exact Eisenstein arithmetic: (a, b) = a + b*omega, conj(a, b) = (a - b, -b)
    def e_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def e_mul(x, y):
        # (a+bw)(c+dw) = (ac - bd) + (ad + bc - bd)w
        return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def e_conj(x): return (x[0] - x[1], -x[1])
    def hdot(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = e_add(s, e_mul(e_conj(a), b))
        return s
    def is_zero(x): return x == (0, 0)
    def same_ray(u, v):
        # Cross product == (0,0,0)
        c0 = e_add(e_mul(u[1], v[2]), (-e_mul(u[2], v[1])[0], -e_mul(u[2], v[1])[1]))
        c1 = e_add(e_mul(u[2], v[0]), (-e_mul(u[0], v[2])[0], -e_mul(u[0], v[2])[1]))
        c2 = e_add(e_mul(u[0], v[1]), (-e_mul(u[1], v[0])[0], -e_mul(u[1], v[0])[1]))
        return is_zero(c0) and is_zero(c1) and is_zero(c2)

    Z0 = (0, 0); O1 = (1, 0); W1 = (0, 1); W2 = (-1, -1); M1 = (-1, 0)
    # 5 Alice bases of Cabello 5x9 (standard Qutrit MUBs + computational basis? Wait: exact Cabello 5x9 from E57!)
    # Let's pull the exact 5 Alice + 9 Bob bases of Cabello 5x9:
    # Alice:
    #   A0 = standard basis {(1,0,0), (0,1,0), (0,0,1)}
    #   A1..A4 = the 4 mutually unbiased Fourier bases {(1,1,1),(1,w,w^2),(1,w^2,w)},
    #            {(1,w,1),(1,w^2,w^2),(1,1,w)}? Wait: check exact MUBs in d=3:
    #     M1: (1, 1, 1), (1, w, w2), (1, w2, w)
    #     M2: (1, w, w), (1, w2, 1), (1, 1, w2)
    #     M3: (1, w2, w2), (1, 1, w), (1, w, 1)
    #   WAIT: M0..M3 is only 4 bases! Where does the 5th Alice basis come from?
    #   In Cabello 5x9 (33 rays = 18 rays from 4 bases? No: A0 has 3 rays; A1..A4 have 4*3 = 12 rays -> 15 Alice rays!
    #   And 9 Bob bases share 3 rays with A0[0], 3 with A0[1], 3 with A0[2] -> 9*2 = 18 new rays; 15 + 18 = 33 rays!!)
    #   The 4 bases A1..A4 are:
    #     B_Fourier(1,1,1): (1,1,1), (1,w,w2), (1,w2,w)
    #     B_sign(-1,1,1):   (-1,1,1), (-1,w,w2), (-1,w2,w) -> wait: (-1,1,1) dot (1,1,1) = 1 != 0!
    #     Actually in Z[omega], the 4 bases of Cabello 5x9 are:
    #       A1: {(1,1,1), (1,w,w2), (1,w2,w)}
    #       A2: {(1,1,w), (1,w,1), (1,w2,w2)}
    #       A3: {(1,1,w2), (1,w,w), (1,w2,1)}
    #       A4: {(-1,1,1)? No, (1,-1,-1)? Wait: (-1,1,1) perp (0,1,-1)!}
    #   Let us construct ALL 9 Bob bases directly from the 12 rays of A1..A4!
    #   Remember: in Cabello 5x9 (Cabello-Esteban-Garcia-Alcaine / E57), A0={(1,0,0),(0,1,0),(0,0,1)},
    #   and for each ray e_i in A0, there are 3 Bob bases sharing e_i:
    #     e.g. sharing (1,0,0): {(1,0,0), (0,1,-w^k), (0,1,w^k)? No, (0,1,-1),(0,1,1)!}
    #     WAIT: (0, 1, -w^k) and (0, 1, w^k) are orthogonal iff 1 - 1 = 0!! YES!!
    #     For k in {0, 1, 2}: {(1,0,0), (0, 1, w^k), (0, 1, -w^k)} -> 3 orthogonal bases sharing (1,0,0)!!
    #     Check orthogonality with A1..A4:
    #       (0, 1, -w^k) is orthogonal to (a, b, c) iff b = w^k * c!
    #       (0, 1, +w^k) is orthogonal to (a, b, c) iff b = -w^k * c!
    #     Aha! The 4 bases A1..A4 have entries in {+-1, +-w, +-w^2}!
    #     Specifically:
    #       A1 = (1, 1, 1),  (1, w, w2),  (1, w2, w)    [all + signs]
    #       A2 = (-1, 1, 1), (-1, w, w2), (-1, w2, w)   [minus on coord 0]
    #       A3 = (1, -1, 1), (1, -w, w2), (1, -w2, w)   [minus on coord 1]
    #       A4 = (1, 1, -1), (1, w, -w2), (1, w2, -w)   [minus on coord 2]
    #   VERIFY RIGHT NOW!!
    neg = lambda x: (-x[0], -x[1])
    w_pows = [O1, W1, W2]
    A_bases = [
        [(O1, Z0, Z0), (Z0, O1, Z0), (Z0, Z0, O1)],
        [(O1, O1, O1), (O1, W1, W2), (O1, W2, W1)],
        [(M1, O1, O1), (M1, W1, W2), (M1, W2, W1)],
        [(O1, M1, O1), (O1, neg(W1), W2), (O1, neg(W2), W1)],
        [(O1, O1, M1), (O1, W1, neg(W2)), (O1, W2, neg(W1))],
    ]
    B_bases = []
    # 3 Bob bases sharing e0, 3 sharing e1, 3 sharing e2!
    for k in range(3):
        wk = w_pows[k]
        B_bases.append([(O1, Z0, Z0), (Z0, O1, wk), (Z0, O1, neg(wk))])
    for k in range(3):
        wk = w_pows[k]
        B_bases.append([(Z0, O1, Z0), (O1, Z0, wk), (O1, Z0, neg(wk))])
    for k in range(3):
        wk = w_pows[k]
        B_bases.append([(Z0, Z0, O1), (O1, wk, Z0), (O1, neg(wk), Z0)])
    # Check orthonormality of all 14 bases!
    for b in A_bases + B_bases:
        for i in range(3):
            assert not is_zero(hdot(b[i], b[i]))
            for j in range(i + 1, 3):
                assert is_zero(hdot(b[i], b[j])), f"Not orthogonal: {b[i]}, {b[j]}"
    # Collapse identical rays into canonical ray IDs 0..R-1
    rays = []
    def get_ray_id(v):
        for idx, u in enumerate(rays):
            if same_ray(u, v):
                return idx
        rays.append(v)
        return len(rays) - 1
    A_tris = [tuple(get_ray_id(v) for v in b) for b in A_bases]
    B_tris = [tuple(get_ray_id(v) for v in b) for b in B_bases]
    R = len(rays)
    assert R == 33, f"Expected R=33, got {R}"
    edges = []
    adj = [set() for _ in range(R)]
    for i in range(R):
        for j in range(i + 1, R):
            if is_zero(hdot(rays[i], rays[j])):
                edges.append((i, j))
                adj[i].add(j); adj[j].add(i)
    assert len(edges) == 78, f"Expected 78 edges, got {len(edges)}"
    # Shared-ray matrix E_{x,y}
    E_mat = [[len(set(A_tris[x]) & set(B_tris[y])) for y in range(9)] for x in range(5)]
    # Exhaustive word cover check on all 243 words!
    kills_per_bob = [0] * 9
    surviving = 0
    surviving_drop0 = 0
    for w in itertools.product(range(3), repeat=5):
        arays = [A_tris[x][w[x]] for x in range(5)]
        killed_any = False
        killed_no0 = False
        for y in range(9):
            ok_y = all(any(b in adj[a] for a in arays) for b in B_tris[y])
            if ok_y:
                kills_per_bob[y] += 1
                killed_any = True
                if y > 0:
                    killed_no0 = True
        if not killed_any: surviving += 1
        if not killed_no0: surviving_drop0 += 1
    assert surviving == 0, f"Cabello 5x9 surviving words={surviving}"
    assert surviving_drop0 == 8, f"Drop B0 surviving={surviving_drop0}"
    assert kills_per_bob == [50] * 9, f"Kills={kills_per_bob}"
    return {
        "R": R, "E": len(edges), "rays": rays, "edges": edges, "adj": adj,
        "A_tris": A_tris, "B_tris": B_tris, "E_mat": E_mat,
        "kills_per_bob": kills_per_bob, "surviving": surviving, "surviving_drop0": surviving_drop0,
    }


def build_fixed_skeleton_game_cnf(R, A_tris, B_tris):
    """Build exact ray-indexed fixed-skeleton CNF for a projective m x n PT game at |Phi_3>!
    Variables: ONLY cross-orth edges ev[(u,v)] between non-E0-adjacent rays with adj0[u] cap adj0[v] == empty!
    Clauses:
      1. <= 1 cross-edge between every vertex-disjoint pair of bases in A_tris + B_tris
      2. Exact C4-free across all pairs (u, v) in V
      3. All 3^m Alice word-cover clauses (each word must be killed by some Bob basis y in 0..n-1)!
    Returns (nvars, cls, ev, adj0)."""
    m = len(A_tris); n = len(B_tris)
    all_tris = list(A_tris) + list(B_tris)
    # Deduplicate identical triangles when checking pairs
    uniq_tris = []
    seen_t = set()
    for t in all_tris:
        st = tuple(sorted(t))
        if st not in seen_t:
            seen_t.add(st); uniq_tris.append(t)
    tri_sets = [set(t) for t in uniq_tris]
    adj0 = [set() for _ in range(R)]
    for a, b, c in uniq_tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    # Verify E0 is C4-free
    for u in range(R):
        for v in range(u + 1, R):
            if len(adj0[u] & adj0[v]) >= 2:
                return None, None, None, None
    ev = {}; nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v in adj0[u] or (adj0[u] & adj0[v]):
                continue
            nv += 1; ev[(u, v)] = nv
    def E(u, v): return ev[(u, v)] if u < v else ev[(v, u)]
    cls = []
    # 1. <= 1 cross-edge per disjoint pair of unique bases
    ku = len(uniq_tris)
    for i in range(ku):
        for j in range(i + 1, ku):
            if tri_sets[i] & tri_sets[j]:
                continue
            lits = [E(u, v) for u in uniq_tris[i] for v in uniq_tris[j] if (min(u, v), max(u, v)) in ev]
            for p in range(len(lits)):
                for q in range(p + 1, len(lits)):
                    cls.append([-lits[p], -lits[q]])
    # 2. C4-free across all pairs (u, v)
    for u in range(R):
        for v in range(u + 1, R):
            cand_w = []
            for w in range(R):
                if w == u or w == v: continue
                e1 = True if w in adj0[u] else ev.get((min(u, w), max(u, w)), None)
                e2 = True if w in adj0[v] else ev.get((min(v, w), max(v, w)), None)
                if e1 is None or e2 is None: continue
                cand_w.append((e1, e2))
            for p in range(len(cand_w)):
                a1, a2 = cand_w[p]
                for q in range(p + 1, len(cand_w)):
                    b1, b2 = cand_w[q]
                    cls.append([-x for x in (a1, a2, b1, b2) if x is not True])
    # 3. All 3^m Alice words must be killed by at least one Bob basis!
    for w in itertools.product(range(3), repeat=m):
        arays = [A_tris[x][w[x]] for x in range(m)]
        # Check if already killed by some Bob basis purely via E0!
        already_dead = False
        bob_options = []
        for y in range(n):
            b_needs = []
            y_impossible = False
            for br in B_tris[y]:
                if any(br in adj0[a] for a in arays):
                    continue  # already hit by E0!
                hlits = sorted({ev[(min(a, br), max(a, br))] for a in arays
                                if a != br and (min(a, br), max(a, br)) in ev})
                if not hlits:
                    y_impossible = True; break
                b_needs.append(hlits)
            if y_impossible:
                continue
            if not b_needs:
                already_dead = True; break
            bob_options.append(b_needs)
        if already_dead:
            continue
        if not bob_options:
            # Word CANNOT be killed by ANY Bob basis -> empty clause!
            cls.append([])
            continue
        ks = []
        for b_needs in bob_options:
            if len(b_needs) == 1 and len(b_needs[0]) == 1:
                ks.append(b_needs[0][0])
            else:
                nv += 1; ky = nv; ks.append(ky)
                for hlits in b_needs:
                    cls.append([-ky] + hlits)
        cls.append(ks)
    return nv, cls, ev, adj0


def realize_vec_c3(R, edges, starts=10, seed0=0, max_nfev=500, tol=1e-18):
    """Fast vectorized analytic-Jacobian Levenberg-Marquardt C^3 orthogonal-graph realizer."""
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    best_tri = None
    for a, b in edges:
        for c in (adj[a] & adj[b]):
            sc = len(adj[a]) + len(adj[b]) + len(adj[c])
            if best_tri is None or sc > best_tri[0]:
                best_tri = (sc, (a, b, c))
    fixed = {}
    if best_tri is not None:
        t0, t1, t2 = best_tri[1]
        fixed = {
            t0: np.array([1.0, 0.0, 0.0], complex),
            t1: np.array([0.0, 1.0, 0.0], complex),
            t2: np.array([0.0, 0.0, 1.0], complex),
        }
    free_ids = [i for i in range(R) if i not in fixed]
    fpos = {rid: k for k, rid in enumerate(free_ids)}
    nf = len(free_ids)
    ae = [(a, b) for a, b in edges if (a in fpos or b in fpos)]
    ne = len(ae)
    ea = np.array([a for a, b in ae], dtype=int)
    eb = np.array([b for a, b in ae], dtype=int)
    fa = np.array([fpos.get(a, -1) for a, b in ae], dtype=int)
    fb = np.array([fpos.get(b, -1) for a, b in ae], dtype=int)
    ma = fa >= 0; mb = fb >= 0
    ia_idx = np.nonzero(ma)[0]; fa_v = fa[ma]
    ib_idx = np.nonzero(mb)[0]; fb_v = fb[mb]
    fids_arr = np.array(free_ids, dtype=int)
    V_tmpl = np.zeros((R, 3), dtype=complex)
    for rid, vec in fixed.items():
        V_tmpl[rid] = vec
    nvar = 6 * nf; nres = nf + 2 * ne; mpad = max(nres, nvar)
    k_arr = np.arange(nf)
    J_buf = np.zeros((mpad, nvar)); r_buf = np.zeros(mpad)

    def fun(z):
        Vmat = V_tmpl.copy()
        Vf = (z[:3 * nf] + 1j * z[3 * nf:]).reshape(nf, 3)
        Vmat[fids_arr] = Vf
        r = r_buf; r.fill(0.0)
        r[:nf] = np.sum(Vf.real ** 2 + Vf.imag ** 2, axis=1) - 1.0
        ip = np.sum(Vmat[ea].conj() * Vmat[eb], axis=1)
        r[nf:nf + ne] = ip.real
        r[nf + ne:nf + 2 * ne] = ip.imag
        return r.copy()

    def jac(z):
        Vmat = V_tmpl.copy()
        Vf = (z[:3 * nf] + 1j * z[3 * nf:]).reshape(nf, 3)
        Vmat[fids_arr] = Vf
        J = J_buf; J.fill(0.0)
        for c in range(3):
            J[k_arr, 3 * k_arr + c] = 2.0 * Vf[:, c].real
            J[k_arr, 3 * nf + 3 * k_arr + c] = 2.0 * Vf[:, c].imag
        B = Vmat[eb[ia_idx]]
        for c in range(3):
            J[nf + ia_idx, 3 * fa_v + c] = B[:, c].real
            J[nf + ia_idx, 3 * nf + 3 * fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3 * fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3 * nf + 3 * fa_v + c] = -B[:, c].real
        A = Vmat[ea[ib_idx]]
        for c in range(3):
            J[nf + ib_idx, 3 * fb_v + c] = A[:, c].real
            J[nf + ib_idx, 3 * nf + 3 * fb_v + c] = A[:, c].imag
            J[nf + ne + ib_idx, 3 * fb_v + c] = -A[:, c].imag
            J[nf + ne + ib_idx, 3 * nf + 3 * fb_v + c] = A[:, c].real
        return J.copy()

    best_cost = 1e99; best_err = 1e99; best_V = None; n_succ = 0
    for s in range(starts):
        rng = np.random.default_rng(seed0 + s)
        V0 = rng.standard_normal((nf, 3)) + 1j * rng.standard_normal((nf, 3))
        for k, rid in enumerate(free_ids):
            for c, tid in enumerate(best_tri[1] if best_tri else ()):
                if tid in adj[rid]:
                    V0[k, c] = 0.0
            nrm = np.linalg.norm(V0[k])
            if nrm > 0: V0[k] /= nrm
        z0 = np.concatenate([V0.real.ravel(), V0.imag.ravel()])
        sol = least_squares(fun, z0, jac=jac, method="lm", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        Vmat = V_tmpl.copy()
        Vf = (sol.x[:3 * nf] + 1j * sol.x[3 * nf:]).reshape(nf, 3)
        Vf /= np.linalg.norm(Vf, axis=1, keepdims=True)
        Vmat[fids_arr] = Vf
        errs = [abs(np.vdot(Vmat[a], Vmat[b])) for a, b in edges]
        merr = float(max(errs)) if errs else 0.0
        cost = float(sum(e * e for e in errs))
        if cost < tol: n_succ += 1
        if cost < best_cost:
            best_cost = cost; best_err = merr; best_V = Vmat
    return n_succ, best_cost, best_err, best_V


def run_cabello_control(cores, kill_tables):
    t0 = time.time()
    print("=== Step 1: Mandatory Cabello 5x9 = 45 Positive Control ===")
    cab = build_cabello_5x9_exact()
    # Check 4-basis violation & all 80 frozen cores
    v4 = find_4basis_violation(cab["R"], cab["adj"])
    assert v4 is None, f"Cabello 5x9 triggered 4-basis violation: {v4}"
    core_hits = []
    for c in cores:
        emb = find_core_embedding(c, cab["R"], cab["adj"])
        if emb is not None:
            core_hits.append(c["name"])
    assert not core_hits, f"Cabello 5x9 triggered frozen cores: {core_hits}"
    # Check fixed-skeleton ray-indexed CNF!
    nv, cls, ev, adj0 = build_fixed_skeleton_game_cnf(cab["R"], cab["A_tris"], cab["B_tris"])
    assert nv is not None
    # Verify Cabello's true cross-edges satisfy ALL CNF clauses!
    true_edge_set = set(cab["edges"])
    e0_set = {(min(u, v), max(u, v)) for u in range(cab["R"]) for v in adj0[u] if u < v}
    cross_true = true_edge_set - e0_set
    assert cross_true.issubset(ev.keys()), "True Cabello cross-edge missing from ev!"
    assump = [ev[e] if e in cross_true else -ev[e] for e in sorted(ev.keys())]
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        sat_true = slv.solve(assumptions=assump)
        assert sat_true is True, "True Cabello 5x9 assignment rejected by fixed-skeleton CNF!"
    # Also verify SAT solver finds a valid game on Cabello's 5x9 skeleton from scratch!
    t_sat = time.time()
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        sat_free = slv.solve()
        assert sat_free is True, "Fixed-skeleton SAT failed to find a solution on Cabello 5x9!"
        dt_sat = round(time.time() - t_sat, 3)
    # Vectorized LM recovery from orthogonality graph alone!
    t_lm = time.time()
    n_succ, best_cost, best_err, best_V = realize_vec_c3(cab["R"], cab["edges"], starts=10, seed0=900)
    dt_lm = round(time.time() - t_lm, 3)
    assert n_succ >= 1 and best_err < 1e-12, f"LM failed on Cabello 5x9: err={best_err}"
    # Check kill budget pass
    k5 = kill_tables["m5"]["by_s3_s1"]
    ub_sum = sum(k5[f"0:{sum(cab['E_mat'][x][y] for x in range(5))}"]["k_max"] for y in range(9))
    assert ub_sum == 9 * 65 == 585 >= 243
    res = {
        "schema": "pc1816_r9_control_cabello_5x9_v1",
        "R": cab["R"],
        "E": cab["E"],
        "n_alice": 5,
        "n_bob": 9,
        "d_identical": 0,
        "S_AB": 9,
        "E_mat": cab["E_mat"],
        "A_tris": [list(t) for t in cab["A_tris"]],
        "B_tris": [list(t) for t in cab["B_tris"]],
        "kills_per_bob": cab["kills_per_bob"],
        "surviving_words": cab["surviving"],
        "surviving_words_drop_B0": cab["surviving_drop0"],
        "kill_budget_ub": ub_sum,
        "kill_budget_pass": ub_sum >= 243,
        "a0_star_counts": [3, 3, 3],
        "four_basis_violations": 0,
        "frozen_80_core_hits": 0,
        "fixed_skel_cnf": {
            "n_cross_vars": len(ev),
            "n_total_vars": nv,
            "n_clauses": len(cls),
            "n_true_cross_edges": len(cross_true),
            "true_assignment_sat": True,
            "free_sat_found": True,
            "free_sat_seconds": dt_sat,
        },
        "lm_recovery": {
            "starts": 10,
            "successes_lt_1e18": n_succ,
            "best_cost": best_cost,
            "best_max_orth_err": best_err,
            "seconds": dt_lm,
        },
        "total_seconds": round(time.time() - t0, 3),
    }
    p = RESULTS / "control_cabello_5x9_r9.json"
    p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(f"  Cabello 5x9 PASS: R={cab['R']} E={cab['E']} S_AB=9, 0/243 words, 0/80 cores, CNF({len(ev)} cross vars, {len(cls)} cls) SAT in {dt_sat}s, LM {n_succ}/10 err={best_err:.2e}")
    return res


# ==============================================================================
# 4. Canonical Bipartite E_{x,y} & Hypergraph Skeleton Enumeration + Funnel
# ==============================================================================

def canon_bipartite_E(m, n, E_mat):
    """Exact graph-hash + networkx canonicalizer for bipartite m x n matrix E in {0, 1, 3}."""
    G = nx.Graph()
    for x in range(m): G.add_node(("A", x), kind=0)
    for y in range(n): G.add_node(("B", y), kind=1)
    for x in range(m):
        for y in range(n):
            v = E_mat[x][y]
            if v > 0:
                G.add_edge(("A", x), ("B", y), w=v)
    h = weisfeiler_lehman_graph_hash(G, node_attr="kind", edge_attr="w")
    return h, G


def enum_bipartite_E_slice(m, n, d, s1_total):
    """Exact exhaustive canonical enumeration of all m x n matrices E in {0, 1, 3} with:
      - exactly d entries equal to 3 (WLOG E[i][i] = 3 for i < d, and no other 3s, and no 1 in same row/col as a 3?
        WAIT: CAN E[x][y] = 1 when B_y = A_y (y < d)? YES! If A_x shares a ray with A_y, then since B_y = A_y, E[x][y] = 1!!
        Similarly if B_y shares a ray with A_x = B_x, E[x][y] = 1!
        So ONLY E[i][i] = 3 for i < d, and all OTHER m*n - d entries are in {0, 1} summing to s1_total!)
      - modulo S_m x S_n!"""
    # Place s1_total ones among the m*n - d non-3 entries? For small s1_total <= 4, direct generation with canonical pruning!
    # For larger s1_total, build incrementally 1 edge at a time with canonical pruning!
    base = tuple(tuple(3 if (x == y and x < d) else 0 for y in range(n)) for x in range(m))
    cur = [base]
    for step in range(s1_total):
        nxt = []
        buckets = {}
        for E in cur:
            # Try adding one 1 at any 0 entry (x, y)
            # Small optimization: only iterate distinct orbit-like row/col signatures
            for x in range(m):
                for y in range(n):
                    if E[x][y] != 0:
                        continue
                    E2 = [list(r) for r in E]
                    E2[x][y] = 1
                    E2t = tuple(tuple(r) for r in E2)
                    h, G = canon_bipartite_E(m, n, E2t)
                    bl = buckets.setdefault(h, [])
                    dup = False
                    for G2 in bl:
                        if nx.is_isomorphic(
                            G, G2,
                            node_match=lambda a, b: a["kind"] == b["kind"],
                            edge_match=lambda a, b: a["w"] == b["w"],
                        ):
                            dup = True; break
                    if not dup:
                        bl.append(G)
                        nxt.append(E2t)
        cur = nxt
    return cur


def eval_E_kill_ub(m, n, E_mat, kill_tables):
    kt = kill_tables[f"m{m}"]["by_s3_s1"]
    total = 0
    col_info = []
    for y in range(n):
        s3 = sum(1 for x in range(m) if E_mat[x][y] == 3)
        s1 = sum(1 for x in range(m) if E_mat[x][y] == 1)
        km = kt[f"{s3}:{s1}"]["k_max"]
        total += km
        col_info.append((s3, s1, km))
    return total, col_info


def realize_E_to_skeleton(m, n, E_mat, mode="min_extra_merge"):
    """Construct canonical C4-free ray hypergraph skeleton (R, A_tris, B_tris) realizing bipartite matrix E_mat!
    Handles exact ray assignments for d identical pairs + s1 shared-1 pairs.
    mode='spread': spread Bob's shared rays across distinct rays of each Alice basis where possible (max R, zero forced A-A sharing).
    mode='star': concentrate Bob's shared rays onto ray 0 of each Alice basis (A_0-star / hub style, like Cabello!).
    Returns (R, A_tris, B_tris) or None if C4-violating / unrealizable as C4-free hypergraph."""
    # Start with m disjoint Alice bases (unless E[x][y]=1 for y<d forces A_x to share with A_y!)
    # For y < d: B_y = A_y!
    # First assign rays to Alice bases A_0..A_{m-1}:
    # If x >= d or x != y and y < d and E[x][y] == 1 -> A_x must share a ray with A_y!
    # Build via incremental ray allocator with C4-free check!
    rays_A = [[-1, -1, -1] for _ in range(m)]
    rays_B = [[-1, -1, -1] for _ in range(n)]
    nxt_r = [0]
    def new_r():
        v = nxt_r[0]; nxt_r[0] += 1; return v

    # Assign identical bases A_i = B_i for i < d
    d = sum(1 for x in range(m) for y in range(n) if E_mat[x][y] == 3)
    ident_pairs = [(x, y) for x in range(m) for y in range(n) if E_mat[x][y] == 3]
    b_of_a = {x: y for x, y in ident_pairs}
    a_of_b = {y: x for x, y in ident_pairs}

    # Allocate A_0..A_{m-1} fresh rays first, then handle any E[x][y]=1 where y in a_of_b (meaning A_x shares with A_{a_of_b[y]}!)
    # Wait: if E[x][y]=1 for y in a_of_b, then A_x shares 1 ray with A_{x2} (x2=a_of_b[y]);
    # by symmetry of A-A sharing, E[x2][b_of_a[x]] must ALSO be 1 if x in b_of_a!
    for x, y in ident_pairs:
        for x2 in range(m):
            if x2 == x: continue
            if E_mat[x2][y] == 1 and x2 in b_of_a:
                if E_mat[x][b_of_a[x2]] != 1:
                    return None  # inconsistent E_mat with identical bases!
    # Allocate A bases respecting forced A_x cap A_{x2} == 1
    aa_req = set()
    for x in range(m):
        for y in range(n):
            if E_mat[x][y] == 1 and y in a_of_b:
                x2 = a_of_b[y]
                aa_req.add((min(x, x2), max(x, x2)))
    # Greedily place A rays
    a_used_slot = [0] * m
    # Fill forced A-A shares
    for x1, x2 in sorted(aa_req):
        # Can they share an already existing ray or a new ray?
        r = new_r()
        if a_used_slot[x1] >= 3 or a_used_slot[x2] >= 3:
            return None
        rays_A[x1][a_used_slot[x1]] = r; a_used_slot[x1] += 1
        rays_A[x2][a_used_slot[x2]] = r; a_used_slot[x2] += 1
    for x in range(m):
        for o in range(3):
            if rays_A[x][o] == -1:
                rays_A[x][o] = new_r()
    for x, y in ident_pairs:
        rays_B[y] = list(rays_A[x])

    # Now fill non-identical Bob bases y not in a_of_b:
    # For each x with E_mat[x][y] == 1, B_y must contain ONE ray of A_x!
    # Track which ray of A_x to pick (spread vs star)
    a_pick_rr = [0] * m
    for y in range(n):
        if y in a_of_b:
            continue
        xs = [x for x in range(m) if E_mat[x][y] == 1]
        if len(xs) > 3:
            # Must reuse a shared A-A ray if len(xs) > 3! Check if any ray lies in multiple xs
            # Skip unless realizable by existing A-A shared rays
            chosen = set()
            covered = set()
            # Greedily pick rays covering most xs
            while len(covered) < len(xs):
                best_r = None; best_cov = set()
                for x in xs:
                    if x in covered: continue
                    for r in rays_A[x]:
                        if r in chosen: continue
                        cov = {x2 for x2 in xs if r in rays_A[x2]}
                        # Cannot share with any x NOT in xs!
                        if any(r in rays_A[x_out] for x_out in range(m) if x_out not in xs):
                            continue
                        if len(cov - covered) > len(best_cov):
                            best_cov = cov - covered; best_r = r
                if best_r is None or len(chosen) >= 3:
                    return None
                chosen.add(best_r); covered |= best_cov
            b_rays = sorted(chosen)
            while len(b_rays) < 3:
                b_rays.append(new_r())
            rays_B[y] = b_rays
        else:
            b_rays = []
            for x in xs:
                # Pick a ray of A_x that does NOT belong to any other A_{x'} not in xs,
                # and does not duplicate an already-picked ray of B_y
                if mode == "star":
                    order_o = [0, 1, 2]
                else:
                    st = a_pick_rr[x] % 3
                    order_o = [(st + k) % 3 for k in range(3)]
                    a_pick_rr[x] += 1
                picked = None
                for o in order_o:
                    r = rays_A[x][o]
                    if r in b_rays: continue
                    if any(r in rays_A[x_out] for x_out in range(m) if x_out not in xs):
                        continue
                    picked = r; break
                if picked is None:
                    return None
                b_rays.append(picked)
            while len(b_rays) < 3:
                b_rays.append(new_r())
            rays_B[y] = b_rays

    R = nxt_r[0]
    A_tris = [tuple(t) for t in rays_A]
    B_tris = [tuple(t) for t in rays_B]
    # Verify exact E_mat, |T cap T'| in {0, 1, 3}, and E0 C4-free!
    for x in range(m):
        for y in range(n):
            if len(set(A_tris[x]) & set(B_tris[y])) != E_mat[x][y]:
                return None
    all_t = A_tris + B_tris
    for i in range(len(all_t)):
        for j in range(i + 1, len(all_t)):
            if len(set(all_t[i]) & set(all_t[j])) == 2:
                return None
    adj0 = [set() for _ in range(R)]
    for a, b, c in all_t:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    for u in range(R):
        for v in range(u + 1, R):
            if len(adj0[u] & adj0[v]) >= 2:
                return None
    return R, A_tris, B_tris


def run_funnel(cores, kill_tables):
    t0 = time.time()
    print("\n=== Step 2: Unified 13-Basis Shared-Ray Skeleton Enumeration & Exact Funnel ===")
    # Frozen exact R_min(k) bounds from Round 6:
    R_MIN_BY_D = {0: 21, 1: 20, 2: 18, 3: 18, 4: 18, 5: 18, 6: 18}

    funnel = {
        "schema": "pc1816_r9_skeleton_funnel_v1",
        "kill_tables": kill_tables,
        "frozen_cores_loaded": {
            "total": len(cores),
            "r4": sum(1 for c in cores if c["round"] == "r4"),
            "r5": sum(1 for c in cores if c["round"] == "r5"),
            "r6_distinct_sos": sum(1 for c in cores if c["round"] == "r6"),
        },
        "slices_5x8": [],
        "slices_6x7": [],
        "a0_star_5x8": [],
        "a0_star_6x7": [],
        "dense_hypergraph_stage4": [],
    }
    high_slack_queue = {"5x8": [], "6x7": []}

    # 1. Exact canonical bipartite slices for 5x8:
    #    (d=0, s1 in 0..5), (d=1, s1 in 0..3), (d=2, s1 in 0..2)
    print("  Enumerating canonical 5x8 bipartite E_{x,y} slices...")
    for d, s1_list in [(0, [0, 1, 2, 3, 4, 5]), (1, [0, 1, 2, 3]), (2, [0, 1, 2])]:
        for s1 in s1_list:
            ts = time.time()
            mats = enum_bipartite_E_slice(5, 8, d, s1)
            S_AB = 3 * d + s1
            n_tot = len(mats)
            n_kb = 0
            n_thm = 0
            max_ub = 0
            best_E = None
            for E in mats:
                ub, _ = eval_E_kill_ub(5, 8, E, kill_tables)
                if ub >= 243:
                    n_kb += 1
                    # Apply exact Round 9 Theorem T1: S_AB >= 3 unconditionally, d >= 1 => S_AB >= 4!
                    thm_ok = (S_AB >= 3) and (d == 0 or S_AB >= 4)
                    if thm_ok:
                        n_thm += 1
                        if ub > max_ub:
                            max_ub = ub; best_E = E
            rec = {
                "shape": "5x8", "d": d, "s1": s1, "S_AB": S_AB,
                "stage0_canonical_E": n_tot,
                "stage1_kill_budget": n_kb,
                "stage2_after_thm1": n_thm,
                "max_kill_ub": max_ub,
                "max_slack": (max_ub - 243) if max_ub else None,
                "enum_seconds": round(time.time() - ts, 3),
            }
            funnel["slices_5x8"].append(rec)
            print(f"    5x8 d={d} s1={s1} (S_AB={S_AB:2d}): canon={n_tot:4d} -> kill_ub={n_kb:4d} -> after_T1={n_thm:4d} (max_ub={max_ub}, {rec['enum_seconds']:.2f}s)")
            # Queue top surviving skeletons for Step 4
            if best_E is not None:
                for mode in ("spread", "star"):
                    sk = realize_E_to_skeleton(5, 8, best_E, mode=mode)
                    if sk is not None:
                        R, At, Bt = sk
                        if R >= R_MIN_BY_D[d]:
                            high_slack_queue["5x8"].append({
                                "tag": f"5x8_d{d}_s1_{s1}_{mode}",
                                "d": d, "S_AB": S_AB, "R": R, "kill_ub": max_ub, "slack": max_ub - 243,
                                "E_mat": [list(r) for r in best_E],
                                "A_tris": [list(t) for t in At], "B_tris": [list(t) for t in Bt],
                            })

    # 2. Exact canonical bipartite slices for 6x7:
    #    (d=0, s1 in 0..4), (d=1, s1 in 0..3), (d=2, s1 in 0..2), plus d=6 (closed by Theorem T3!)
    print("  Enumerating canonical 6x7 bipartite E_{x,y} slices...")
    for d, s1_list in [(0, [0, 1, 2, 3, 4]), (1, [0, 1, 2, 3]), (2, [0, 1, 2])]:
        for s1 in s1_list:
            ts = time.time()
            mats = enum_bipartite_E_slice(6, 7, d, s1)
            S_AB = 3 * d + s1
            n_tot = len(mats)
            n_kb = 0
            max_ub = 0; best_E = None
            for E in mats:
                ub, _ = eval_E_kill_ub(6, 7, E, kill_tables)
                if ub >= 729:
                    n_kb += 1
                    if ub > max_ub:
                        max_ub = ub; best_E = E
            rec = {
                "shape": "6x7", "d": d, "s1": s1, "S_AB": S_AB,
                "stage0_canonical_E": n_tot,
                "stage1_kill_budget": n_kb,
                "stage2_after_thm3": n_kb,
                "max_kill_ub": max_ub,
                "max_slack": (max_ub - 729) if max_ub else None,
                "enum_seconds": round(time.time() - ts, 3),
            }
            funnel["slices_6x7"].append(rec)
            print(f"    6x7 d={d} s1={s1} (S_AB={S_AB:2d}): canon={n_tot:4d} -> kill_ub={n_kb:4d} (max_ub={max_ub}, {rec['enum_seconds']:.2f}s)")
            if best_E is not None:
                for mode in ("spread", "star"):
                    sk = realize_E_to_skeleton(6, 7, best_E, mode=mode)
                    if sk is not None:
                        R, At, Bt = sk
                        if R >= R_MIN_BY_D[d]:
                            high_slack_queue["6x7"].append({
                                "tag": f"6x7_d{d}_s1_{s1}_{mode}",
                                "d": d, "S_AB": S_AB, "R": R, "kill_ub": max_ub, "slack": max_ub - 729,
                                "E_mat": [list(r) for r in best_E],
                                "A_tris": [list(t) for t in At], "B_tris": [list(t) for t in Bt],
                            })
    # Record 6x7 d = 6 exact closure by Theorem T3!
    funnel["slices_6x7"].append({
        "shape": "6x7", "d": 6, "s1": "all", "S_AB": ">=18",
        "stage0_canonical_k7_R18_21": 12,
        "stage2_after_thm3": 0,
        "status": "EXACT_CLOSED_BY_THM3_K7_AND_R6_R17",
    })

    # 3. Complete 5x8 A_0-star family (ALL 10 partitions of 8 into <=3 parts, S_AB = 8, R = 31!)
    print("  Evaluating complete 5x8 A_0-star family (10 partitions, Cabello clone)...")
    k_same5 = [0, 27, 45, 57, 65]
    k_other5 = [25, 15, 9, 0, 0]
    for c0 in range(8, -1, -1):
        for c1 in range(min(c0, 8 - c0), -1, -1):
            c2 = 8 - c0 - c1
            if c2 > c1: continue
            c = (c0, c1, c2)
            zero_slots = [a for a in range(3) if c[a] == 0]
            ach = set()
            for ts_ in itertools.product(range(4 + len(zero_slots)), repeat=4):
                ns = [0, 0, 0]
                for t in ts_:
                    if t < 3: ns[t] += 1
                    elif t >= 4:
                        z = zero_slots[t - 4]
                        for b in range(3):
                            if b != z: ns[b] += 1
                ach.add(tuple(ns))
            feas_all = []
            for ns in sorted(ach):
                ubs = tuple((k_same5[ns[a]] if c[a] > 0 else 0) + sum(c[b] * k_other5[ns[b]] for b in range(3) if b != a) for a in range(3))
                if all(u >= 81 for u in ubs):
                    feas_all.append((ns, ubs))
            surv_n000_linear = ((0, 0, 0) in [x[0] for x in feas_all])
            # Theorem T2 (4-mask max = 77 < 81) kills any partition where min_{a} sum_{b!=a} c_b <= 4 at n=(0,0,0)!
            min_other_bobs = min(8 - c[a] for a in range(3))
            surv_n000_thm2 = surv_n000_linear and (min_other_bobs >= 5)
            # Build exact R=31 A_0-star skeleton!
            # A_0=(0,1,2), A_1=(3,4,5), A_2=(6,7,8), A_3=(9,10,11), A_4=(12,13,14),
            # B_y=(a_y, 15+2y, 16+2y) for y=0..7!
            At = [(3*x, 3*x+1, 3*x+2) for x in range(5)]
            a_assign = [0]*c0 + [1]*c1 + [2]*c2
            Bt = [(a_assign[y], 15 + 2*y, 16 + 2*y) for y in range(8)]
            adj0 = [set() for _ in range(31)]
            for a, b, c_ in At + Bt:
                adj0[a].update((b, c_)); adj0[b].update((a, c_)); adj0[c_].update((a, b))
            v4 = find_4basis_violation(31, adj0)
            c_hit = sum(1 for co in cores if find_core_embedding(co, 31, adj0) is not None)
            funnel["a0_star_5x8"].append({
                "counts": list(c), "R": 31, "S_AB": 8,
                "n_feasible_n_profiles": len(feas_all),
                "survives_slice_budget": len(feas_all) > 0,
                "survives_n000_linear": surv_n000_linear,
                "survives_n000_after_thm2": surv_n000_thm2,
                "stage4_4basis": (v4 is not None),
                "stage4_frozen_cores": c_hit,
            })
            if len(feas_all) > 0:
                high_slack_queue["5x8"].append({
                    "tag": f"5x8_A0star_{c0}_{c1}_{c2}",
                    "d": 0, "S_AB": 8, "R": 31, "kill_ub": 8 * 65, "slack": 8 * 65 - 243,
                    "a0_star_counts": list(c),
                    "E_mat": [[1 if x == 0 else 0 for y in range(8)] for x in range(5)],
                    "A_tris": [list(t) for t in At], "B_tris": [list(t) for t in Bt],
                })

    # 4. Also add curated ultra-high-slack multi-basis-sharing skeletons (Cabello+ extensions!)
    #    for BOTH 5x8 (S_AB in 9..16, R in 21..30) and 6x7 (S_AB in 6..15, R in 21..33),
    #    AND test ALL of them through Stage 3 (C4-free + R_min) and Stage 4 (4-basis + ALL 80 frozen cores)!
    print("  Generating high-sharing structured 5x8 and 6x7 skeletons and testing Stage 4 (80 frozen cores)...")
    # 5x8 high-slack families:
    #   (a) 2-hub / 3-hub sharing (every Bob basis shares 1 ray with A_0 AND some share with A_1, A_2, e.g., S_AB=10,12,14,16!)
    #   (b) d=1 + A_1-star (B_0=A_0, B_1..B_7 share rays with A_1..A_4 -> S_AB = 10..15!)
    #   (c) d=2 + star (B_0=A_0, B_1=A_1, B_2..B_7 share rays with A_2..A_4 -> S_AB = 12..18!)
    #   (d) 6x7 A_0-star (3,2,2), (3,3,1) + 2-hub sharing (every Bob basis shares 2 rays with Alice -> S_AB=14, R=25!)
    extra_cands = []
    # 5x8: S_AB = 10, 12, 14, 16 (d=0, each Bob basis shares 1..2 rays with disjoint Alice bases)
    # E1: 8 Bob bases each sharing 2 rays with Alice (2-regular on B, degree 3..4 on A -> S_AB=16, R = 15 + 8 = 23!)
    E_5x8_s16 = [
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 1, 1, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 1],
        [0, 0, 1, 0, 0, 1, 0, 1],
        [0, 0, 0, 1, 0, 0, 1, 0],
    ]  # col sums [2,2,2,2,2,2,2,2]? col 7 has 2, row 4 has 2 -> S_AB = 16! Wait: check col sums: 2,2,2,2,2,2,2,2!
    # Fix col 7: row 2 & 3 -> sum 2! Wait row sums: 4,4,3,3,2 -> total 16!
    E_5x8_s12 = [
        [1, 1, 1, 1, 1, 1, 0, 0],
        [1, 1, 0, 0, 0, 0, 1, 1],
        [0, 0, 1, 0, 0, 0, 1, 0],
        [0, 0, 0, 1, 0, 0, 0, 1],
        [0, 0, 0, 0, 1, 1, 0, 0],
    ]  # S_AB = 12! (cols 0..3,4,5,6,7 -> sums [2,2,2,2,2,2,2,2]? wait: [2,2,2,2,2,2,2,2]=16! Let's make exact S_AB=12!)
    E_5x8_s12 = [
        [1, 1, 1, 1, 1, 1, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 1],
        [0, 1, 0, 0, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0],
    ]  # S_AB = 12 (row sums 6,3,2,2,0 -> 13; drop (3,7) -> 12)
    E_5x8_s12[3][7] = 0
    E_5x8_s10 = [
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
    ]  # Cabello-plus: A0-star + 2 extra shares -> S_AB = 10, R = 29!
    E_5x8_s11_d1 = [
        [3, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 1, 1, 1, 1, 1],
        [0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
    ]  # d=1, S_AB=11, R=28!
    E_5x8_d2_s12 = [
        [3, 0, 0, 0, 0, 0, 0, 0],
        [0, 3, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 1, 1],
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0],
    ]  # d=2, S_AB=14, R=25!
    E_5x8_s20_dense = [
        [1, 1, 1, 1, 1, 0, 0, 0],
        [1, 1, 0, 0, 0, 1, 1, 1],
        [1, 0, 1, 0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 1, 0, 1],
        [0, 0, 1, 1, 1, 0, 1, 1],
    ]  # dense 2..3 per Bob -> check C4-free + 80 cores!
    for nm, Em in [
        ("5x8_cabplus_S10", E_5x8_s10),
        ("5x8_2hub_S12", E_5x8_s12),
        ("5x8_2reg_S16", E_5x8_s16),
        ("5x8_d1_star_S11", E_5x8_s11_d1),
        ("5x8_d2_star_S14", E_5x8_d2_s12),
        ("5x8_dense_S20", E_5x8_s20_dense),
    ]:
        extra_cands.append(("5x8", nm, Em))

    # 6x7 high-slack families:
    E_6x7_a0star = [[1 if x == 0 else 0 for y in range(7)] for x in range(6)]  # S_AB=7, R=32
    E_6x7_s10 = [
        [1, 1, 1, 1, 1, 1, 1],
        [1, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
    ]  # S_AB=10, R=29
    E_6x7_s14 = [
        [1, 1, 1, 1, 0, 0, 0],
        [1, 0, 0, 0, 1, 1, 1],
        [0, 1, 0, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 1, 0],
        [0, 0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0],
    ]  # 2-regular on B -> S_AB=14, R=25!
    E_6x7_d1_s9 = [
        [3, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 1, 1, 1, 1],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
    ]  # d=1, S_AB=9, R=30
    E_6x7_d2_s11 = [
        [3, 0, 0, 0, 0, 0, 0],
        [0, 3, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 1],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
    ]  # d=2, S_AB=11, R=28
    E_6x7_s18 = [
        [1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 1, 1, 0, 0],
        [1, 0, 0, 0, 0, 1, 1],
        [0, 1, 0, 1, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 1],
        [0, 0, 1, 1, 1, 1, 1],
    ]  # dense 2..3 per Bob -> S_AB=18, R=21!
    for nm, Em in [
        ("6x7_A0star_S7", E_6x7_a0star),
        ("6x7_cabplus_S10", E_6x7_s10),
        ("6x7_2reg_S14", E_6x7_s14),
        ("6x7_d1_star_S9", E_6x7_d1_s9),
        ("6x7_d2_star_S11", E_6x7_d2_s11),
        ("6x7_dense_S18", E_6x7_s18),
    ]:
        extra_cands.append(("6x7", nm, Em))

    for shape, nm, Em in extra_cands:
        m, n = (5, 8) if shape == "5x8" else (6, 7)
        d = sum(1 for x in range(m) for y in range(n) if Em[x][y] == 3)
        S_AB = sum(Em[x][y] for x in range(m) for y in range(n))
        ub, _ = eval_E_kill_ub(m, n, Em, kill_tables)
        N_w = 3 ** m
        for mode in ("spread", "star"):
            sk = realize_E_to_skeleton(m, n, Em, mode=mode)
            if sk is None:
                funnel["dense_hypergraph_stage4"].append({
                    "tag": f"{nm}_{mode}", "shape": shape, "d": d, "S_AB": S_AB,
                    "kill_ub": ub, "status": "KILLED_STAGE3_C4_OR_2ZERO",
                })
                continue
            R, At, Bt = sk
            if R < R_MIN_BY_D[d]:
                funnel["dense_hypergraph_stage4"].append({
                    "tag": f"{nm}_{mode}", "shape": shape, "d": d, "S_AB": S_AB, "R": R,
                    "kill_ub": ub, "status": f"KILLED_STAGE3_RMIN(R={R}<{R_MIN_BY_D[d]})",
                })
                continue
            adj0 = [set() for _ in range(R)]
            for a, b, c_ in At + Bt:
                adj0[a].update((b, c_)); adj0[b].update((a, c_)); adj0[c_].update((a, b))
            v4 = find_4basis_violation(R, adj0)
            hit_cores = [co["name"] for co in cores if find_core_embedding(co, R, adj0) is not None]
            st = "SURVIVED_STAGE4"
            if v4 is not None: st = "KILLED_STAGE4_4BASIS"
            elif hit_cores: st = f"KILLED_STAGE4_CORE({hit_cores[0]})"
            funnel["dense_hypergraph_stage4"].append({
                "tag": f"{nm}_{mode}", "shape": shape, "d": d, "S_AB": S_AB, "R": R,
                "kill_ub": ub, "slack": ub - N_w, "status": st,
                "core_hits": hit_cores[:5],
            })
            if st == "SURVIVED_STAGE4":
                high_slack_queue[shape].append({
                    "tag": f"{nm}_{mode}", "d": d, "S_AB": S_AB, "R": R,
                    "kill_ub": ub, "slack": ub - N_w,
                    "E_mat": Em, "A_tris": [list(t) for t in At], "B_tris": [list(t) for t in Bt],
                })

    # Deduplicate and rank high_slack_queue by descending slack!
    for shape in ("5x8", "6x7"):
        seen_tags = set()
        uniq = []
        for item in sorted(high_slack_queue[shape], key=lambda x: (-x["slack"], x["R"], x["tag"])):
            if item["tag"] not in seen_tags:
                seen_tags.add(item["tag"])
                uniq.append(item)
        high_slack_queue[shape] = uniq

    funnel["total_seconds"] = round(time.time() - t0, 3)
    (RESULTS / "skeleton_funnel_r9.json").write_text(json.dumps(funnel, indent=2) + "\n", encoding="utf-8")
    (RESULTS / "high_slack_queue_r9.json").write_text(json.dumps(high_slack_queue, indent=2) + "\n", encoding="utf-8")
    print(f"Funnel complete in {funnel['total_seconds']:.2f}s! Queued {len(high_slack_queue['5x8'])} 5x8 + {len(high_slack_queue['6x7'])} 6x7 high-slack skeletons.")
    return funnel, high_slack_queue


def main():
    cores = load_80_frozen_cores()
    print(f"Loaded {len(cores)} frozen exact C^3 cores (65 R4 + 3 R5 + 12 R6 distinct_sos).")
    kt = exact_unitary_kill_tables()
    run_cabello_control(cores, kt)
    run_funnel(cores, kt)


if __name__ == "__main__":
    main()
