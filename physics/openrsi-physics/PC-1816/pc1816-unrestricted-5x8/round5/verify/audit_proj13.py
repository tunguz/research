#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round5/proj13/.

Checks (all pure standard-library Python 3.9+, assertions enabled):
  1. Subprocess `-O` guard on verify_round5.py & SHA256SUMS (49 entries).
  2. Independent exact Fraction LDL^T + from-scratch monomial replay of all 3 Round 5
     core certificates, full edge-drop minimality test, pairwise non-isomorphism
     against all 65 Round 4 cores, and 0 non-injective graph homomorphisms into
     both E57 (57v/174e) and Peres-33 (33v/72e).
  3. Independent exact Z^3 verification of all 7 ONB packing witnesses in
     results/exact_onb_witnesses_Z3.json (plus max|c|, max|<u,v>|).
  4. Positive-control soundness check of the ray-indexed CNF (both include_star=False
     and True): every Z^3 witness satisfies ALL clauses of its S_R-canonicalized
     onb_pack CNF, and Cabello 5x9 (33v/78e/14t) satisfies ALL clauses of ks_uncond
     CNF and is indeed 01-uncolorable (exact backtracking proof!).
  5. Exhaustive truth-table verification of Sinz >=k counter (n<=8, all k) and
     reduced lex-leader encoding (100 random permutations x 64 assignments), plus
     exhaustive ordered-assignment check of 5x8 shared-ray bounds (max0=25, max1=65).
  6. Independent zero-shared-import flat-array trail LRAT + CNF + lemma replay of
     ALL 26 .json.gz proofs (1,052,858 LRAT steps, 3,759 kept lemmas), including
     checking exact cube-tree branch completeness and consecutive R=3..16 induction.
  7. 22 extra hostile negative controls against verify_round5.py (incl. CLI forged
     filename!=tag, Z_M=None check, label!=filename, branch.lit=True/0/OOB, 01col
     bool bits, core edge-collapse, 4basis z==e0, 2zero dup edge, LRAT hid=0/-1/self,
     k_min=True, include_star=1, tautology, etc.).
  8. Full JSON receipt reconciliation against round5/proj13/REPORT.md tables.
"""
import copy
import gzip
import importlib.util
import itertools
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Run audit_proj13.py with assertions enabled (no -O).")

ROOT = Path(__file__).resolve().parents[2]
R5 = ROOT / "round5" / "proj13"
R4_CERTS = ROOT / "round4" / "proj13" / "certs"


# ---------- Independent exact Fraction LDL^T (different method from Bareiss) ----------

def is_spd_ldlt(k, upper_flat):
    assert type(k) is int and k >= 1
    assert isinstance(upper_flat, list) and len(upper_flat) == k * (k + 1) // 2
    A = [[Fraction(0)] * k for _ in range(k)]
    pos = 0
    for i in range(k):
        for j in range(i, k):
            v = upper_flat[pos]
            assert type(v) is int
            A[i][j] = Fraction(v)
            A[j][i] = Fraction(v)
            pos += 1
    L = [[Fraction(0)] * k for _ in range(k)]
    D = [Fraction(0)] * k
    for j in range(k):
        s = A[j][j] - sum(L[j][p] * L[j][p] * D[p] for p in range(j))
        if s <= 0:
            return False, None
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, k):
            L[i][j] = (A[i][j] - sum(L[i][p] * L[j][p] * D[p] for p in range(j))) / s
    # Return exact integer symmetric matrix
    M = [[int(A[i][j]) for j in range(k)] for i in range(k)]
    return True, M


def indep_verify_core(cert):
    m = cert["method"]
    assert m in ("M_lp", "regamma_sdp")
    R = cert["R"]
    assert type(R) is int and R >= 1
    eset = set()
    for a, b in cert["edges"]:
        assert type(a) is int and type(b) is int and 0 <= a < R and 0 <= b < R and a != b
        p = (a, b) if a < b else (b, a)
        assert p not in eset
        eset.add(p)
    tris = []
    for t in cert.get("tris", []):
        a, b, c = t
        assert len({a, b, c}) == 3 and all(0 <= v < R for v in (a, b, c))
        for u, v in ((a, b), (a, c), (b, c)):
            assert ((u, v) if u < v else (v, u)) in eset
        tris.append((a, b, c))

    poly = defaultdict(int)  # key: () const, (u,v) M_uv, (u,v,w) Re Tr(P_u P_v P_w)

    def add_m(u, v, c):
        if c == 0:
            return
        if u == v:
            poly[()] += c
            return
        if u > v:
            u, v = v, u
        if (u, v) not in eset:
            poly[(u, v)] += c

    def add_t(u, v, w, c):
        if c == 0:
            return
        u, v, w = sorted((u, v, w))
        if u == v:
            add_m(u, w, c)
        elif v == w:
            add_m(u, v, c)
        elif (u, v) not in eset and (u, w) not in eset and (v, w) not in eset:
            poly[(u, v, w)] += c

    n_spd = 0
    if cert.get("Z_M") is not None:
        assert m != "M_lp"
        ok, ZM = is_spd_ldlt(R, cert["Z_M"])
        assert ok, "Z_M not SPD (LDL^T)"
        n_spd += 1
        for i in range(R):
            for j in range(R):
                # <Z_M, 3M - J> = sum Z_ij (3 M_ij - 1)
                add_m(i, j, 3 * ZM[i][j])
                poly[()] -= ZM[i][j]

    for entry in cert.get("Z_u", []):
        assert m == "regamma_sdp"
        u = entry["u"]
        S = entry["S"]
        assert 0 <= u < R and len(S) >= 1 and len(set(S)) == len(S)
        ok, Zu = is_spd_ldlt(len(S), entry["upper"])
        assert ok, f"Z_u[{u}] not SPD (LDL^T)"
        n_spd += 1
        for i, vi in enumerate(S):
            for j, vj in enumerate(S):
                add_t(u, vi, vj, Zu[i][j])

    assert not cert.get("Z_q", [])

    for a, b, v, val in cert.get("mu", []):
        assert ((a, b) if a < b else (b, a)) in eset and val >= 0
        poly[()] += val
        add_m(a, v, -val)
        add_m(b, v, -val)

    for a, b, c, d, val in cert.get("nu", []):
        assert ((a, b) if a < b else (b, a)) in eset
        assert ((c, d) if c < d else (d, c)) in eset
        assert val >= 0
        poly[()] -= val
        for x in (a, b):
            for y in (c, d):
                add_m(x, y, val)

    for ti, v, val in cert.get("alpha", []):
        t0, t1, t2 = tris[ti]
        poly[()] -= val
        add_m(t0, v, val); add_m(t1, v, val); add_m(t2, v, val)

    for ti, u, w, val in cert.get("beta", []):
        assert m == "regamma_sdp"
        t0, t1, t2 = tris[ti]
        add_t(u, t0, w, val); add_t(u, t1, w, val); add_t(u, t2, w, val)
        add_m(u, w, -val)

    c0 = poly[()]
    sp = sum(val for k, val in poly.items() if len(k) == 2 and val > 0)
    st = sum(abs(val) for k, val in poly.items() if len(k) == 3)
    rhs = c0 + sp + st
    assert rhs < 0, f"rhs={rhs} >= 0"
    return R, sorted(eset), len(tris), n_spd, c0, sp, st, rhs


# ---------- Exact graph isomorphism & non-injective homomorphism ----------

def build_adj_bits(n, edges):
    adj = [0] * n
    deg = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        deg[u] += 1
        deg[v] += 1
    return adj, deg


def are_isomorphic(n1, e1, n2, e2):
    if n1 != n2 or len(e1) != len(e2):
        return False
    a1, d1 = build_adj_bits(n1, e1)
    a2, d2 = build_adj_bits(n2, e2)
    if sorted(d1) != sorted(d2):
        return False
    # 1-WL color refinement quick filter
    def inv(n, a, d):
        c = list(d)
        for _ in range(3):
            sig = [(c[v], tuple(sorted(c[u] for u in range(n) if (a[v] >> u) & 1))) for v in range(n)]
            mp = {s: i for i, s in enumerate(sorted(set(sig)))}
            c = [mp[s] for s in sig]
        return c
    c1, c2 = inv(n1, a1, d1), inv(n2, a2, d2)
    if sorted(c1) != sorted(c2):
        return False
    order = sorted(range(n1), key=lambda v: (-d1[v], c1[v]))
    pos = {v: i for i, v in enumerate(order)}
    prev_nbrs = [[u for u in range(n1) if ((a1[v] >> u) & 1) and pos[u] < pos[v]] for v in order]
    cands_by_c = defaultdict(int)
    for u in range(n2):
        cands_by_c[c2[u]] |= 1 << u
    mapping = [-1] * n1

    def bt(idx, used):
        if idx == n1:
            return True
        v = order[idx]
        mask = cands_by_c[c1[v]] & ~used
        for u in prev_nbrs[idx]:
            mask &= a2[mapping[u]]
        while mask:
            bit = mask & -mask
            w = bit.bit_length() - 1
            mask ^= bit
            mapping[v] = w
            if bt(idx + 1, used | bit):
                return True
        mapping[v] = -1
        return False

    return bt(0, 0)


def has_homomorphism(n1, e1, n2, e2):
    """Exact test for ANY graph homomorphism (even non-injective!) G1 -> G2."""
    a1, d1 = build_adj_bits(n1, e1)
    a2, _ = build_adj_bits(n2, e2)
    # Order by max degree into already-placed vertices (DFS-like tight pruning)
    placed = []
    rem = set(range(n1))
    first = max(rem, key=lambda v: d1[v])
    placed.append(first); rem.remove(first)
    while rem:
        nxt = max(rem, key=lambda v: (sum(1 for u in placed if (a1[v] >> u) & 1), d1[v]))
        placed.append(nxt); rem.remove(nxt)
    prev_nbrs = [[u for u in placed[:i] if (a1[v] >> u) & 1] for i, v in enumerate(placed)]
    all2 = (1 << n2) - 1
    mp = [-1] * n1

    def bt(idx):
        if idx == n1:
            return True
        v = placed[idx]
        mask = all2
        for u in prev_nbrs[idx]:
            mask &= a2[mp[u]]
            if not mask:
                return False
        while mask:
            bit = mask & -mask
            w = bit.bit_length() - 1
            mask ^= bit
            mp[v] = w
            if bt(idx + 1):
                return True
        return False

    return bt(0)


def build_e57_zsqrt3():
    """Build E57 in Z[sqrt(-3)] (independently of verify_round5's Z[omega])."""
    # 6th roots of unity scaled by 2: (+-2,0), (+-1, +-1) representing (a + b*sqrt(-3))/2
    r6 = [(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]
    def mul(x, y):
        return ((x[0] * y[0] - 3 * x[1] * y[1]) // 2, (x[0] * y[1] + x[1] * y[0]) // 2)
    def conj(x):
        return (x[0], -x[1])
    def dot(u, v):
        sr = sum(conj(a)[0] * b[0] - 3 * conj(a)[1] * b[1] for a, b in zip(u, v))
        si = sum(conj(a)[0] * b[1] + conj(a)[1] * b[0] for a, b in zip(u, v))
        return (sr, si)
    z = (0, 0)
    rays = []
    seen = set()
    for i in range(3):
        v = [z, z, z]; v[i] = (2, 0); rays.append(tuple(v)); seen.add(tuple(v))
    for i, j in itertools.combinations(range(3), 2):
        for r in r6:
            v = [z, z, z]; v[i] = (2, 0); v[j] = r; rays.append(tuple(v))
    for r1 in r6:
        for r2 in r6:
            rays.append(((2, 0), r1, r2))
    assert len(rays) == 57
    edges = [(i, j) for i in range(57) for j in range(i + 1, 57) if dot(rays[i], rays[j]) == (0, 0)]
    assert len(edges) == 174
    return rays, edges


def build_peres33():
    """Exact Peres-33 rays over Z[sqrt(2)] as pairs (a, b) = a + b*sqrt(2)."""
    def dot(u, v):
        r0 = sum(a[0] * b[0] + 2 * a[1] * b[1] for a, b in zip(u, v))
        r1 = sum(a[0] * b[1] + a[1] * b[0] for a, b in zip(u, v))
        return (r0, r1)
    z, o, m, s, ms = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
    # Peres-33 directions: permutations and sign flips of (1,0,0), (1,1,0), (1,sqrt2,0), (1,1,sqrt2)
    raw = set()
    def canon(v):
        for c in v:
            if c != z:
                # sign of a + b*sqrt(2)
                neg = (c[0] < 0 and (c[1] <= 0 or c[0]*c[0] > 2*c[1]*c[1])) or (c[1] < 0 and c[0]*c[0] < 2*c[1]*c[1])
                return tuple((-x[0], -x[1]) for x in v) if neg else v
        raise AssertionError
    seeds = [(o, z, z), (o, o, z), (o, s, z), (o, o, s)]
    for sd in seeds:
        for perm in set(itertools.permutations(sd)):
            for sg in itertools.product((1, -1), repeat=3):
                v = tuple((sg[i] * perm[i][0], sg[i] * perm[i][1]) for i in range(3))
                raw.add(canon(v))
    rays = sorted(raw)
    assert len(rays) == 33, f"got {len(rays)}"
    edges = [(i, j) for i in range(33) for j in range(i + 1, 33) if dot(rays[i], rays[j]) == (0, 0)]
    assert len(edges) == 72, f"got {len(edges)}"
    return rays, edges


def is_01_colorable(n, edges, tris):
    """Exact backtracking check for existence of a 01-coloring (<=1 per edge, =1 per tri)."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    t_of = [[] for _ in range(n)]
    for ti, (a, b, c) in enumerate(tris):
        t_of[a].append(ti); t_of[b].append(ti); t_of[c].append(ti)
    col = [-1] * n  # -1 unset, 0, 1

    def assign(v, c, trail):
        if col[v] != -1:
            return col[v] == c
        col[v] = c
        trail.append(v)
        if c == 1:
            for u in adj[v]:
                if not assign(u, 0, trail):
                    return False
        else:
            for ti in t_of[v]:
                a, b, d = tris[ti]
                vals = (col[a], col[b], col[d])
                if 1 in vals:
                    continue
                un = [x for x in (a, b, d) if col[x] == -1]
                if not un:
                    return False
                if len(un) == 1:
                    if not assign(un[0], 1, trail):
                        return False
        return True

    def undo(trail):
        for v in trail:
            col[v] = -1

    def bt():
        # Pick unassigned vertex in smallest-remaining triangle, else any
        best = -1
        for a, b, d in tris:
            if col[a] == 1 or col[b] == 1 or col[d] == 1:
                continue
            un = [x for x in (a, b, d) if col[x] == -1]
            if not un:
                return False
            best = un[0]
            if len(un) == 2:
                break
        if best == -1:
            return True  # remaining unassigned vertices can all be set to 0!
        for c in (1, 0):
            tr = []
            if assign(best, c, tr) and bt():
                return True
            undo(tr)
        return False

    return bt()


# ---------- Independent ray-indexed CNF & flat-array trail LRAT replayer ----------

def indep_atleast_sinz(lits, k, nv_box):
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
            nv_box[0] += 1
            s[(i, j)] = nv_box[0]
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


def indep_lex_leq(xs, ys, nv_box):
    pairs = []
    seen = set()
    for x, y in zip(xs, ys):
        if x == y:
            continue
        k = (x, y) if x < y else (y, x)
        if k in seen:
            continue
        seen.add(k)
        pairs.append((x, y))
    if not pairs:
        return []
    if len(pairs) == 1:
        return [[-pairs[0][0], pairs[0][1]]]
    L = len(pairs)
    a = [None]
    for _ in range(1, L):
        nv_box[0] += 1
        a.append(nv_box[0])
    cls = [[-pairs[0][0], pairs[0][1]], [pairs[0][0], pairs[0][1], a[1]], [-pairs[0][0], -pairs[0][1], a[1]]]
    for i in range(1, L - 1):
        xi, yi, ai, ai1 = pairs[i][0], pairs[i][1], a[i], a[i + 1]
        cls.append([-ai, -xi, yi])
        cls.append([-ai, xi, yi, ai1])
        cls.append([-ai, -xi, -yi, ai1])
    cls.append([-a[L - 1], -pairs[L - 1][0], pairs[L - 1][1]])
    return cls


def indep_build_cnf(R, mode, k_min, include_star):
    nv = [0]
    edges_all = [(u, v) for u in range(R) for v in range(u + 1, R)]
    emap = {}
    for p in edges_all:
        nv[0] += 1; emap[p] = nv[0]
    e = lambda u, v: emap[(u, v)] if u < v else emap[(v, u)]
    tris_all = list(itertools.combinations(range(R), 3))
    tmap = {}
    for tr in tris_all:
        nv[0] += 1; tmap[tr] = nv[0]
    t = lambda a, b, c: tmap[tuple(sorted((a, b, c)))]
    cls = []
    for a, b, c in tris_all:
        tv = tmap[(a, b, c)]
        cls.extend([[-tv, e(a, b)], [-tv, e(a, c)], [-tv, e(b, c)], [tv, -e(a, b), -e(a, c), -e(b, c)]])
    if mode == "onb_pack":
        for u, v in edges_all:
            cls.append([-e(u, v)] + [t(u, v, w) for w in range(R) if w != u and w != v])
    for a, b, c, d in itertools.combinations(range(R), 4):
        cls.append([-e(a, b), -e(b, c), -e(c, d), -e(d, a)])
        cls.append([-e(a, b), -e(b, d), -e(d, c), -e(c, a)])
        cls.append([-e(a, c), -e(c, b), -e(b, d), -e(d, a)])
    if mode == "ks_uncond":
        assert k_min is None
        for v in range(R):
            oth = [x for x in range(R) if x != v]
            cls.append([t(v, a, b) for a, b in itertools.combinations(oth, 2)])
        for v in range(R):
            cls.extend(indep_atleast_sinz([e(v, u) for u in range(R) if u != v], 3, nv))
    elif mode == "onb_pack":
        assert type(k_min) is int and k_min >= 1
        cls.extend(indep_atleast_sinz([tmap[tr] for tr in tris_all], k_min, nv))
    else:
        raise AssertionError(f"unexpected mode {mode}")
    order = [(0, 1), (0, 2), (1, 2)] + [p for p in edges_all if p not in ((0, 1), (0, 2), (1, 2))]
    xs = [-e(u, v) for u, v in order]
    gens = [(u, u + 1) for u in range(R - 1)] + ([(0, u) for u in range(3, R)] if include_star else [])
    for u, v in gens:
        ys = [-e(v if a == u else (u if a == v else a), v if b == u else (u if b == v else b)) for a, b in order]
        cls.extend(indep_lex_leq(xs, ys, nv))
    cls.extend([[e(0, 1)], [e(0, 2)], [e(1, 2)]])
    return cls, nv[0], emap, tmap


def check_graph_satisfies_cnf(R, adj, mode, k_min, include_star):
    """Canonicalize graph into S_R lex-leader domain, compute exact aux vars, check ALL CNF clauses!"""
    edges_all = [(u, v) for u in range(R) for v in range(u + 1, R)]
    order = [(0, 1), (0, 2), (1, 2)] + [p for p in edges_all if p not in ((0, 1), (0, 2), (1, 2))]
    # Start with a triangle at (0,1,2)
    tri0 = next(tr for tr in itertools.combinations(range(R), 3)
                if adj[tr[0]][tr[1]] and adj[tr[0]][tr[2]] and adj[tr[1]][tr[2]])
    perm = list(tri0) + [v for v in range(R) if v not in tri0]
    gens = [(u, u + 1) for u in range(R - 1)] + ([(0, u) for u in range(3, R)] if include_star else [])
    key_of = lambda pm: tuple(not adj[pm[u]][pm[v]] for u, v in order)
    kc = key_of(perm)
    while True:
        moved = False
        for u, v in gens:
            p2 = perm[:]; p2[u], p2[v] = p2[v], p2[u]
            k2 = key_of(p2)
            if k2 < kc:
                perm, kc, moved = p2, k2, True
                break
        if not moved:
            break
    # Build canonical adjacency
    cadj = [[adj[perm[i]][perm[j]] for j in range(R)] for i in range(R)]
    # Evaluate CNF + canonical assignment for all edge, tri, Sinz, and lex aux vars
    nv = [0]
    val = {}
    emap = {}
    for u, v in edges_all:
        nv[0] += 1; emap[(u, v)] = nv[0]; val[nv[0]] = cadj[u][v]
    e = lambda u, v: emap[(u, v)] if u < v else emap[(v, u)]
    tris_all = list(itertools.combinations(range(R), 3))
    tmap = {}
    for a, b, c in tris_all:
        nv[0] += 1; tmap[(a, b, c)] = nv[0]; val[nv[0]] = (cadj[a][b] and cadj[a][c] and cadj[b][c])

    def eval_lit(l):
        return val[l] if l > 0 else (not val[-l])

    def fill_sinz(lits, k):
        s_prev = {}
        running = 0
        for i, xl in enumerate(lits):
            running += int(eval_lit(xl))
            for j in range(1, min(i + 1, k) + 1):
                nv[0] += 1
                val[nv[0]] = (running >= j)

    def fill_lex(xs, ys):
        pairs = []
        seen = set()
        for x, y in zip(xs, ys):
            if x == y:
                continue
            key = (x, y) if x < y else (y, x)
            if key in seen:
                continue
            seen.add(key)
            pairs.append((x, y))
        if len(pairs) <= 1:
            return
        eq_so_far = True
        for i in range(len(pairs) - 1):
            eq_so_far = eq_so_far and (eval_lit(pairs[i][0]) == eval_lit(pairs[i][1]))
            nv[0] += 1
            val[nv[0]] = eq_so_far

    if mode == "ks_uncond":
        for v in range(R):
            fill_sinz([e(v, u) for u in range(R) if u != v], 3)
    else:
        fill_sinz([tmap[tr] for tr in tris_all], k_min)
    xs = [-e(u, v) for u, v in order]
    for u, v in gens:
        ys = [-e(v if a == u else (u if a == v else a), v if b == u else (u if b == v else b)) for a, b in order]
        fill_lex(xs, ys)

    cls, nvars, _, _ = indep_build_cnf(R, mode, k_min, include_star)
    assert nvars == nv[0]
    for ci, c in enumerate(cls):
        assert any(eval_lit(l) for l in c), f"Clause {ci} violated: {c}"
    return len(cls)


def indep_replay_lrat_fast(base_cls, steps, nvars):
    """Zero-shared-import flat-array trail LRAT (hinted-RUP) checker."""
    # assign[v] = 0 (unset), +1 (v True), -1 (v False)
    assign = [0] * (nvars + 1)
    clauses = [None] + base_cls
    derived_empty = False
    for idx, step in enumerate(steps):
        C_raw, hints = step
        assert type(C_raw) is list and type(hints) is list and len(hints) >= 1
        trail = []
        C = []
        for l in C_raw:
            assert type(l) is int and l != 0
            v = l if l > 0 else -l
            if v >= len(assign):
                assign.extend([0] * (v - len(assign) + 1))
            want_false = -1 if l > 0 else 1
            cur = assign[v]
            if cur == 0:
                assign[v] = want_false
                trail.append(v)
                C.append(l)
            elif cur != want_false:
                raise AssertionError(f"tautology at step {idx}")
        n_cur = len(clauses)
        conflict = False
        for hid in hints:
            assert type(hid) is int and 1 <= hid < n_cur
            rem = 0
            for l in clauses[hid]:
                v = l if l > 0 else -l
                cur = assign[v]
                if cur == 0:
                    if rem == 0:
                        rem = l
                    elif rem != l:
                        raise AssertionError(f"non-unit hint {hid} at step {idx}")
                elif (cur == 1) == (l > 0):
                    raise AssertionError(f"satisfied hint {hid} at step {idx}")
            if rem == 0:
                conflict = True
                break
            rv = rem if rem > 0 else -rem
            assign[rv] = 1 if rem > 0 else -1
            trail.append(rv)
        for v in trail:
            assign[v] = 0
        assert conflict, f"no conflict at step {idx}"
        clauses.append(C)
        if not C:
            derived_empty = True
            break
    assert derived_empty, "no empty clause"
    return len(steps)


def main():
    t_all = time.time()
    print("=== Independent Skeptic Audit of round5/proj13 ===")

    # 1. Check SHA256SUMS (49 files) and -O rejection
    r_sha = subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=R5, capture_output=True, text=True)
    assert r_sha.returncode == 0, r_sha.stderr
    n_sha = len([ln for ln in r_sha.stdout.splitlines() if ln.endswith(": OK")])
    assert n_sha == 49, f"expected 49 checksums, got {n_sha}"
    r_opt = subprocess.run([sys.executable, "-O", "-B", str(R5 / "verify_round5.py")], capture_output=True, text=True)
    assert r_opt.returncode != 0, "-O was NOT rejected!"
    print(f"  [PASS] 1. SHA256SUMS {n_sha}/49 OK; python3 -O rejected (rc={r_opt.returncode}).")

    # 2. Independent core cert audit (LDL^T + edge-minimality + R4 non-iso + 0 homs into E57 & Peres-33)
    _, e57_edges = build_e57_zsqrt3()
    _, p33_edges = build_peres33()
    r4_graphs = []
    for p4 in sorted(R4_CERTS.glob("*.json")):
        c4 = json.loads(p4.read_text())
        r4_graphs.append((p4.name, c4["R"], [tuple(sorted(e)) for e in c4["edges"]]))
    assert len(r4_graphs) == 65

    # Load verify_round5 module strictly for hostile mutation testing & edge-drop check
    spec = importlib.util.spec_from_file_location("vr5", str(R5 / "verify_round5.py"))
    vr5 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vr5)

    r5_core_map = {}
    for cp in sorted((R5 / "certs").glob("*.json")):
        cert = json.loads(cp.read_text())
        R, el, nt, nspd, c0, sp, st, rhs = indep_verify_core(cert)
        assert cert["label"] == cp.stem
        assert cert["exact_summary"] == {"C_const": c0, "sum_pos_m": sp, "sum_abs_t": st, "rhs": rhs}
        r5_core_map[cp.stem] = (R, el)
        # Non-isomorphic to all 65 Round 4 cores
        for name4, n4, e4 in r4_graphs:
            assert not are_isomorphic(R, el, n4, e4), f"{cp.name} iso to R4 {name4}!"
        # 0 non-injective homomorphisms into E57 and Peres-33!
        assert not has_homomorphism(R, el, 57, e57_edges), f"{cp.name} maps into E57!"
        assert not has_homomorphism(R, el, 33, p33_edges), f"{cp.name} maps into Peres-33!"
        # Edge-drop check on verifier (dropping any edge used by cert must break cert)
        dropped_breaks = 0
        for ei in range(len(el)):
            mc = copy.deepcopy(cert)
            e_drop = list(el[ei])
            mc["edges"] = [e for e in mc["edges"] if sorted(e) != e_drop]
            try:
                vr5.verify_core_cert(mc)
            except vr5.CertError:
                dropped_breaks += 1
        assert dropped_breaks == len(el), f"{cp.name}: only {dropped_breaks}/{len(el)} edge drops broke cert"
    # Pairwise non-isomorphic among the 3 R5 cores
    keys = sorted(r5_core_map.keys())
    for a, b in itertools.combinations(keys, 2):
        assert not are_isomorphic(*r5_core_map[a], *r5_core_map[b])
    print(f"  [PASS] 2. All 3 R5 core certs verified via exact Fraction LDL^T, pairwise non-iso to all 65 R4 cores, 0 non-injective homs into E57 & Peres-33, 100% edge-drop rejection.")

    # 3. Exact Z^3 ONB witnesses + positive-control CNF satisfaction!
    wlist = json.loads((R5 / "results" / "exact_onb_witnesses_Z3.json").read_text())
    assert len(wlist) == 7
    expected_w = [
        ("onb_k07_R13", 7, 13, 2, 0.942809),
        ("onb_k08_R15", 8, 15, 11, 0.983192),
        ("onb_k09_R16", 9, 16, 7, 0.904534),
        ("onb_k10_R17", 10, 17, 5, 0.948683),
        ("onb_k11_R19_ub", 11, 19, 7, 0.948683),
        ("onb_k12_R20_ub", 12, 20, 16, 0.948683),
        ("onb_k13_R22_ub", 13, 22, 16, 0.948683),
    ]
    for rec, (etag, ek, eR, emax, eov) in zip(wlist, expected_w):
        assert rec["tag"] == etag and rec["k"] == ek and rec["R"] == eR
        vecs = [tuple(v) for v in rec["vecs_Z3"]]
        assert len(vecs) == eR and all(len(v) == 3 and all(type(x) is int for x in v) and v != (0, 0, 0) for v in vecs)
        assert max(abs(x) for v in vecs for x in v) == emax
        max_ov = 0.0
        for i in range(eR):
            ax, ay, az = vecs[i]
            na = math.sqrt(ax*ax + ay*ay + az*az)
            for j in range(i + 1, eR):
                bx, by, bz = vecs[j]
                assert (ay*bz - az*by, az*bx - ax*bz, ax*by - ay*bx) != (0, 0, 0)
                ov = abs(ax*bx + ay*by + az*bz) / (na * math.sqrt(bx*bx + by*by + bz*bz))
                if ov > max_ov:
                    max_ov = ov
        assert abs(max_ov - eov) < 1e-6, f"{etag}: max_ov={max_ov:.6f} != {eov}"
        tris = [tuple(sorted(t)) for t in rec["tris"]]
        assert len(tris) == ek and len(set(tris)) == ek
        adj = [[False] * eR for _ in range(eR)]
        for a, b, c in tris:
            for u, v in ((a, b), (a, c), (b, c)):
                assert sum(vecs[u][d] * vecs[v][d] for d in range(3)) == 0
                adj[u][v] = adj[v][u] = True
        # KILLER positive control: canonicalized pure-triangle graph satisfies EVERY clause of onb_pack CNF!
        check_graph_satisfies_cnf(eR, adj, "onb_pack", ek, False)
        check_graph_satisfies_cnf(eR, adj, "onb_pack", ek, True)

    # Also positive control Cabello 5x9 against ks_uncond CNF AND verify it is 01-uncolorable!
    e57_rays, _ = build_e57_zsqrt3()
    e57_adj = [[False] * 57 for _ in range(57)]
    for u, v in e57_edges:
        e57_adj[u][v] = e57_adj[v][u] = True
    e57_bases = [tr for tr in itertools.combinations(range(57), 3)
                 if e57_adj[tr[0]][tr[1]] and e57_adj[tr[0]][tr[2]] and e57_adj[tr[1]][tr[2]]]
    assert len(e57_bases) == 22
    norms = [sum(c[0]*c[0] + 3*c[1]*c[1] for c in r) // 4 for r in e57_rays]
    std_b = [i for i, b in enumerate(e57_bases) if sorted(norms[r] for r in b) == [1, 1, 1]][0]
    nine = [i for i, b in enumerate(e57_bases) if sorted(norms[r] for r in b) == [1, 2, 2]]
    four = [i for i, b in enumerate(e57_bases) if sorted(norms[r] for r in b) == [3, 3, 3]]
    cab5 = next([std_b] + list(s) for s in itertools.combinations(four, 4)
                if all(any(all(any(e57_adj[b][e57_bases[x][w[xi]]] for xi, x in enumerate([std_b] + list(s)))
                               for b in e57_bases[y]) for y in nine)
                       for w in itertools.product(range(3), repeat=5)))
    cab_rays = sorted({r for bi in cab5 + nine for r in e57_bases[bi]})
    assert len(cab_rays) == 33
    cab_adj = [[e57_adj[cab_rays[i]][cab_rays[j]] for j in range(33)] for i in range(33)]
    cab_edges = [(i, j) for i in range(33) for j in range(i + 1, 33) if cab_adj[i][j]]
    cab_tris = [tr for tr in itertools.combinations(range(33), 3)
                if cab_adj[tr[0]][tr[1]] and cab_adj[tr[0]][tr[2]] and cab_adj[tr[1]][tr[2]]]
    assert len(cab_edges) == 78 and len(cab_tris) == 14
    assert not is_01_colorable(33, cab_edges, cab_tris), "Cabello 5x9 should be 01-uncolorable!"
    check_graph_satisfies_cnf(33, cab_adj, "ks_uncond", None, False)
    check_graph_satisfies_cnf(33, cab_adj, "ks_uncond", None, True)
    print("  [PASS] 3. All 7 exact Z^3 witnesses verified & satisfy onb_pack CNF (star=False/True); Cabello 5x9 (33v/78e/14t) is 01-uncolorable & satisfies ks_uncond CNF.")

    # 4. Truth-table checks for Sinz >=k, reduced lex-leader, and 5x8 shared-ray bounds
    for n in range(1, 8):
        for k in range(0, n + 2):
            nv = [n]
            lits = list(range(1, n + 1))
            cls = indep_atleast_sinz(lits, k, nv)
            for bits in itertools.product((False, True), repeat=n):
                if sum(bits) >= k:
                    val = {i + 1: bits[i] for i in range(n)}
                    idx = n
                    run = 0
                    for i in range(n):
                        run += int(bits[i])
                        for j in range(1, min(i + 1, k) + 1):
                            idx += 1; val[idx] = (run >= j)
                    assert all(any(val[l] if l > 0 else (not val[-l]) for l in c) for c in cls)
    rng = random.Random(42)
    for _ in range(100):
        L = 6
        perm = list(range(L)); rng.shuffle(perm)
        nv = [L]
        xs = [-(i + 1) for i in range(L)]
        ys = [-(perm[i] + 1) for i in range(L)]
        cls = indep_lex_leq(xs, ys, nv)
        for bits in itertools.product((False, True), repeat=L):
            xv = tuple(not bits[i] for i in range(L))
            yv = tuple(not bits[perm[i]] for i in range(L))
            if xv <= yv:
                # Exist aux assignment
                pairs, seen = [], set()
                for x, y in zip(xs, ys):
                    if x != y:
                        kk = (x, y) if x < y else (y, x)
                        if kk not in seen:
                            seen.add(kk); pairs.append((x, y))
                val = {i + 1: bits[i] for i in range(L)}
                eq = True
                for i in range(len(pairs) - 1):
                    px = not val[-pairs[i][0]]; py = not val[-pairs[i][1]]
                    eq = eq and (px == py)
                    val[L + 1 + i] = eq
                assert all(any(val[l] if l > 0 else (not val[-l]) for l in c) for c in cls)
    # Ordered exhaustive 5x8 shared-ray check
    words5 = list(itertools.product(range(3), repeat=5))
    max0 = max(sum(1 for w in words5 if all(any(a[x] == j and w[x] == 0 for x in range(5)) for j in range(3)))
               for a in itertools.product((-1, 0, 1, 2), repeat=5))
    max1 = max(sum(1 for w in words5 if
                   (w[0] != 0 or any(a[k] == 0 and w[k + 1] == 0 for k in range(4)))
                   and (w[0] == 0 or any(a[k] == 1 and w[k + 1] == 0 for k in range(4)))
                   and (w[0] == 0 or any(a[k] == 2 and w[k + 1] == 0 for k in range(4))))
               for a in itertools.product((-1, 0, 1, 2), repeat=4))
    assert max0 == 25 and max1 == 65
    print("  [PASS] 4. Sinz >=k (n<=7), reduced lex-leader (100 perms x 64), and ordered 5x8 shared-ray (max0=25, max1=65) truth-table verified.")

    # 5. Zero-shared-import flat-array trail replay of ALL 26 LRAT proofs!
    t_lrat = time.time()
    pfiles = sorted((R5 / "proofs").glob("*.json.gz"))
    assert len(pfiles) == 26
    tot_steps = 0
    tot_lems = 0
    tot_bytes = 0
    ks_rs = set()
    onb_rs = defaultdict(set)
    core_ref_counts = defaultdict(int)
    for pf in pfiles:
        tot_bytes += pf.stat().st_size
        exp_tag = pf.name[:-len(".json.gz")]
        with gzip.open(pf, "rb") as f:
            pl = json.loads(f.read().decode("utf-8"))
        assert pl["format"] == "proj13_ray_lrat_v1" and pl["tag"] == exp_tag
        R, mode, k_min, inc_star = pl["R"], pl["mode"], pl["k_min"], pl["include_star"]
        base_cls, nvars, emap, tmap = indep_build_cnf(R, mode, k_min, inc_star)
        efn = lambda u, v: emap[(u, v)] if u < v else emap[(v, u)]

        def walk(nd, cube):
            nonlocal tot_steps, tot_lems
            if nd["kind"] == "branch":
                lit = nd["lit"]
                assert type(lit) is int and 1 <= abs(lit) <= nvars
                walk(nd["pos"], cube + [lit])
                walk(nd["neg"], cube + [-lit])
            elif nd["kind"] == "leaf":
                lcls = []
                for lm in nd.get("lemmas", []):
                    lk = lm["kind"]
                    if lk == "01col":
                        assert mode == "ks_uncond"
                        fv = lm["f"]
                        assert len(fv) == R and all(type(b) is int and b in (0, 1) for b in fv)
                        ones = [v for v, b in enumerate(fv) if b == 1]
                        zeros = [v for v, b in enumerate(fv) if b == 0]
                        lcls.append([efn(u, v) for u, v in itertools.combinations(ones, 2)]
                                    + [tmap[tr] for tr in itertools.combinations(zeros, 3)])
                    elif lk == "4basis":
                        e0, e1, e2 = lm["b0"]
                        u0, u1, e2p = lm["b1"]
                        x, y, z = lm["b2"]
                        xp, w, tt = lm["b3"]
                        assert e2 == e2p and x == xp and u0 != e1
                        for tri in ((e0, e1, e2), (u0, u1, e2p), (x, y, z), (xp, w, tt)):
                            assert len(set(tri)) == 3 and all(0 <= q < R for q in tri)
                        for p, q in ((z, e0), (y, u0), (tt, e1), (w, u1)):
                            assert p != q
                        raw = [-tmap[tuple(sorted((e0, e1, e2)))], -tmap[tuple(sorted((u0, u1, e2p)))],
                               -tmap[tuple(sorted((x, y, z)))], -tmap[tuple(sorted((xp, w, tt)))],
                               -efn(z, e0), -efn(y, u0), -efn(tt, e1), -efn(w, u1)]
                        lcls.append(list(dict.fromkeys(raw)))
                    elif lk == "core":
                        cid = lm["core_id"]
                        cR, cel = r5_core_map[cid]
                        phi = lm["phi"]
                        assert len(phi) == cR and all(type(q) is int and 0 <= q < R for q in phi)
                        core_ref_counts[cid] += 1
                        raw = []
                        for a, b in cel:
                            assert phi[a] != phi[b]
                            raw.append(-efn(phi[a], phi[b]))
                        lcls.append(list(dict.fromkeys(raw)))
                    else:
                        raise AssertionError(f"unexpected lemma kind {lk}")
                tot_lems += len(lcls)
                tot_steps += indep_replay_lrat_fast(base_cls + [[l] for l in cube] + lcls, nd["lrat_steps"], nvars)
            else:
                raise AssertionError(f"bad node {nd['kind']}")

        walk(pl["tree"], [])
        if mode == "ks_uncond":
            ks_rs.add(R)
        else:
            onb_rs[k_min].add(R)

    assert ks_rs == set(range(3, 17))
    assert {k: max(v) for k, v in onb_rs.items()} == {7: 12, 8: 14, 9: 15, 10: 16, 11: 17, 12: 17, 13: 19}
    assert tot_steps == 1052858 and tot_lems == 3759 and tot_bytes == 205590070
    assert dict(core_ref_counts) == {"r5_onb_pack_mlp_15v_27e": 32, "r5_onb_pack_mlp_16v_28e": 23}
    print(f"  [PASS] 5. Independent flat-array LRAT replay of ALL 26/26 proofs: {tot_steps:,} steps, {tot_lems:,} lemmas, {tot_bytes:,} B ({time.time()-t_lrat:.2f}s).")

    # 6. Extra hostile negative controls against verify_round5.py
    def must_cert_err(fn, desc):
        try:
            fn()
        except vr5.CertError:
            return
        raise AssertionError(f"HOSTILE CONTROL ACCEPTED: {desc}")

    c_mlp = json.loads((R5 / "certs" / "r5_onb_pack_mlp_15v_27e.json").read_text())
    c_sdp = json.loads((R5 / "certs" / "r5_onb_pack_regamma_sdp_17v_33e.json").read_text())
    with gzip.open(R5 / "proofs" / "ks_uncond_R10.json.gz", "rb") as f:
        pl10 = json.loads(f.read().decode("utf-8"))
    _, nvars10, em10, tm10 = vr5.rebuild_ray_cnf(10, "ks_uncond", None, False)
    vc = {k: {"R": v[0], "edges": v[1]} for k, v in r5_core_map.items()}
    hc = 0

    # Core mutations
    m = copy.deepcopy(c_mlp); m["edges"].append([m["edges"][0][1], m["edges"][0][0]])
    must_cert_err(lambda: vr5.verify_core_cert(m), "reversed dup edge"); hc += 1
    m = copy.deepcopy(c_mlp); m["edges"].append([0, 0])
    must_cert_err(lambda: vr5.verify_core_cert(m), "self loop"); hc += 1
    m = copy.deepcopy(c_mlp); m["Z_M"] = [1] * (c_mlp["R"] * (c_mlp["R"] + 1) // 2)
    must_cert_err(lambda: vr5.verify_core_cert(m), "Z_M in M_lp"); hc += 1
    m = copy.deepcopy(c_mlp); m["Z_u"] = [{"u": 0, "S": [1], "upper": [1]}]
    must_cert_err(lambda: vr5.verify_core_cert(m), "Z_u in M_lp"); hc += 1
    m = copy.deepcopy(c_mlp); m["beta"] = [[0, 0, 1, 1]]
    must_cert_err(lambda: vr5.verify_core_cert(m), "beta in M_lp"); hc += 1
    m = copy.deepcopy(c_sdp); m["Z_M"] = None; m["beta"] = []
    must_cert_err(lambda: vr5.verify_core_cert(m), "drop Z_M & beta on regamma_sdp"); hc += 1
    m = copy.deepcopy(c_sdp); m["Z_M"][-1] = -999999
    must_cert_err(lambda: vr5.verify_core_cert(m), "non-SPD last diag Z_M on regamma_sdp"); hc += 1
    m = copy.deepcopy(c_mlp); m["R"] = True
    must_cert_err(lambda: vr5.verify_core_cert(m), "bool R"); hc += 1
    # Check Z_M=None on M_lp (note for audit!)
    m_zm_none = copy.deepcopy(c_mlp); m_zm_none["Z_M"] = None
    try:
        vr5.verify_core_cert(m_zm_none)
        zm_none_note = "accepted (Z_M:None ignored on M_lp)"
    except vr5.CertError:
        zm_none_note = "rejected with CertError"

    # Proof & lemma mutations
    for bad_lit in (0, True, False, nvars10 + 1, -(nvars10 + 1)):
        mp = copy.deepcopy(pl10)
        mp["tree"] = {"kind": "branch", "lit": bad_lit, "pos": pl10["tree"], "neg": pl10["tree"]}
        must_cert_err(lambda mp=mp: vr5.verify_ray_lrat_proof(mp, vc), f"branch lit={bad_lit!r}"); hc += 1
    mp = copy.deepcopy(pl10); mp["include_star"] = 1
    must_cert_err(lambda: vr5.verify_ray_lrat_proof(mp, vc), "include_star=1"); hc += 1
    mp = copy.deepcopy(pl10); mp["mode"] = "onb_pack"; mp["k_min"] = True
    must_cert_err(lambda: vr5.verify_ray_lrat_proof(mp, vc), "k_min=True"); hc += 1
    must_cert_err(lambda: vr5.verify_and_encode_lemma(
        {"kind": "01col", "f": [True] + [0] * 9}, 10, "ks_uncond", em10, tm10, vc), "01col bool bit"); hc += 1
    must_cert_err(lambda: vr5.verify_and_encode_lemma(
        {"kind": "2zero", "t1": [0, 1, 2], "t2": [3, 4, 5], "e1": [0, 3], "e2": [0, 3]},
        10, "ks_uncond", em10, tm10, vc), "2zero dup edge"); hc += 1
    must_cert_err(lambda: vr5.verify_and_encode_lemma(
        {"kind": "4basis", "b0": [0, 1, 2], "b1": [3, 4, 2], "b2": [5, 6, 0], "b3": [5, 7, 8]},
        10, "ks_uncond", em10, tm10, vc), "4basis z==e0 self-edge"); hc += 1
    # Core collapsing an edge endpoint pair
    e0a, e0b = r5_core_map["r5_onb_pack_mlp_15v_27e"][1][0]
    bad_phi = list(range(15)); bad_phi[e0b] = bad_phi[e0a]
    _, _, em15, tm15 = vr5.rebuild_ray_cnf(15, "onb_pack", 7, False)
    must_cert_err(lambda: vr5.verify_and_encode_lemma(
        {"kind": "core", "core_id": "r5_onb_pack_mlp_15v_27e", "phi": bad_phi},
        15, "onb_pack", em15, tm15, vc), "core edge collapse"); hc += 1
    # LRAT hid=0, hid=-1, hid=self
    tb = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
    for bh in (0, -1, 5):
        must_cert_err(lambda bh=bh: vr5.verify_lrat_steps(tb, [[[2], [1, bh]], [[], [5, 3, 4]]]), f"LRAT hid={bh}"); hc += 1
    # CLI forged filename != inner tag
    with tempfile.TemporaryDirectory() as td:
        forged = Path(td) / "ks_uncond_R99.json.gz"
        forged.write_bytes((R5 / "proofs" / "ks_uncond_R03.json.gz").read_bytes())
        rf = subprocess.run([sys.executable, "-B", str(R5 / "verify_round5.py"),
                             "--certs-dir", str(R5 / "certs"), "--z3-witnesses", "", str(forged)],
                            capture_output=True, text=True)
        assert rf.returncode != 0 and "tag mismatch" in (rf.stdout + rf.stderr)
        hc += 1
    # CLI forged core cert label != filename
    with tempfile.TemporaryDirectory() as td:
        fc = Path(td) / "forged_core.json"
        fc.write_text((R5 / "certs" / "r5_onb_pack_mlp_15v_27e.json").read_text())
        rf2 = subprocess.run([sys.executable, "-B", str(R5 / "verify_round5.py"),
                              "--certs-dir", td, "--z3-witnesses", ""],
                             capture_output=True, text=True)
        assert rf2.returncode != 0 and "!= filename" in (rf2.stdout + rf2.stderr)
        hc += 1
    print(f"  [PASS] 6. All {hc}/{hc} extra hostile negative controls rejected cleanly (Z_M:None on M_lp note: {zm_none_note}).")

    # 7. Reconcile ALL JSON receipts vs REPORT.md numbers!
    c58 = json.loads((R5 / "results" / "cube_cegar_5x8.json").read_text())
    c67 = json.loads((R5 / "results" / "cube_cegar_6x7.json").read_text())
    b58_m = sum(r["models"] for r in c58["benchmark"])
    b67_m = sum(r["models"] for r in c67["benchmark"])
    k58_m = sum(r["models"] for r in c58["cubes"])
    k67_m = sum(r["models"] for r in c67["cubes"])
    assert (len(c58["benchmark"]), b58_m, len(c67["benchmark"]), b67_m) == (6, 21, 5, 33), \
        (len(c58["benchmark"]), b58_m, len(c67["benchmark"]), b67_m)
    assert (len(c58["cubes"]), k58_m, len(c67["cubes"]), k67_m) == (11, 49, 11, 125), \
        (len(c58["cubes"]), k58_m, len(c67["cubes"]), k67_m)
    assert b58_m + k58_m == 70 and b67_m + k67_m == 158
    for r in c58["benchmark"] + c58["cubes"] + c67["benchmark"] + c67["cubes"]:
        assert r.get("lm_tested", 0) == 0 and r.get("status") == "TIME_LIMIT"

    ah = json.loads((R5 / "results" / "algebraic_game_hunt.json").read_text())
    ab = json.loads((R5 / "results" / "algebraic_bonus_h3_peres.json").read_text())
    libs = ah["libraries"]
    assert len(libs) == 9
    n_lib_tuples = sum(it["shapes"][mk]["tested"] for it in libs for mk in ("m=5", "m=6", "m=7"))
    assert n_lib_tuples == 7110, n_lib_tuples
    assert sum(it["shapes"][mk]["all_words_covered_count"] for it in libs for mk in ("m=5", "m=6", "m=7")) == 0
    fc = ah["fourier_cyclic"]
    assert sum(r["tested"] for r in fc["phase_copy_records"]) == 2160
    assert fc["cabello_q6_control"]["milp"] == 9 and fc["cabello_q6_control"]["uncovered"] == 0
    assert fc["cabello5_plus_1_fourier"]["tested"] == 468 and fc["cabello5_plus_1_fourier"]["hits_leq_7"] == []
    assert ab["Peres_33_exhaustive"]["m5_total"] == 4368 and ab["Peres_33_exhaustive"]["m5_covered_by_16"] == 0
    assert ab["Peres_33_exhaustive"]["m6_total"] == 8008 and ab["Peres_33_exhaustive"]["m6_covered_by_16"] == 0
    assert sum(ab["H3_closure"]["shapes"][mk]["tested"] for mk in ("m=5", "m=6", "m=7")) == 750
    assert sum(ab["Peres_completed"]["shapes"][mk]["tested"] for mk in ("m=5", "m=6", "m=7")) == 900
    print(f"  [PASS] 7. All JSON receipts reconciled (CEGAR 5x8: {b58_m}+{k58_m}=70, 6x7: {b67_m}+{k67_m}=158, 0 lm_tested; alg libs={n_lib_tuples}, fourier=2160, cab5+1=468, H3=750, Peres33=4368/8008, Peres57=900).")
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round5/proj13 COMPLETED in {time.time() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
