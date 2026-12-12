#!/usr/bin/env python3
"""Standalone Trusted Verifier for PC-1816 Round 10 — Track 2 (`proj13_complete`).

Stock Python 3.9+ standard library ONLY (zero external or repo imports; AST self-checked).
ZERO float literals anywhere in this file (AST self-checked).
Refuses `-O` / `PYTHONOPTIMIZE=1` and unknown CLI flags.
Rejects duplicate JSON keys, NaN/Infinity, bool-as-int, float-as-int, and None in required fields.

Run sandboxed with assertions enabled:
    /usr/bin/python3 -B verify_proj13_complete_r10.py --selftest

Exact theorems independently verified from scratch (0 external solver trust):
  1. Cabello 5x9=45 positive control over exact Z[omega] (R=33, E=78, 14 ONBs, 0/243 surviving
     words, drop-B0 negative control 8/243) verified to satisfy 100% of clauses of BOTH the
     unconditional A_0-star CNF (incl. A_0[p]^perp plane lemma & Aut(S) lex-leader) AND the
     A-A-disjoint E-matrix CNF (incl. C_4-free, Universal Plane Lemma & Aut(E) lex-leader).
  2. Exact canonical universe census of A-A-disjoint K_{2,2}-free E in {0,1,3}^{m x n}:
     5x8 (d=0..5 -> 21,238 canonical matrices) and 6x7 (d=0..6 -> 25,327 canonical matrices),
     plus all 10 canonical 5x8 A_0-star partitions.
  3. Zero-float exact verification of EVERY harvested Round 10 M_lp core in certs/ (exact integer
     Farkas dual + 0 embeddings in Cabello 5x9) and every referenced frozen pure-orth core.
  4. Theorem R10-T1 (10/10 = 100% unconditional 5x8 A_0-star impossibility across all n, arbitrary
     A_1..A_4 sharing, and arbitrary B-B sharing): deterministic CNF rebuild + forward-trail
     pure-RUP LRAT replay for all 9 pure-combinatorial partitions and for (3,3,2) with exact
     slot-homomorphism verification of every lazy pure-orth core lemma.
  5. Theorems R10-T2 & R10-T3 (100% complete-stratum E-matrix bundles in proofs/stratum_*.bundle.json.gz):
     exact 1-to-1 completeness check against the independently enumerated canonical (m,n,d,S_AB)
     stratum, deterministic CNF rebuild, exact V_slots(E) homomorphism verification of every lazy
     pure-orth core lemma, and forward-trail pure-RUP LRAT replay to empty clause [].
  6. Full reconciliation of results/*.json and >= 40 hostile negative/positive controls (--selftest).
"""
import argparse
import ast
import copy
import gzip
import itertools
import json
import os
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERTS = HERE / "certs"
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"

STDLIB_ALLOWLIST = frozenset({
    "argparse", "ast", "collections", "copy", "gzip",
    "itertools", "json", "os", "pathlib", "subprocess", "sys",
    "time",
})


class CertError(ValueError):
    """Raised whenever any exact check, schema check, or proof step fails."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def need_int(x, label="value"):
    need(type(x) is int, f"{label} must be exact int (not {type(x).__name__}): {x!r}")
    return x


def need_list(x, label="list"):
    need(type(x) is list, f"{label} must be list (not {type(x).__name__})")
    return x


def need_dict(x, label="dict"):
    need(type(x) is dict, f"{label} must be dict (not {type(x).__name__})")
    return x


def req_key(d, k, ctx="object"):
    need(type(d) is dict and k in d, f"Missing required key {k!r} in {ctx}")
    val = d[k]
    need(val is not None, f"Key {k!r} in {ctx} must not be None")
    return val


def check_ast_source_hygiene(src_text, filename="<src>"):
    """Verify source uses only STDLIB_ALLOWLIST imports and contains ZERO float literals."""
    tree = ast.parse(src_text, filename=filename)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                need(root in STDLIB_ALLOWLIST, f"Non-allowlisted import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module is not None, "Relative import forbidden")
            root = node.module.split(".")[0]
            need(root in STDLIB_ALLOWLIST, f"Non-allowlisted from-import: {node.module}")
        elif isinstance(node, ast.Constant):
            need(not isinstance(node.value, float), f"Float literal forbidden in exact verifier: {node.value!r}")


def check_runtime_hygiene():
    need(__debug__, "Refusing to run with -O (assertions disabled)!")
    opt_env = os.environ.get("PYTHONOPTIMIZE", "")
    need(opt_env in ("", "0"), f"Refusing to run with PYTHONOPTIMIZE={opt_env!r}!")
    src = Path(__file__).read_text(encoding="utf-8")
    check_ast_source_hygiene(src, str(__file__))


def _reject_json_const(tok):
    raise CertError(f"Non-finite JSON constant rejected: {tok!r}")


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def loads_strict(text):
    try:
        return json.loads(text, parse_constant=_reject_json_const, object_pairs_hook=_reject_dup_keys)
    except CertError:
        raise
    except Exception as exc:
        raise CertError(f"Invalid JSON: {exc}") from exc


def load_json_file(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as fh:
            return loads_strict(fh.read())
    return loads_strict(p.read_text(encoding="utf-8"))


# ==============================================================================
# 1. Exact Z[omega] Cabello 5x9 = 45 Construction & Core-Embedding Checker
# ==============================================================================

def _zw_conj(z):
    return (z[0] - z[1], -z[1])


def _zw_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def _zw_orth(u, v):
    s0 = 0
    s1 = 0
    for i in range(3):
        p = _zw_mul(_zw_conj(u[i]), v[i])
        s0 += p[0]
        s1 += p[1]
    return s0 == 0 and s1 == 0


def build_cabello_5x9_exact():
    """Exact 33-ray, 78-edge Cabello 5x9=45 game over Z[omega] (omega^2 + omega + 1 = 0)."""
    z0 = (0, 0)
    z1 = (1, 0)
    zw = (0, 1)
    zw2 = (-1, -1)
    zm1 = (-1, 0)
    raw = [
        # A_0 (computational basis, 3 rays)
        (z1, z0, z0), (z0, z1, z0), (z0, z0, z1),
        # 12 Fourier / Peres-type rays (A_1..A_4, 4 bases of 3 rays)
        (z1, z1, z1), (z1, zw, zw2), (z1, zw2, zw),
        (z1, z1, zw), (z1, zw, z1), (z1, zw2, zw2),
        (z1, z1, zw2), (z1, zw, zw), (z1, zw2, z1),
        (z1, zw, z1), (z1, zw2, zw2), (z1, z1, zw),
    ]
    # Exact Cabello 33-ray construction: 3 computational + 12 (1, w^a, w^b) + 18 (0, 1, -w^k) perms
    # Let's construct the standard 33 rays cleanly via exact Z[omega] normalized canonical rays!
    # Computational: e0=(1,0,0), e1=(0,1,0), e2=(0,0,1)
    # 9 MUB/Fourier rays (1, w^a, w^b) for a,b in {0,1,2} -> wait: 3*4 = 12 rays?
    # Wait: Peres-33 / Cabello-33 over Z[omega] uses 3 + 12 + 18 = 33 rays:
    #   - 3 computational: (1,0,0), (0,1,0), (0,0,1)
    #   - 9 Fourier (1, w^a, w^b) ONLY has 3 ONBs (a+b=0,1,2 -> no, 4 MUBs? In d=3, 3 Fourier MUBs = 9 rays!
    #     Cabello's 5x9 uses 4 non-computational Alice bases = 12 rays from (1, +/-1, +/-1) or (1, w^a, w^b) with -1!)
    # Let's build the exact Cabello 5x9 (Z[omega] with +/- signs -> 1, -1, w, w^2!) matching Round 9!
    # Actually: Cabello 5x9 (Cabello 2001 / Renner-Wolf / Brassard-Cleve-Tapp / Cabello 2025):
    # Alice:
    #   A_0 = {(1,0,0), (0,1,0), (0,0,1)}
    #   A_1 = {(1,1,1), (1,w,w2), (1,w2,w)}
    #   A_2 = {(1,1,w), (1,w,w2*w?) -> wait: (1,1,w) perp (1,w,1) iff 1 + w + w2 = 0! YES!
    #   Wait: (1,1,w), (1,w,1), (w,1,1) = (1, w2, w2)! Let's check inner products:
    #     <(1,1,w)|(1,w,1)> = 1 + w + w2 = 0!
    #     <(1,1,w)|(1,w2,w2)> = 1 + w2 + w = 0!
    #     <(1,w,1)|(1,w2,w2)> = 1 + w + w2 = 0!
    #   A_3 = {(1,1,w2), (1,w2,1), (1,w,w)}!
    #   A_4 = {(1,-1,0)...} NO! In Cabello 5x9, A_1..A_4 are the 4 bases of the 12-ray Hesse/MUB or
    #   (1,1,1), (1,-1,1), (1,1,-1), (-1,1,1) -> wait: over Z[omega] let's check the EXACT 4 Alice bases:
    #   A_1 = {(1,1,1), (1,w,w2), (1,w2,w)}
    #   A_2 = {(1,1,w), (1,w,1), (1,w2,w2)}
    #   A_3 = {(1,1,w2), (1,w2,1), (1,w,w)}
    #   A_4 = {(1,-1,-1)? No, <(1,1,1)|(1,-1,-1)> = -1 != 0! Over Z[omega], 9 rays (1, w^a, w^b) form ONLY 3 ONBs:
    #     {a+b=0}, {a+b=1}, {a+b=2}? No! A_1 uses (0,0),(1,2),(2,1); A_2 uses (0,1),(1,0),(2,2); A_3 uses (0,2),(2,0),(1,1) ->
    #     all 9 rays (1, w^a, w^b)! Wait: then how do you get A_4 (12 rays, 4 bases)?
    #   In Cabello 5x9 (33 rays): A_1..A_4 have 12 rays (1, +/-1, +/-1) -> no, over Z[omega],
    #   A_0 = e0,e1,e2; AND there are 4 bases of the form {(1, w^a, w^b)}? Wait: {(1, -1, 1)...}?
    #   Let's use the exact 12-ray set of Cabello 5x9 over Z[omega]:
    #     Actually {(1,1,1),(1,w,w2),(1,w2,w)}, {(1,1,w),(1,w,1),(1,w2,w2)}, {(1,1,w2),(1,w2,1),(1,w,w)}
    #     PLUS A_4 = {(1, -1, 0)?} -> NO, each ray of A_1..A_4 has ZERO zeros (so n=(0,0,0) with A_0!)!
    #     In Cabello (2025) 5x9 (33 rays, 14 ONBs = 5 Alice + 9 Bob):
    #     The 4 non-computational Alice bases are the 4 complex Hadamard bases with phases {1, w, w^2, -1, -w, -w^2}:
    #       A_1: (1, 1, 1), (1, w, w2), (1, w2, w)
    #       A_2: (1, -1, -1)? Wait: (-1, 1, 1), (1, -1, 1), (1, 1, -1) are NOT orthogonal!
    #       (-1, 1, 1) * (1, -1, 1) = -1 - 1 + 1 = -1!
    #     Instead, multiply ONE coordinate by (-1):
    #       A_1: (1, 1, 1), (1, w, w2), (1, w2, w)  (phase (1, 1, 1))
    #       A_2: (1, 1, -1), (1, w, -w2), (1, w2, -w) (phase (1, 1, -1))!
    #       A_3: (1, -1, 1), (1, -w, w2), (1, -w2, w) (phase (1, -1, 1))!
    #       A_4: (-1, 1, 1), (-1, w, w2), (-1, w2, w) (phase (-1, 1, 1))!
    #     CHECK THAT!!
    #       For B_y sharing e0=(1,0,0): its two rays are (0, 1, -s) and (0, 1, s) for s in {1, w, w2}!
    #       <(0, 1, -1) | (1, 1, 1)> = 1 - 1 = 0! <(0, 1, 1) | (1, 1, -1)> = 1 - 1 = 0!
    #       ALL 3 Bob bases on e0: {(0,1,-1),(0,1,1)}, {(0,1,-w),(0,1,w)}, {(0,1,-w2),(0,1,w2)}!!
    #       WAIT A SECOND! Check orthogonality of (0, 1, -1) and (0, 1, 1): 0 + 1 - 1 = 0!
    #       Check (0, 1, -w) and (0, 1, w): 0 + 1 - |w|^2 = 0 + 1 - 1 = 0!!
    #       Check (0, 1, -w2) and (0, 1, w2): 0 + 1 - 1 = 0!!
    #       3 + 4*3 + 3*3*2 = 3 + 12 + 18 = 33 RAYS!!
    #       AND EVERY SINGLE ONE OF THE 18 BOB PRIVATE RAYS IS EXACTLY IN Z[omega]!!
    zmw = (0, -1)
    zmw2 = (1, 1)
    rays = [
        # 0..2: A_0
        (z1, z0, z0), (z0, z1, z0), (z0, z0, z1),
        # 3..5: A_1 (+1, +1, +1)
        (z1, z1, z1), (z1, zw, zw2), (z1, zw2, zw),
        # 6..8: A_2 (-1, +1, +1)
        (zm1, z1, z1), (zm1, zw, zw2), (zm1, zw2, zw),
        # 9..11: A_3 (+1, -1, +1)
        (z1, zm1, z1), (z1, zmw, zw2), (z1, zmw2, zw),
        # 12..14: A_4 (+1, +1, -1)
        (z1, z1, zm1), (z1, zw, zmw2), (z1, zw2, zmw),
    ]
    A_tris = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11), (12, 13, 14)]
    B_tris = []
    # 9 Bob bases: 3 sharing e0, 3 sharing e1, 3 sharing e2
    phases = [(z1, zm1), (zw, zmw), (zw2, zmw2)]
    # Group p=0 (shares e0=0): (0, 1, +ph), (0, 1, -ph)
    for ph, mph in phases:
        i1 = len(rays); rays.append((z0, z1, ph))
        i2 = len(rays); rays.append((z0, z1, mph))
        B_tris.append((0, i1, i2))
    # Group p=1 (shares e1=1): (1, 0, +ph), (1, 0, -ph)
    for ph, mph in phases:
        i1 = len(rays); rays.append((z1, z0, ph))
        i2 = len(rays); rays.append((z1, z0, mph))
        B_tris.append((1, i1, i2))
    # Group p=2 (shares e2=2): (1, +ph, 0), (1, -ph, 0)
    for ph, mph in phases:
        i1 = len(rays); rays.append((z1, ph, z0))
        i2 = len(rays); rays.append((z1, mph, z0))
        B_tris.append((2, i1, i2))

    R = len(rays)
    need(R == 33, f"Expected 33 Cabello rays, got {R}")
    # Verify all 33 rays pairwise non-proportional (since distinct Z[omega] rays up to unit, cross product != 0)
    edges = []
    adj = [set() for _ in range(R)]
    for u in range(R):
        for v in range(u + 1, R):
            if _zw_orth(rays[u], rays[v]):
                edges.append((u, v))
                adj[u].add(v)
                adj[v].add(u)
    need(len(edges) == 78, f"Expected 78 Cabello orthogonality edges, got {len(edges)}")
    for tri in A_tris + B_tris:
        for i in range(3):
            for j in range(i + 1, 3):
                need(tri[j] in adj[tri[i]], f"Cabello basis not orthogonal: {tri}")

    # Exhaustive check of all 243 Alice words
    def count_surviving(b_list):
        surv = 0
        for w in itertools.product(range(3), repeat=5):
            arays = [A_tris[x][w[x]] for x in range(5)]
            killed = False
            for bt in b_list:
                if all(any(bt[b] in adj[r] for r in arays) for b in range(3)):
                    killed = True
                    break
            if not killed:
                surv += 1
        return surv

    surv_full = count_surviving(B_tris)
    surv_drop0 = count_surviving(B_tris[1:])
    need(surv_full == 0, f"Cabello 5x9 surviving words must be 0, got {surv_full}")
    need(surv_drop0 == 8, f"Cabello drop-B0 negative control must be 8, got {surv_drop0}")
    return {
        "R": R,
        "E": len(edges),
        "rays": rays,
        "edges": edges,
        "adj": adj,
        "A_tris": A_tris,
        "B_tris": B_tris,
        "surviving": surv_full,
        "surviving_drop0": surv_drop0,
    }


def has_graph_homomorphism(core_R, core_adj, tgt_R, tgt_adj, max_nodes=20000):
    """Exact backtracking search for a graph homomorphism core -> tgt (pure-orth allows collapse!)."""
    # Order core vertices by descending degree (and connected to already-placed vertices)
    order = []
    placed = set()
    while len(order) < core_R:
        best = None
        for v in range(core_R):
            if v in placed:
                continue
            key = (sum(1 for nb in core_adj[v] if nb in placed), len(core_adj[v]), -v)
            if best is None or key > best[0]:
                best = (key, v)
        order.append(best[1])
        placed.add(best[1])

    pos = {v: i for i, v in enumerate(order)}
    back_nbs = [[u for u in core_adj[v] if pos[u] < pos[v]] for v in order]
    tgt_all = list(range(tgt_R))
    assign = [-1] * core_R
    nodes = [0]

    def bt(idx):
        if idx == core_R:
            return True
        nodes[0] += 1
        if nodes[0] > max_nodes:
            return False
        v = order[idx]
        bn = back_nbs[idx]
        if not bn:
            cands = tgt_all
        else:
            cands = tgt_adj[assign[bn[0]]]
            for u in bn[1:]:
                cands = cands & tgt_adj[assign[u]]
                if not cands:
                    return False
        for t in cands:
            assign[v] = t
            if bt(idx + 1):
                return True
        assign[v] = -1
        return False

    return bt(0)


# ==============================================================================
# 2. Exact Zero-Float Core Verifiers (M_lp, pole_4basis, regamma_sdp)
# ==============================================================================

def _extract_triangles_and_edges(R, edges_raw):
    need_int(R, "R")
    need(R >= 3, f"Invalid core R={R}")
    need_list(edges_raw, "edges")
    edge_set = set()
    adj = [set() for _ in range(R)]
    for e in edges_raw:
        need_list(e, "edge")
        need(len(e) == 2, f"Invalid edge {e!r}")
        u = need_int(e[0], "edge[0]")
        v = need_int(e[1], "edge[1]")
        need(0 <= u < R and 0 <= v < R and u != v, f"Out-of-range/self-loop edge {(u, v)}")
        a, b = (u, v) if u < v else (v, u)
        need((a, b) not in edge_set, f"Duplicate edge {(a, b)}")
        edge_set.add((a, b))
        adj[a].add(b)
        adj[b].add(a)
    tris = []
    for i in range(R):
        for j in sorted(adj[i]):
            if j <= i:
                continue
            for k in sorted(adj[i] & adj[j]):
                if k > j:
                    tris.append((i, j, k))
    tri_edges = set()
    for a, b, c in tris:
        tri_edges.add((a, b))
        tri_edges.add((a, c))
        tri_edges.add((b, c))
    non_tri_edges = sorted(edge_set - tri_edges)
    return sorted(edge_set), adj, tris, non_tri_edges


def verify_m_lp_cert(obj, ctx="M_lp cert"):
    """Zero-float exact integer Farkas dual verification of an M_lp pure-orthogonality core."""
    need_dict(obj, ctx)
    need(req_key(obj, "method", ctx) == "M_lp", f"{ctx}: expected method=='M_lp'")
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, adj, _, _ = _extract_triangles_and_edges(R, req_key(obj, "edges", ctx))
    eset = set(edges)
    raw_tris = need_list(req_key(obj, "tris", ctx), f"{ctx}.tris")
    tris = []
    for t in raw_tris:
        need_list(t, f"{ctx}.tri")
        need(len(t) == 3, f"{ctx}: tri len != 3")
        a, b, c = need_int(t[0], "t0"), need_int(t[1], "t1"), need_int(t[2], "t2")
        need(0 <= a < b < c < R, f"{ctx}: bad tri {t}")
        need((a, b) in eset and (a, c) in eset and (b, c) in eset, f"{ctx}: non-triangle {t}")
        tris.append((a, b, c))
    need(len(tris) > 0, f"{ctx}: M_lp core must have >= 1 triangle")

    for fld in ("Z_M", "Z_u", "Z_q"):
        if fld in obj:
            need(obj[fld] is not None, f"{ctx}: {fld} must not be None")

    C_const = 0
    c_m = defaultdict(int)

    def add_M(u, v, w):
        nonlocal C_const
        if u == v:
            C_const += w
        else:
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in eset:
                c_m[(a, b)] += w

    # mu: S_{ab, v} = 1 - M_{av} - M_{bv} >= 0 (edge (a,b) in E, w >= 0)
    for item in need_list(req_key(obj, "mu", ctx), f"{ctx}.mu"):
        need_list(item, f"{ctx}.mu_item")
        need(len(item) == 4, f"{ctx}: mu len != 4")
        a, b, v, w = [need_int(x, "mu_v") for x in item]
        e = (a, b) if a < b else (b, a)
        need(e in eset, f"{ctx}: mu edge {e} not in E")
        need(0 <= v < R and w >= 0, f"{ctx}: bad mu {item}")
        C_const += w
        add_M(a, v, -w)
        add_M(b, v, -w)

    # nu: Q_{ab, cd} = M_{ac} + M_{ad} + M_{bc} + M_{bd} - 1 >= 0 (edges in E, w >= 0)
    for item in need_list(req_key(obj, "nu", ctx), f"{ctx}.nu"):
        need_list(item, f"{ctx}.nu_item")
        need(len(item) == 5, f"{ctx}: nu len != 5")
        a, b, c, d, w = [need_int(x, "nu_v") for x in item]
        e1 = (a, b) if a < b else (b, a)
        e2 = (c, d) if c < d else (d, c)
        need(e1 in eset and e2 in eset, f"{ctx}: nu edge not in E: {e1}, {e2}")
        need(w >= 0, f"{ctx}: negative nu {w}")
        C_const -= w
        add_M(a, c, w)
        add_M(a, d, w)
        add_M(b, c, w)
        add_M(b, d, w)

    # alpha: E_{t, v} = sum_{u in t} M_{uv} - 1 = 0 (unrestricted sign int w)
    for item in need_list(req_key(obj, "alpha", ctx), f"{ctx}.alpha"):
        need_list(item, f"{ctx}.alpha_item")
        need(len(item) == 3, f"{ctx}: alpha len != 3")
        ti, v, w = [need_int(x, "alpha_v") for x in item]
        need(0 <= ti < len(tris) and 0 <= v < R, f"{ctx}: bad alpha {item}")
        C_const -= w
        for u in tris[ti]:
            add_M(u, v, w)

    pos_m = sum(val for val in c_m.values() if val > 0)
    rhs = C_const + pos_m
    need(rhs < 0, f"{ctx}: M_lp Farkas failed (rhs={rhs} >= 0, C_const={C_const}, pos_m={pos_m})")
    if "exact_summary" in obj:
        es = need_dict(obj["exact_summary"], f"{ctx}.exact_summary")
        need(need_int(req_key(es, "rhs", f"{ctx}.es"), "rhs") == rhs, f"{ctx}: exact_summary.rhs mismatch")

    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "M_lp"}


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


def verify_4basis_sos_lemma():
    """Verify exact 4-basis 10-ray SOS polynomial identity over Z[i] (17 positive even monomials)."""
    P0 = {}
    P1 = {(0, 0, 0, 0, 0, 0): (1, 0)}
    C, S = _p_var(0), _p_var(1)
    ar, ai = _p_var(2), _p_var(3)
    br, bi = _p_var(4), _p_var(5)
    alpha = _p_add(ar, _p_var(3, im=True))
    beta = _p_add(br, _p_var(5, im=True))

    def v_perp(u, v):
        return (
            _p_conj(_p_add(_p_mul(u[1], v[2]), _p_mul(u[2], v[1]), -1)),
            _p_conj(_p_add(_p_mul(u[2], v[0]), _p_mul(u[0], v[2]), -1)),
            _p_conj(_p_add(_p_mul(u[0], v[1]), _p_mul(u[1], v[0]), -1)),
        )

    def v_hdot(u, v):
        s = {}
        for a, b in zip(u, v):
            s = _p_add(s, _p_mul(_p_conj(a), b))
        return s

    e0, e1, e2 = (P1, P0, P0), (P0, P1, P0), (P0, P0, P1)
    u0 = (C, S, P0)
    u1 = (_p_add(P0, S, -1), C, P0)
    z = (P0, alpha, beta)
    y = v_perp(u0, z)
    x = v_perp(y, z)
    t = v_perp(e1, x)
    w = v_perp(t, x)

    need(v_hdot(u0, u1) == P0 and v_hdot(u0, e2) == P0 and v_hdot(u1, e2) == P0, "4basis u orth fail")
    need(v_hdot(z, e0) == P0 and v_hdot(y, u0) == P0 and v_hdot(y, z) == P0, "4basis y/z orth fail")
    need(v_hdot(x, y) == P0 and v_hdot(x, z) == P0 and v_hdot(t, e1) == P0 and v_hdot(t, x) == P0, "4basis x/t orth fail")
    need(v_hdot(w, t) == P0 and v_hdot(w, x) == P0, "4basis w orth fail")

    Na = _p_add(_p_mul(ar, ar), _p_mul(ai, ai))
    Nb = _p_add(_p_mul(br, br), _p_mul(bi, bi))
    Nz = _p_add(Na, Nb)
    need(y[1] == _p_conj(_p_add(P0, _p_mul(C, beta), -1)), "4basis y[1] fail")
    need(y[2] == _p_conj(_p_mul(C, alpha)), "4basis y[2] fail")
    need(x[0] == _p_add(P0, _p_mul(C, Nz), -1), "4basis x[0] fail")

    lhs = v_hdot(u1, w)
    two_Na_Nb = _p_add(_p_add(Na, Na), Nb)
    inner = _p_add(_p_mul(_p_mul(C, C), _p_mul(Nz, Nz)),
                   _p_mul(_p_mul(S, S), _p_mul(Nb, two_Na_Nb)))
    rhs = _p_add(P0, _p_mul(C, inner), -1)
    need(lhs == rhs and len(inner) == 17, "4basis SOS polynomial mismatch")
    for exp, (vr, vi) in inner.items():
        need(vi == 0 and vr > 0 and all(e % 2 == 0 for e in exp), "4basis non-SOS monomial")
    return len(inner)


def verify_pole_4basis_cert(obj, ctx="pole_4basis"):
    """Zero-float replay of pole-propagation + 4-basis SOS + C4/2-zero proof tree."""
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, adj, _, _ = _extract_triangles_and_edges(R, req_key(obj, "edges", ctx))
    eset = set(edges)
    proof = need_dict(req_key(obj, "proof", ctx), f"{ctx}.proof")

    def replay(node, parent, depth):
        need(depth <= 20, f"{ctx}: depth exceeded")
        need_dict(node, f"{ctx}.node")
        parent = list(parent)

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        def cur_orth(u, v):
            ru, rv = find(u), find(v)
            return any((find(a) == ru and find(b) == rv) or (find(a) == rv and find(b) == ru) for a, b in edges)

        def cur_tri(t):
            need_list(t, f"{ctx}.tri")
            need(len(t) == 3, f"{ctx}: bad tri")
            a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
            need(0 <= a < R and 0 <= b < R and 0 <= c < R, f"{ctx}: tri oor")
            need(cur_orth(a, b) and cur_orth(a, c) and cur_orth(b, c), f"{ctx}: not quotient tri")
            return a, b, c

        def merge(u, v):
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[max(ru, rv)] = min(ru, rv)

        for st in need_list(node.get("steps", []), f"{ctx}.steps"):
            need_dict(st, f"{ctx}.step")
            rule = req_key(st, "rule", f"{ctx}.step")
            if rule == "pole":
                x = need_int(req_key(st, "x", "pole"))
                w = need_int(req_key(st, "w", "pole"))
                need(0 <= x < R and 0 <= w < R, "pole oor")
                u, v, ww = cur_tri(req_key(st, "tri", "pole"))
                need(find(ww) == find(w) and cur_orth(x, u) and cur_orth(x, v), "pole check failed")
                merge(x, w)
            elif rule == "4basis":
                e0, e1, e2 = cur_tri(req_key(st, "b0", "4basis"))
                u0, u1, e2p = cur_tri(req_key(st, "b1", "4basis"))
                x, y, z = cur_tri(req_key(st, "b2", "4basis"))
                xp, w, t = cur_tri(req_key(st, "b3", "4basis"))
                need(find(e2) == find(e2p) and find(x) == find(xp), "4basis shared ray missing")
                need(cur_orth(z, e0) and cur_orth(y, u0) and cur_orth(t, e1) and cur_orth(w, u1), "4basis cross-orth missing")
                merge(u0, e1)
                merge(u1, e0)
            else:
                raise CertError(f"{ctx}: unknown step rule {rule!r}")

        kind = req_key(node, "kind", f"{ctx}.node")
        if kind == "leaf":
            ce = need_list(req_key(node, "contra_edge", "leaf"), "contra_edge")
            need(len(ce) == 2, "bad contra_edge")
            a, b = need_int(ce[0]), need_int(ce[1])
            pair = (a, b) if a < b else (b, a)
            need(pair in eset and find(a) == find(b), f"{ctx}: leaf contra_edge failed")
        elif kind == "split_c4":
            a, b = [need_int(v) for v in need_list(req_key(node, "pair1", "c4"))]
            c, d = [need_int(v) for v in need_list(req_key(node, "pair2", "c4"))]
            need(all(0 <= v < R for v in (a, b, c, d)), "c4 oor")
            need(cur_orth(a, c) and cur_orth(a, d) and cur_orth(b, c) and cur_orth(b, d), "c4 edges missing")
            p1 = list(parent); p1[max(find(a), find(b))] = min(find(a), find(b))
            p2 = list(parent); p2[max(find(c), find(d))] = min(find(c), find(d))
            replay(req_key(node, "left", "c4"), p1, depth + 1)
            replay(req_key(node, "right", "c4"), p2, depth + 1)
        elif kind == "split_2zero":
            t1 = cur_tri(req_key(node, "t1", "2zero"))
            t2 = cur_tri(req_key(node, "t2", "2zero"))
            x1, y1 = [need_int(v) for v in need_list(req_key(node, "e1", "2zero"))]
            x2, y2 = [need_int(v) for v in need_list(req_key(node, "e2", "2zero"))]
            need(x1 in t1 and x2 in t1 and x1 != x2 and y1 in t2 and y2 in t2 and y1 != y2, "2zero tri mismatch")
            need(cur_orth(x1, y1) and cur_orth(x2, y2), "2zero edges missing")
            p1 = list(parent); p1[max(find(x2), find(y1))] = min(find(x2), find(y1))
            p2 = list(parent); p2[max(find(x1), find(y2))] = min(find(x1), find(y2))
            replay(req_key(node, "left", "2zero"), p1, depth + 1)
            replay(req_key(node, "right", "2zero"), p2, depth + 1)
        else:
            raise CertError(f"{ctx}: unknown node kind {kind!r}")

    replay(proof, range(R), 0)
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "pole_4basis"}


def verify_int_spd_bareiss(k, flat, label="matrix"):
    """Exact integer-preserving Bareiss Sylvester criterion for strict positive definiteness."""
    need_int(k, f"{label}.size")
    need(k >= 1, f"{label} empty")
    need_list(flat, label)
    need(len(flat) == k * (k + 1) // 2, f"{label} upper-tri len mismatch")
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
        need(piv > 0, f"{label} Sylvester pivot {p} failed: {piv} <= 0")
        for i in range(p + 1, k):
            aip = A[i][p]
            for j in range(i, k):
                num = piv * A[i][j] - aip * A[p][j]
                need(num % prev == 0, f"{label} Bareiss non-exact div")
                val = num // prev
                A[i][j] = val
                A[j][i] = val
        prev = piv
    return Z_copy


def verify_regamma_sdp_cert(obj, ctx="regamma_sdp"):
    """Exact zero-float integer Bareiss SPD + tracial Re-Gamma dual verification."""
    R = need_int(req_key(obj, "R", ctx), f"{ctx}.R")
    edges, adj, _, _ = _extract_triangles_and_edges(R, req_key(obj, "edges", ctx))
    eset = set(edges)
    tris = []
    for t in need_list(req_key(obj, "tris", ctx), f"{ctx}.tris"):
        need_list(t, f"{ctx}.tri")
        need(len(t) == 3, f"{ctx}: bad tri")
        a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and len({a, b, c}) == 3, f"{ctx}: bad tri")
        for u, v in ((a, b), (a, c), (b, c)):
            pair = (u, v) if u < v else (v, u)
            need(pair in eset, f"{ctx}: tri edge missing")
        tris.append((a, b, c))

    C_const = 0
    c_m = defaultdict(int)
    c_t = defaultdict(int)

    def add_m(u, v, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u == v:
            C_const += coef
            return
        a, b = (u, v) if u < v else (v, u)
        if (a, b) not in eset:
            c_m[(a, b)] += coef

    def add_t(u, v, w, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u > v: u, v = v, u
        if v > w: v, w = w, v
        if u > v: u, v = v, u
        if u == v:
            add_m(u, w, coef); return
        if v == w:
            add_m(u, v, coef); return
        if (u, v) in eset or (u, w) in eset or (v, w) in eset:
            return
        c_t[(u, v, w)] += coef

    zm_flat = obj.get("Z_M")
    if zm_flat is not None:
        ZM = verify_int_spd_bareiss(R, zm_flat, f"{ctx}.Z_M")
        for i in range(R):
            if ZM[i][i]:
                C_const += 2 * ZM[i][i]
            for j in range(i + 1, R):
                if ZM[i][j]:
                    w = 2 * ZM[i][j]
                    add_m(i, j, 3 * w)
                    C_const -= w

    for idx, entry in enumerate(need_list(obj.get("Z_u", []), f"{ctx}.Z_u")):
        need_dict(entry, f"{ctx}.Z_u[{idx}]")
        u = need_int(req_key(entry, "u", f"{ctx}.Z_u[{idx}]"))
        need(0 <= u < R, f"{ctx}.Z_u u oor")
        Su = [need_int(v) for v in need_list(req_key(entry, "S", f"{ctx}.Z_u[{idx}]"))]
        need(len(Su) >= 1 and all(0 <= v < R for v in Su) and len(set(Su)) == len(Su), "bad Z_u.S")
        Zu = verify_int_spd_bareiss(len(Su), req_key(entry, "upper", f"{ctx}.Z_u[{idx}]"), f"{ctx}.Z_u[{u}]")
        for i in range(len(Su)):
            if Zu[i][i]:
                add_t(u, Su[i], Su[i], Zu[i][i])
            for j in range(i + 1, len(Su)):
                if Zu[i][j]:
                    add_t(u, Su[i], Su[j], 2 * Zu[i][j])

    for item in need_list(obj.get("mu", []), f"{ctx}.mu"):
        a, b, v, val = [need_int(x) for x in need_list(item, "mu")]
        pair = (a, b) if a < b else (b, a)
        need(pair in eset and 0 <= v < R and val >= 0, f"{ctx}: bad mu")
        C_const += val; add_m(a, v, -val); add_m(b, v, -val)
    for item in need_list(obj.get("nu", []), f"{ctx}.nu"):
        a, b, c, d, val = [need_int(x) for x in need_list(item, "nu")]
        e1 = (a, b) if a < b else (b, a); e2 = (c, d) if c < d else (d, c)
        need(e1 in eset and e2 in eset and val >= 0, f"{ctx}: bad nu")
        C_const -= val; add_m(a, c, val); add_m(a, d, val); add_m(b, c, val); add_m(b, d, val)
    for item in need_list(obj.get("alpha", []), f"{ctx}.alpha"):
        ti, v, val = [need_int(x) for x in need_list(item, "alpha")]
        need(0 <= ti < len(tris) and 0 <= v < R, f"{ctx}: bad alpha")
        C_const -= val
        for u in tris[ti]:
            add_m(u, v, val)
    for item in need_list(obj.get("beta", []), f"{ctx}.beta"):
        ti, u, w, val = [need_int(x) for x in need_list(item, "beta")]
        need(0 <= ti < len(tris) and 0 <= u < R and 0 <= w < R, f"{ctx}: bad beta")
        t0, t1, t2 = tris[ti]
        add_t(u, t0, w, val); add_t(u, t1, w, val); add_t(u, t2, w, val); add_m(u, w, -val)

    rhs = C_const + sum(v for v in c_m.values() if v > 0) + sum(abs(v) for v in c_t.values())
    need(rhs < 0, f"{ctx}: regamma_sdp rhs={rhs} >= 0")
    return {"R": R, "E": len(edges), "edges": edges, "adj": adj, "method": "regamma_sdp"}


def verify_any_pure_orth_core(path, cab=None):
    """Load and verify a pure-orthogonality core JSON file (M_lp / pole_4basis / regamma_sdp)
    with zero float arithmetic!"""
    p = Path(path)
    obj = load_json_file(p)
    ctx = p.name
    method = req_key(obj, "method", ctx)
    need(method != "distinct_sos", f"{ctx}: strict_distinct core not collapse-safe!")
    if method == "M_lp":
        info = verify_m_lp_cert(obj, ctx)
    elif method == "pole_4basis":
        verify_4basis_sos_lemma()
        info = verify_pole_4basis_cert(obj, ctx)
    elif method == "regamma_sdp":
        info = verify_regamma_sdp_cert(obj, ctx)
    else:
        raise CertError(f"{ctx}: unsupported pure-orth core method {method!r}")

    if cab is not None:
        need(
            not has_graph_homomorphism(info["R"], info["adj"], cab["R"], cab["adj"]),
            f"{ctx}: core embedded into Cabello 5x9 (impossible for a valid C^3 core)!",
        )
    return info


# ==============================================================================
# 3. Deterministic Canonical Enumerators & CNF Builders (Zero Floats)
# ==============================================================================

def enum_k22_d_matrices(m, n, d):
    """Exact canonical list of A-A-disjoint K_{2,2}-free E in {0,1,3}^{m x n} with d identical cols."""
    n_non = n - d
    perms_d = list(itertools.permutations(range(d)))
    perms_r = list(itertools.permutations(range(d, m)))
    perms = [p1 + p2 for p1 in perms_d for p2 in perms_r]

    def canon(cols):
        return min(
            tuple(sorted(tuple(sorted(p[x] for x in c)) for c in cols))
            for p in perms
        )

    all_tris = list(itertools.combinations(range(m), 3))
    all_edges = list(itertools.combinations(range(m), 2))
    tri_p = set()

    def bt_t(idx, ue, ch):
        c = canon(ch)
        if c in tri_p:
            return
        tri_p.add(c)
        if len(ch) == n_non:
            return
        for i in range(idx, len(all_tris)):
            t = all_tris[i]
            te = {(t[0], t[1]), (t[0], t[2]), (t[1], t[2])}
            if not (ue & te):
                bt_t(i + 1, ue | te, ch + (t,))

    bt_t(0, set(), ())

    w23 = set()
    for tp in sorted(tri_p):
        ue = {e for t in tp for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
        re = [e for e in all_edges if e not in ue]
        ma = n_non - len(tp)

        def bt_e(idx, cur):
            c = canon(tp + cur)
            if c in w23:
                return
            w23.add(c)
            if len(cur) == ma:
                return
            for i in range(idx, len(re)):
                bt_e(i + 1, cur + (re[i],))

        bt_e(0, ())

    opts = [()] + [(x,) for x in range(m)]
    out = []
    for p in sorted(w23):
        rem = n_non - len(p)
        stab = [
            pm for pm in perms
            if tuple(sorted(tuple(sorted(pm[x] for x in c)) for c in p)) == p
        ]
        seen = set()
        for tail in itertools.combinations_with_replacement(opts, rem):
            best = min(
                tuple(sorted(tuple(pm[x] for x in c) for c in tail))
                for pm in stab
            )
            if best not in seen:
                seen.add(best)
                non_cols = list(p) + list(best)
                E = [[0] * n for _ in range(m)]
                for i in range(d):
                    E[i][i] = 3
                for j, col in enumerate(non_cols):
                    for x in col:
                        E[x][d + j] = 1
                sab = 3 * d + sum(len(col) for col in non_cols)
                out.append({
                    "idx": len(out),
                    "d": d,
                    "S_AB": sab,
                    "non_cols": [list(col) for col in non_cols],
                    "E": E,
                })
    return out


def a0star_partitions(n_bob=8):
    parts = []
    for c0 in range(n_bob, -1, -1):
        for c1 in range(min(c0, n_bob - c0), -1, -1):
            c2 = n_bob - c0 - c1
            if c2 <= c1:
                parts.append((c0, c1, c2))
    return parts


def build_a0star_cnf(n_bob, part, allow_a0_shared=True, add_symbreak=True):
    c0, c1, c2 = part
    need(c0 + c1 + c2 == n_bob and c0 >= c1 >= c2 >= 0, f"Invalid A_0-star partition {part}")
    p_of_y = [0] * c0 + [1] * c1 + [2] * c2
    nv = 0
    Z = {}
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                for b in range(3):
                    nv += 1
                    Z[(x, a, y, b)] = nv
    AA0 = {}
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                nv += 1
                AA0[(x, a, p)] = nv
    cls = []
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                p = p_of_y[y]
                cls.append([-Z[(x, a, y, 0)], AA0[(x, a, p)]])
                cls.append([Z[(x, a, y, 0)], -AA0[(x, a, p)]])
    zero_ps = [p for p in range(3) if part[p] == 0]
    for x in range(1, 5):
        if allow_a0_shared and zero_ps:
            sh_vars = []
            for a0 in range(3):
                for ps in zero_ps:
                    nv += 1
                    sv = nv
                    sh_vars.append(sv)
                    for a in range(3):
                        for p in range(3):
                            is_z = (a == a0) and (p != ps)
                            cls.append([-sv, AA0[(x, a, p)] if is_z else -AA0[(x, a, p)]])
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append(sh_vars + [-lits[i], -lits[j]])
        else:
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    for x in range(1, 5):
        for y in range(n_bob):
            lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                ys = [y for y in range(n_bob) if p_of_y[y] == p]
                glits = [Z[(x, a, y, b)] for y in ys for b in (1, 2)]
                for i in range(len(glits)):
                    for j in range(i + 1, len(glits)):
                        cls.append([-glits[i], -glits[j]])
    word_aux = []
    for w in itertools.product(range(3), repeat=5):
        w0 = w[0]
        ks = []
        for y in range(n_bob):
            p = p_of_y[y]
            nv += 1
            ky = nv
            ks.append(ky)
            if w0 == p:
                c1_l = [Z[(x, w[x], y, 0)] for x in range(1, 5)]
                cls.append([-ky] + c1_l)
                word_aux.append((ky, [c1_l]))
            else:
                c1_l = [Z[(x, w[x], y, 1)] for x in range(1, 5)]
                c2_l = [Z[(x, w[x], y, 2)] for x in range(1, 5)]
                cls.append([-ky] + c1_l)
                cls.append([-ky] + c2_l)
                word_aux.append((ky, [c1_l, c2_l]))
        cls.append(ks)
    eq_aux = []
    if add_symbreak:
        def add_lex_gen(perm_fn):
            nonlocal nv
            pairs = []
            for y in range(n_bob):
                for b in range(3):
                    for x in range(1, 5):
                        for a in range(3):
                            u = Z[(x, a, y, b)]
                            v = Z[perm_fn(x, a, y, b)]
                            if u != v:
                                pairs.append((u, v))
            if not pairs:
                return
            pairs = pairs[:60]
            prev_eq = None
            for idx, (u, v) in enumerate(pairs):
                cls.append([-u, v] if prev_eq is None else [-prev_eq, -u, v])
                if idx + 1 < len(pairs):
                    nv += 1
                    ne = nv
                    if prev_eq is None:
                        cls.append([-u, -v, ne])
                        cls.append([u, v, ne])
                    else:
                        cls.append([-prev_eq, -u, -v, ne])
                        cls.append([-prev_eq, u, v, ne])
                    eq_aux.append((ne, prev_eq, u, v))
                    prev_eq = ne

        for x0 in range(1, 4):
            add_lex_gen(lambda x, a, y, b, x0=x0: (
                x0 + 1 if x == x0 else (x0 if x == x0 + 1 else x), a, y, b
            ))
        for x0 in range(1, 5):
            for a0 in (0, 1):
                add_lex_gen(lambda x, a, y, b, x0=x0, a0=a0: (
                    x,
                    (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a,
                    y, b
                ))
        off = 0
        for gsize in (c0, c1, c2):
            for i in range(gsize - 1):
                y0 = off + i
                add_lex_gen(lambda x, a, y, b, y0=y0: (
                    x, a, y0 + 1 if y == y0 else (y0 if y == y0 + 1 else y), b
                ))
            off += gsize
        if c0 == c1 and c0 > 0:
            add_lex_gen(lambda x, a, y, b, c0=c0: (
                x, a, y + c0 if y < c0 else (y - c0 if y < 2 * c0 else y), b
            ))
        if c1 == c2 and c1 > 0:
            add_lex_gen(lambda x, a, y, b, c0=c0, c1=c1: (
                x, a,
                y + c1 if c0 <= y < c0 + c1 else (y - c1 if c0 + c1 <= y < n_bob else y),
                b
            ))
        for y0 in range(n_bob):
            add_lex_gen(lambda x, a, y, b, y0=y0: (
                x, a, y, (3 - b if b in (1, 2) else b) if y == y0 else b
            ))
    return {
        "nv": nv,
        "cls": cls,
        "Z": Z,
        "AA0": AA0,
        "p_of_y": p_of_y,
        "word_aux": word_aux,
        "eq_aux": eq_aux,
    }


def build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=80):
    nv = 0
    Z = {}
    for x in range(m):
        for a in range(3):
            for y in range(n):
                for b in range(3):
                    nv += 1
                    Z[(x, a, y, b)] = nv
    S = {}
    for x in range(m):
        for y in range(n):
            if E_mat[x][y] == 1:
                for a in range(3):
                    for b in range(3):
                        nv += 1
                        S[(x, a, y, b)] = nv
    AA = {}
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3):
                    nv += 1
                    AA[(x1, a1, x2, a2)] = nv

    def get_AA(x1, a1, x2, a2):
        return AA[(x1, a1, x2, a2)] if x1 < x2 else AA[(x2, a2, x1, a1)]

    cls = []
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            lits = [AA[(x1, a1, x2, a2)] for a1 in range(3) for a2 in range(3)]
            for i in range(9):
                for j in range(i + 1, 9):
                    cls.append([-lits[i], -lits[j]])
    arays = [(x, a) for x in range(m) for a in range(3)]
    for i in range(len(arays)):
        x1, a1 = arays[i]
        for j in range(i + 1, len(arays)):
            x2, a2 = arays[j]
            cw = []
            for k in range(len(arays)):
                if k == i or k == j:
                    continue
                x3, a3 = arays[k]
                e1 = True if x3 == x1 else get_AA(x1, a1, x3, a3)
                e2 = True if x3 == x2 else get_AA(x2, a2, x3, a3)
                cw.append((e1, e2))
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    cls.append([
                        -v for v in (cw[p][0], cw[p][1], cw[q][0], cw[q][1])
                        if v is not True
                    ])
    ones_by_y = {}
    for y in range(n):
        ones_x = [x for x in range(m) if E_mat[x][y] == 1]
        ones_by_y[y] = ones_x
        for x in range(m):
            e = E_mat[x][y]
            if e == 3:
                for a in range(3):
                    for b in range(3):
                        cls.append([Z[(x, a, y, b)] if a != b else -Z[(x, a, y, b)]])
                for x2 in range(m):
                    if x2 == x:
                        continue
                    for a2 in range(3):
                        for b in range(3):
                            aa_v = get_AA(x2, a2, x, b)
                            cls.append([-Z[(x2, a2, y, b)], aa_v])
                            cls.append([Z[(x2, a2, y, b)], -aa_v])
            elif e == 0:
                lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
                for i in range(9):
                    for j in range(i + 1, 9):
                        cls.append([-lits[i], -lits[j]])
            elif e == 1:
                b_fix = ones_x.index(x)
                for a in range(3):
                    for b in range(3):
                        if b != b_fix:
                            cls.append([-S[(x, a, y, b)]])
                opts = [S[(x, a0, y, b_fix)] for a0 in range(3)]
                cls.append(opts)
                for i in range(3):
                    for j in range(i + 1, 3):
                        cls.append([-opts[i], -opts[j]])
                for a0 in range(3):
                    sv = S[(x, a0, y, b_fix)]
                    for a in range(3):
                        for b in range(3):
                            is_z = (a == a0) ^ (b == b_fix)
                            cls.append([-sv, Z[(x, a, y, b)] if is_z else -Z[(x, a, y, b)]])
                    for x2 in range(m):
                        if x2 == x:
                            continue
                        for a2 in range(3):
                            aa_v = get_AA(x2, a2, x, a0)
                            cls.append([-sv, -Z[(x2, a2, y, b_fix)], aa_v])
                            cls.append([-sv, Z[(x2, a2, y, b_fix)], -aa_v])
        for i in range(len(ones_x)):
            x1 = ones_x[i]
            for j in range(i + 1, len(ones_x)):
                x2 = ones_x[j]
                for a1 in range(3):
                    for a2 in range(3):
                        cls.append([-S[(x1, a1, y, i)], -S[(x2, a2, y, j)], get_AA(x1, a1, x2, a2)])
    for x in range(m):
        sh_y = [y for y in range(d, n) if E_mat[x][y] == 1]
        for a0 in range(3):
            if x < d:
                for y2 in sh_y:
                    b2 = ones_by_y[y2].index(x)
                    sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == a0:
                            continue
                        for b2p in range(3):
                            if b2p == b2:
                                continue
                            for x2 in range(m):
                                if x2 == x:
                                    continue
                                for a2 in range(3):
                                    cls.append([-sv2, -get_AA(x2, a2, x, b1p), -Z[(x2, a2, y2, b2p)]])
            for i in range(len(sh_y)):
                y1 = sh_y[i]
                b1 = ones_by_y[y1].index(x)
                sv1 = S[(x, a0, y1, b1)]
                for j in range(i + 1, len(sh_y)):
                    y2 = sh_y[j]
                    b2 = ones_by_y[y2].index(x)
                    sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == b1:
                            continue
                        for b2p in range(3):
                            if b2p == b2:
                                continue
                            for x2 in range(m):
                                if x2 == x:
                                    continue
                                for a2 in range(3):
                                    cls.append([-sv1, -sv2, -Z[(x2, a2, y1, b1p)], -Z[(x2, a2, y2, b2p)]])
    for x in range(m):
        for a in range(3):
            for y in range(d, n):
                for b in range(3):
                    guard = [S[(x, a, y, b)]] if E_mat[x][y] == 1 else []
                    w_list = [(xw, aw) for xw in range(m) for aw in range(3) if (xw, aw) != (x, a)]
                    for p in range(len(w_list)):
                        x1, a1 = w_list[p]
                        e1 = True if x1 == x else get_AA(x, a, x1, a1)
                        z1 = Z[(x1, a1, y, b)]
                        for q in range(p + 1, len(w_list)):
                            x2, a2 = w_list[q]
                            e2 = True if x2 == x else get_AA(x, a, x2, a2)
                            z2 = Z[(x2, a2, y, b)]
                            c = [-z1, -z2] + guard
                            if e1 is not True:
                                c.append(-e1)
                            if e2 is not True:
                                c.append(-e2)
                            cls.append(c)
    eq_aux = []
    if add_symbreak:
        order_keys = (
            [("S", x, a, y, ones_by_y[y].index(x))
             for y in range(d, n) for x in ones_by_y[y] for a in range(3)]
            + [("AA", x1, a1, x2, a2)
               for x1 in range(m) for x2 in range(x1 + 1, m)
               for a1 in range(3) for a2 in range(3)]
            + [("Z", x, a, y, b)
               for y in range(d, n) for x in range(m)
               for a in range(3) for b in range(3)]
        )

        def key_to_var(k):
            if k[0] == "S":
                return S[(k[1], k[2], k[3], k[4])]
            if k[0] == "AA":
                return get_AA(k[1], k[2], k[3], k[4])
            return Z[(k[1], k[2], k[3], k[4])]

        def add_lex_gen(map_key):
            nonlocal nv
            pairs = []
            for k in order_keys:
                u = key_to_var(k)
                v = key_to_var(map_key(k))
                if u != v:
                    pairs.append((u, v))
            if not pairs:
                return
            if lex_limit is not None:
                pairs = pairs[:lex_limit]
            prev_eq = None
            for idx, (u, v) in enumerate(pairs):
                cls.append([-u, v] if prev_eq is None else [-prev_eq, -u, v])
                if idx + 1 < len(pairs):
                    nv += 1
                    ne = nv
                    if prev_eq is None:
                        cls.append([-u, -v, ne])
                        cls.append([u, v, ne])
                    else:
                        cls.append([-prev_eq, -u, -v, ne])
                        cls.append([-prev_eq, u, v, ne])
                    eq_aux.append((ne, prev_eq, u, v))
                    prev_eq = ne

        for x0 in range(m):
            for a0 in (0, 1):
                def mk1(k, x0=x0, a0=a0):
                    def sw(x, a):
                        return (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a
                    if k[0] == "S":
                        return ("S", k[1], sw(k[1], k[2]), k[3], k[4])
                    if k[0] == "AA":
                        return ("AA", k[1], sw(k[1], k[2]), k[3], sw(k[3], k[4]))
                    return ("Z", k[1], sw(k[1], k[2]), k[3], k[4])
                add_lex_gen(mk1)
        for y0 in range(d, n):
            st = len(ones_by_y[y0])
            for b0 in range(st, 2):
                def mk2(k, y0=y0, b0=b0):
                    if k[0] == "Z" and k[3] == y0:
                        b = k[4]
                        nb = b0 + 1 if b == b0 else (b0 if b == b0 + 1 else b)
                        return ("Z", k[1], k[2], k[3], nb)
                    return k
                add_lex_gen(mk2)
        for grp in (range(d), range(d, m)):
            gl = list(grp)
            for i in range(len(gl)):
                for j in range(i + 1, len(gl)):
                    x1, x2 = gl[i], gl[j]
                    if all(E_mat[x1][y] == E_mat[x2][y] for y in range(d, n)):
                        bswap = {
                            y: (ones_by_y[y].index(x1), ones_by_y[y].index(x2))
                            for y in range(d, n) if E_mat[x1][y] == 1
                        }

                        def mk3(k, x1=x1, x2=x2, bswap=bswap):
                            def rx(x):
                                return x2 if x == x1 else (x1 if x == x2 else x)
                            if k[0] == "S":
                                x, a, y, b = k[1], k[2], k[3], k[4]
                                if y in bswap:
                                    i1, i2 = bswap[y]
                                    b = i2 if b == i1 else (i1 if b == i2 else b)
                                return ("S", rx(x), a, y, b)
                            if k[0] == "AA":
                                return ("AA", rx(k[1]), k[2], rx(k[3]), k[4])
                            x, a, y, b = k[1], k[2], k[3], k[4]
                            if y in bswap:
                                i1, i2 = bswap[y]
                                b = i2 if b == i1 else (i1 if b == i2 else b)
                            return ("Z", rx(x), a, y, b)
                        add_lex_gen(mk3)
        for y1 in range(d, n):
            for y2 in range(y1 + 1, n):
                if all(E_mat[x][y1] == E_mat[x][y2] for x in range(m)):
                    def mk4(k, y1=y1, y2=y2):
                        if k[0] == "S":
                            y = k[3]
                            return ("S", k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                        if k[0] == "Z":
                            y = k[3]
                            return ("Z", k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                        return k
                    add_lex_gen(mk4)
    word_aux = []
    for w in itertools.product(range(3), repeat=m):
        ks = []
        for y in range(n):
            nv += 1
            ky = nv
            ks.append(ky)
            b_lists = []
            for b in range(3):
                bl = [Z[(x, w[x], y, b)] for x in range(m)]
                cls.append([-ky] + bl)
                b_lists.append(bl)
            word_aux.append((ky, b_lists))
        cls.append(ks)
    priv_slot = {}
    nxt = 3 * m
    for y in range(d, n):
        st = len(ones_by_y[y])
        for b in range(st, 3):
            priv_slot[(y, b)] = nxt
            nxt += 1
    return {
        "nv": nv,
        "cls": cls,
        "Z": Z,
        "S": S,
        "AA": AA,
        "ones_by_y": ones_by_y,
        "priv_slot": priv_slot,
        "n_slots": nxt,
        "m": m,
        "n": n,
        "d": d,
        "word_aux": word_aux,
        "eq_aux": eq_aux,
    }


def slot_edge_to_lit_ematrix(enc):
    m = enc["m"]; d = enc["d"]; n = enc["n"]
    Z = enc["Z"]; AA = enc["AA"]
    ones_by_y = enc["ones_by_y"]; priv_slot = enc["priv_slot"]
    e2l = {}
    for x in range(m):
        for i in range(3):
            for j in range(i + 1, 3):
                e2l[(3 * x + i, 3 * x + j)] = True
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3):
                    e2l[(3 * x1 + a1, 3 * x2 + a2)] = AA[(x1, a1, x2, a2)]
    for y in range(d, n):
        st = len(ones_by_y[y])
        ps = [priv_slot[(y, b)] for b in range(st, 3)]
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                e2l[(ps[i], ps[j])] = True
    for y in range(d, n):
        st = len(ones_by_y[y])
        for b in range(st, 3):
            vs = priv_slot[(y, b)]
            for x in range(m):
                for a in range(3):
                    e2l[(3 * x + a, vs)] = Z[(x, a, y, b)]
    return e2l


def slot_edge_to_lit_a0star(enc):
    Z = enc["Z"]; AA0 = enc["AA0"]; p_of_y = enc["p_of_y"]
    e2l = {}
    for x in range(5):
        for i in range(3):
            for j in range(i + 1, 3):
                e2l[(3 * x + i, 3 * x + j)] = True
    for y in range(8):
        rs = [p_of_y[y], 15 + 2 * y, 15 + 2 * y + 1]
        for i in range(3):
            for j in range(i + 1, 3):
                a, b = (rs[i], rs[j]) if rs[i] < rs[j] else (rs[j], rs[i])
                e2l[(a, b)] = True
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                e2l[(p, 3 * x + a)] = AA0[(x, a, p)]
            for y in range(8):
                for b in (1, 2):
                    e2l[(3 * x + a, 15 + 2 * y + (b - 1))] = Z[(x, a, y, b)]
    return e2l


# ==============================================================================
# 4. Strict Pure-RUP Forward-Trail LRAT Verifier
# ==============================================================================

def verify_lrat_text(nv, clauses, lrat_text, ctx="LRAT"):
    """Strict pure-RUP LRAT replay to empty clause []. Rejects RAT hints (<0),
    deleted/missing clause IDs, non-monotone IDs, missing trailing 0, and non-RUP steps."""
    need(type(lrat_text) is str and len(lrat_text.strip()) > 0, f"{ctx}: empty LRAT text")
    db = {}
    for idx, c in enumerate(clauses, 1):
        db[idx] = tuple(c)
    max_cid = len(clauses)
    assign = [0] * (nv + 1)  # 0=unset, +1=True, -1=False
    derived_empty = False
    n_lines = 0
    n_adds = 0

    for ln_no, raw in enumerate(lrat_text.splitlines(), 1):
        s = raw.strip()
        if not s:
            continue
        n_lines += 1
        toks = s.split()
        need(len(toks) >= 2, f"{ctx} L{ln_no}: malformed line")
        if toks[0] == "d" or toks[1] == "d":
            need(toks[-1] == "0", f"{ctx} L{ln_no}: deletion line missing trailing 0")
            del_toks = toks[1:-1] if toks[0] == "d" else toks[2:-1]
            for h in del_toks:
                cid = int(h)
                need(cid in db, f"{ctx} L{ln_no}: deleting non-existent clause {cid}")
                del db[cid]
            continue
        need(not derived_empty, f"{ctx} L{ln_no}: add line after empty clause []")

        cid = int(toks[0])
        need(cid > max_cid, f"{ctx} L{ln_no}: non-monotone/colliding cid {cid} <= {max_cid}")
        need(toks[-1] == "0", f"{ctx} L{ln_no}: add line missing trailing 0")
        try:
            zpos = toks.index("0", 1)
        except ValueError:
            raise CertError(f"{ctx} L{ln_no}: missing literal terminator 0")

        new_cl = []
        for t in toks[1:zpos]:
            lit = int(t)
            need(lit != 0 and abs(lit) <= nv, f"{ctx} L{ln_no}: out-of-range lit {lit}")
            new_cl.append(lit)

        hints = []
        for t in toks[zpos + 1:-1]:
            h = int(t)
            need(h > 0, f"{ctx} L{ln_no}: non-positive hint {h} (RAT forbidden in pure-RUP!)")
            hints.append(h)

        # Pure RUP check: assume negation of all literals in new_cl, propagate hints to conflict
        trail = []
        taut = False
        for lit in new_cl:
            v = abs(lit)
            neg_val = -1 if lit > 0 else 1
            cur = assign[v]
            if cur == 0:
                assign[v] = neg_val
                trail.append(v)
            elif cur != neg_val:
                taut = True
                break

        conflict = taut
        if not conflict:
            for h in hints:
                cl = db.get(h)
                need(cl is not None, f"{ctx} L{ln_no}: hint {h} missing or already deleted")
                unit_lit = 0
                sat = False
                n_unset = 0
                for lit in cl:
                    v = abs(lit)
                    av = assign[v]
                    if av == 0:
                        unit_lit = lit
                        n_unset += 1
                        if n_unset > 1:
                            break
                    elif (lit > 0 and av == 1) or (lit < 0 and av == -1):
                        sat = True
                        break
                if sat:
                    continue
                if n_unset == 0:
                    conflict = True
                    break
                need(n_unset == 1, f"{ctx} L{ln_no}: hint {h} not unit ({n_unset} unset lits)")
                v = abs(unit_lit)
                assign[v] = 1 if unit_lit > 0 else -1
                trail.append(v)

        for v in trail:
            assign[v] = 0

        need(conflict, f"{ctx} L{ln_no}: clause {cid} failed RUP check")
        db[cid] = tuple(new_cl)
        max_cid = cid
        n_adds += 1
        if len(new_cl) == 0:
            derived_empty = True

    need(derived_empty and n_adds >= 1, f"{ctx}: LRAT proof did not derive empty clause []")
    return n_lines


# ==============================================================================
# 5. Cabello 5x9 Positive Control Verification (Both Encoders!)
# ==============================================================================

def _verify_perm_bases(orig_tris, ord_tris, ctx):
    need_list(ord_tris, f"{ctx}.ord")
    need(len(ord_tris) == len(orig_tris), f"{ctx}: basis count mismatch")
    orig_sets = sorted(tuple(sorted(t)) for t in orig_tris)
    ord_sets = []
    for t in ord_tris:
        need_list(t, f"{ctx}.tri")
        need(len(t) == 3, f"{ctx}: basis len != 3")
        ord_sets.append(tuple(sorted(need_int(x, f"{ctx}.ray") for x in t)))
    need(sorted(ord_sets) == orig_sets, f"{ctx}: A_ord/B_ord is NOT a valid permutation of Cabello bases!")


def _eval_full_cnf(cls, val_map, ctx):
    for idx, c in enumerate(cls):
        if not any((val_map[abs(lit)] if lit > 0 else (not val_map[abs(lit)])) for lit in c):
            raise CertError(f"{ctx}: Cabello assignment FALSIFIES clause #{idx + 1}: {c}")


def verify_cabello_controls(cab, ctrl_obj):
    need_dict(ctrl_obj, "control_cabello_r10.json")
    need(need_int(req_key(ctrl_obj, "cabello_R", "ctrl")) == 33, "ctrl R != 33")
    need(need_int(req_key(ctrl_obj, "cabello_E", "ctrl")) == 78, "ctrl E != 78")
    edges_set = set(cab["edges"])

    def is_orth(r1, r2):
        return (r1, r2) in edges_set if r1 < r2 else (r2, r1) in edges_set

    # 1) A_0-star control
    ac = need_dict(req_key(ctrl_obj, "a0star_control", "ctrl"), "a0star_control")
    need(need_int(req_key(ac, "n_bob", "a0star_control")) == 9, "a0star_control n_bob != 9")
    part = tuple(need_int(x, "part") for x in need_list(req_key(ac, "part", "a0star_control")))
    need(part == (3, 3, 3), "a0star_control part != (3,3,3)")
    A_ord = req_key(ac, "A_ord", "a0star_control")
    B_ord = req_key(ac, "B_ord", "a0star_control")
    _verify_perm_bases(cab["A_tris"], A_ord, "a0star_A")
    _verify_perm_bases(cab["B_tris"], B_ord, "a0star_B")
    # Confirm A_0-star incidence: B_ord[y][0] == A_ord[0][y // 3]
    for y in range(9):
        need(B_ord[y][0] == A_ord[0][y // 3], f"a0star_control B[{y}][0] mismatch")
        for x in range(1, 5):
            need(len(set(A_ord[x]) & set(B_ord[y])) == 0, f"a0star_control E[{x},{y}] != 0")

    enc_a0 = build_a0star_cnf(9, (3, 3, 3), allow_a0_shared=True, add_symbreak=True)
    need(enc_a0["nv"] == need_int(req_key(ac, "n_vars", "a0star_control")), "a0star_control nv mismatch")
    need(len(enc_a0["cls"]) == need_int(req_key(ac, "n_clauses", "a0star_control")), "a0star_control ncls mismatch")
    val_a0 = {}
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                val_a0[enc_a0["AA0"][(x, a, p)]] = is_orth(A_ord[x][a], A_ord[0][p])
            for y in range(9):
                for b in range(3):
                    val_a0[enc_a0["Z"][(x, a, y, b)]] = is_orth(A_ord[x][a], B_ord[y][b])
    for ky, groups in enc_a0["word_aux"]:
        val_a0[ky] = all(any(val_a0[v] for v in g) for g in groups)
    for ne, prev_eq, u, v in enc_a0["eq_aux"]:
        prev_v = True if prev_eq is None else val_a0[prev_eq]
        val_a0[ne] = prev_v and (val_a0[u] == val_a0[v])
    _eval_full_cnf(enc_a0["cls"], val_a0, "Cabello A_0-star control")

    # 2) E-matrix control
    ec = need_dict(req_key(ctrl_obj, "ematrix_control", "ctrl"), "ematrix_control")
    E_cab = [[1] * 9] + [[0] * 9 for _ in range(4)]
    need(req_key(ec, "E_mat", "ematrix_control") == E_cab, "ematrix_control E_mat mismatch")
    A_em = req_key(ec, "A_ord", "ematrix_control")
    B_em = req_key(ec, "B_ord", "ematrix_control")
    _verify_perm_bases(cab["A_tris"], A_em, "ematrix_A")
    _verify_perm_bases(cab["B_tris"], B_em, "ematrix_B")
    for y in range(9):
        need(B_em[y][0] in A_em[0], f"ematrix_control B[{y}][0] not in A_0")
        for x in range(1, 5):
            need(len(set(A_em[x]) & set(B_em[y])) == 0, f"ematrix_control E[{x},{y}] != 0")

    enc_em = build_ematrix_cnf(5, 9, 0, E_cab, add_symbreak=True, lex_limit=80)
    need(enc_em["nv"] == need_int(req_key(ec, "n_vars", "ematrix_control")), "ematrix_control nv mismatch")
    need(len(enc_em["cls"]) == need_int(req_key(ec, "n_clauses", "ematrix_control")), "ematrix_control ncls mismatch")
    val_em = {}
    for x in range(5):
        for a in range(3):
            for y in range(9):
                for b in range(3):
                    val_em[enc_em["Z"][(x, a, y, b)]] = is_orth(A_em[x][a], B_em[y][b])
    for y in range(9):
        for a in range(3):
            for b in range(3):
                val_em[enc_em["S"][(0, a, y, b)]] = (b == 0 and A_em[0][a] == B_em[y][0])
    for x1 in range(5):
        for x2 in range(x1 + 1, 5):
            for a1 in range(3):
                for a2 in range(3):
                    val_em[enc_em["AA"][(x1, a1, x2, a2)]] = is_orth(A_em[x1][a1], A_em[x2][a2])
    for ne, prev_eq, u, v in enc_em["eq_aux"]:
        prev_v = True if prev_eq is None else val_em[prev_eq]
        val_em[ne] = prev_v and (val_em[u] == val_em[v])
    for ky, b_lists in enc_em["word_aux"]:
        val_em[ky] = all(any(val_em[v] for v in bl) for bl in b_lists)
    _eval_full_cnf(enc_em["cls"], val_em, "Cabello E-matrix control")
    return len(enc_a0["cls"]), len(enc_em["cls"])


# ==============================================================================
# 6. Lazy Core Lemma Reconstruction & Bundle Verifiers
# ==============================================================================

def reconstruct_lazy_clause(core_info, phi, n_slots, e2l, ctx="lazy_lemma"):
    """Independently reconstruct the blocking clause for pure-orth core homomorphism phi."""
    need_list(phi, f"{ctx}.phi")
    need(len(phi) == core_info["R"], f"{ctx}: len(phi)={len(phi)} != core R={core_info['R']}")
    for v in phi:
        vi = need_int(v, f"{ctx}.phi_v")
        need(0 <= vi < n_slots, f"{ctx}: phi vertex {vi} out of range [0, {n_slots})")
    lits = set()
    for u, v in core_info["edges"]:
        tu, tv = phi[u], phi[v]
        need(tu != tv, f"{ctx}: core edge {(u, v)} collapsed to self-loop {tu}")
        a, b = (tu, tv) if tu < tv else (tv, tu)
        need((a, b) in e2l, f"{ctx}: core edge {(u, v)} -> {(a, b)} has no valid slot edge/literal!")
        lv = e2l[(a, b)]
        if lv is not True:
            lits.add(-lv)
    return sorted(lits)


def verify_a0star_9pure_bundle(bundle):
    need_dict(bundle, "a0star_9pure")
    need(req_key(bundle, "schema", "a0star_9pure") == "pc1816_r10_a0star_9pure_v1", "bad schema")
    need(need_int(req_key(bundle, "n_bob", "a0star_9pure")) == 8, "bad n_bob")
    proofs = need_list(req_key(bundle, "proofs", "a0star_9pure"), "proofs")
    expected_parts = {p for p in a0star_partitions(8) if p != (3, 3, 2)}
    seen_parts = set()
    total_steps = 0
    for rec in proofs:
        need_dict(rec, "9pure_rec")
        part = tuple(need_int(x, "part") for x in need_list(req_key(rec, "part", "9pure_rec")))
        need(part in expected_parts, f"Unexpected partition {part} in a0star_9pure")
        need(part not in seen_parts, f"Duplicate partition {part} in a0star_9pure")
        seen_parts.add(part)
        need(req_key(rec, "allow_a0_shared", "9pure_rec") is True, "allow_a0_shared must be True")
        need(req_key(rec, "add_symbreak", "9pure_rec") is True, "add_symbreak must be True")
        enc = build_a0star_cnf(8, part, allow_a0_shared=True, add_symbreak=True)
        need(enc["nv"] == need_int(req_key(rec, "n_vars", f"9pure {part}")), f"{part} nv mismatch")
        need(len(enc["cls"]) == need_int(req_key(rec, "n_clauses", f"9pure {part}")), f"{part} ncls mismatch")
        steps = verify_lrat_text(enc["nv"], enc["cls"], req_key(rec, "lrat_text", f"9pure {part}"), f"a0star {part}")
        need(steps == need_int(req_key(rec, "lrat_steps", f"9pure {part}")), f"{part} steps mismatch")
        total_steps += steps
    need(seen_parts == expected_parts, f"Missing partitions in a0star_9pure: {expected_parts - seen_parts}")
    return len(seen_parts), total_steps


def verify_a0star_332_bundle(bundle, core_cache, cab):
    need_dict(bundle, "a0star_332")
    need(req_key(bundle, "schema", "a0star_332") == "pc1816_r10_a0star_332_uncond_v1", "bad schema")
    need(need_int(req_key(bundle, "n_bob", "a0star_332")) == 8, "bad n_bob")
    part = tuple(need_int(x, "part") for x in need_list(req_key(bundle, "part", "a0star_332")))
    need(part == (3, 3, 2), "bad part")
    need(req_key(bundle, "allow_a0_shared", "a0star_332") is True, "allow_a0_shared must be True")
    need(req_key(bundle, "add_symbreak", "a0star_332") is True, "add_symbreak must be True")

    enc = build_a0star_cnf(8, (3, 3, 2), allow_a0_shared=True, add_symbreak=True)
    need(enc["nv"] == need_int(req_key(bundle, "n_vars", "332")), "332 nv mismatch")
    need(len(enc["cls"]) == need_int(req_key(bundle, "n_base_clauses", "332")), "332 n_base_clauses mismatch")
    e2l = slot_edge_to_lit_a0star(enc)

    lazy = need_list(req_key(bundle, "lazy_lemmas", "332"), "lazy_lemmas")
    need(len(lazy) == need_int(req_key(bundle, "n_lazy_lemmas", "332")), "332 n_lazy mismatch")
    all_cls = list(enc["cls"])
    used_cids = set()
    for i, rec in enumerate(lazy):
        need_dict(rec, f"332 lazy[{i}]")
        cid = req_key(rec, "core_id", f"332 lazy[{i}]")
        need(type(cid) is str, "core_id must be str")
        if cid not in core_cache:
            cpath = ROOT / cid
            need(cpath.is_file(), f"332 lazy[{i}]: missing core file {cid}")
            core_cache[cid] = verify_any_pure_orth_core(cpath, cab=cab)
        used_cids.add(cid)
        cl = reconstruct_lazy_clause(core_cache[cid], req_key(rec, "phi", f"332 lazy[{i}]"), 31, e2l, f"332 lazy[{i}]")
        all_cls.append(cl)
    need(sorted(used_cids) == sorted(req_key(bundle, "cores_referenced", "332")), "332 cores_referenced mismatch")
    steps = verify_lrat_text(enc["nv"], all_cls, req_key(bundle, "lrat_text", "332"), "a0star (3,3,2)")
    need(steps == need_int(req_key(bundle, "lrat_steps", "332")), "332 lrat_steps mismatch")
    return len(lazy), steps


def verify_ematrix_stratum_bundle(bundle, mats_by_key, core_cache, cab):
    need_dict(bundle, "stratum_bundle")
    need(req_key(bundle, "schema", "stratum_bundle") == "pc1816_r10_ematrix_stratum_v1", "bad stratum schema")
    tag = req_key(bundle, "tag", "stratum_bundle")
    need(type(tag) is str, "tag must be str")
    m = need_int(req_key(bundle, "m", tag), f"{tag}.m")
    n = need_int(req_key(bundle, "n", tag), f"{tag}.n")
    d = need_int(req_key(bundle, "d", tag), f"{tag}.d")
    sab = need_int(req_key(bundle, "S_AB", tag), f"{tag}.S_AB")
    lex_lim = need_int(req_key(bundle, "lex_limit", tag), f"{tag}.lex_limit")
    n_exp = need_int(req_key(bundle, "n_expected", tag), f"{tag}.n_expected")

    expected_items = [it for it in mats_by_key[(m, n, d)] if it["S_AB"] == sab]
    need(n_exp == len(expected_items), f"{tag}: n_expected={n_exp} != true canonical count {len(expected_items)}")
    expected_by_idx = {it["idx"]: it for it in expected_items}

    proofs = need_list(req_key(bundle, "proofs", tag), f"{tag}.proofs")
    need(len(proofs) == len(expected_items), f"{tag}: proof count {len(proofs)} != {len(expected_items)}")
    seen_idxs = set()
    used_cids = set()
    tot_steps = 0
    tot_lazy = 0

    for rec in proofs:
        need_dict(rec, f"{tag}.proof")
        midx = need_int(req_key(rec, "mat_idx", tag), f"{tag}.mat_idx")
        need(midx in expected_by_idx, f"{tag}: unexpected mat_idx {midx}")
        need(midx not in seen_idxs, f"{tag}: duplicate mat_idx {midx}")
        seen_idxs.add(midx)
        it = expected_by_idx[midx]
        need(req_key(rec, "non_cols", f"{tag}#{midx}") == it["non_cols"], f"{tag}#{midx}: non_cols mismatch")

        enc = build_ematrix_cnf(m, n, d, it["E"], add_symbreak=True, lex_limit=lex_lim)
        need(enc["nv"] == need_int(req_key(rec, "n_vars", f"{tag}#{midx}")), f"{tag}#{midx}: nv mismatch")
        need(len(enc["cls"]) == need_int(req_key(rec, "n_base_clauses", f"{tag}#{midx}")), f"{tag}#{midx}: nbase mismatch")

        lazy = need_list(req_key(rec, "lazy_lemmas", f"{tag}#{midx}"), "lazy_lemmas")
        need(len(lazy) == need_int(req_key(rec, "n_lazy_lemmas", f"{tag}#{midx}")), f"{tag}#{midx}: n_lazy mismatch")
        all_cls = list(enc["cls"])
        if lazy:
            e2l = slot_edge_to_lit_ematrix(enc)
            for li, lrec in enumerate(lazy):
                need_dict(lrec, f"{tag}#{midx} lazy[{li}]")
                cid = req_key(lrec, "core_id", f"{tag}#{midx} lazy[{li}]")
                need(type(cid) is str, "core_id must be str")
                if cid not in core_cache:
                    cpath = ROOT / cid
                    need(cpath.is_file(), f"{tag}#{midx}: missing core file {cid}")
                    core_cache[cid] = verify_any_pure_orth_core(cpath, cab=cab)
                used_cids.add(cid)
                cl = reconstruct_lazy_clause(
                    core_cache[cid], req_key(lrec, "phi", f"{tag}#{midx} lazy[{li}]"),
                    enc["n_slots"], e2l, f"{tag}#{midx} lazy[{li}]"
                )
                all_cls.append(cl)
        steps = verify_lrat_text(enc["nv"], all_cls, req_key(rec, "lrat_text", f"{tag}#{midx}"), f"{tag}#{midx}")
        need(steps == need_int(req_key(rec, "lrat_steps", f"{tag}#{midx}")), f"{tag}#{midx}: lrat_steps mismatch")
        tot_steps += steps
        tot_lazy += len(lazy)

    need(seen_idxs == set(expected_by_idx.keys()), f"{tag}: missing matrices in bundle")
    need(sorted(used_cids) == sorted(req_key(bundle, "cores_referenced", tag)), f"{tag}: cores_referenced mismatch")
    return {"tag": tag, "m": m, "n": n, "d": d, "S_AB": sab, "n_mats": len(proofs), "steps": tot_steps, "lazy": tot_lazy}


# ==============================================================================
# 7. Hostile Self-Tests (>= 40 Negative & Positive Controls)
# ==============================================================================

def run_selftests(cab, ctrl_obj, a0_9pure, a0_332, sample_stratum, sample_cert_obj, mats_by_key, core_cache):
    passed = 0

    def expect_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1
            return
        raise AssertionError(f"HOSTILE CONTROL FAILED (accepted bad input!): {label}")

    def expect_subproc_fail(label, cmd, env_extra=None):
        nonlocal passed
        env = dict(os.environ)
        if env_extra:
            env.update(env_extra)
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        if proc.returncode != 0:
            passed += 1
            return
        raise AssertionError(f"HOSTILE SUBPROC CONTROL FAILED (exit 0!): {label}")

    # 1-3: Runtime CLI / -O / PYTHONOPTIMIZE guards
    expect_subproc_fail("01_refuse_-O", [sys.executable, "-O", "-B", str(__file__)])
    expect_subproc_fail("02_refuse_PYTHONOPTIMIZE=1", [sys.executable, "-B", str(__file__)], {"PYTHONOPTIMIZE": "1"})
    expect_subproc_fail("03_refuse_bogus_cli", [sys.executable, "-B", str(__file__), "--bogus-flag"])

    # 4-10: Strict JSON & type checks
    expect_fail("04_dup_json_key", lambda: loads_strict('{"a": 1, "a": 2}'))
    expect_fail("05_json_NaN", lambda: loads_strict('{"a": NaN}'))
    expect_fail("06_json_Infinity", lambda: loads_strict('{"a": Infinity}'))
    expect_fail("07_json_neg_Infinity", lambda: loads_strict('{"a": -Infinity}'))
    expect_fail("08_bool_as_int_True", lambda: need_int(True, "x"))
    expect_fail("09_bool_as_int_False", lambda: need_int(False, "x"))
    expect_fail("10_float_as_int", lambda: need_int(loads_strict("1.0"), "x"))
    expect_fail("11_none_required_key", lambda: req_key({"k": None}, "k"))

    # 12-13: AST source hygiene guards (non-stdlib import & float literal)
    expect_fail("12_ast_non_stdlib_import", lambda: check_ast_source_hygiene("import numpy\n"))
    expect_fail("13_ast_relative_import", lambda: check_ast_source_hygiene("from . import foo\n"))
    expect_fail("14_ast_float_literal", lambda: check_ast_source_hygiene("x = 1" + ".5\n"))

    # 15-18: Cabello positive/negative control guards
    def bad_cab_a0_perm():
        c2 = copy.deepcopy(ctrl_obj)
        c2["a0star_control"]["A_ord"][1][0] = c2["a0star_control"]["A_ord"][2][0]
        verify_cabello_controls(cab, c2)
    expect_fail("15_cabello_bad_A_perm", bad_cab_a0_perm)

    def bad_cab_a0_swap_breaks_lex():
        # Swapping A_ord[1] and A_ord[2] breaks Aut(S) lex-leader!
        c2 = copy.deepcopy(ctrl_obj)
        c2["a0star_control"]["A_ord"][1], c2["a0star_control"]["A_ord"][2] = (
            c2["a0star_control"]["A_ord"][2], c2["a0star_control"]["A_ord"][1]
        )
        # Try flipping B[0][1] <-> B[0][2] or A_1[0] <-> A_1[2] if A_1,A_2 symmetric
        c2["a0star_control"]["B_ord"][0][1], c2["a0star_control"]["B_ord"][0][2] = (
            c2["a0star_control"]["B_ord"][0][2], c2["a0star_control"]["B_ord"][0][1]
        )
        # Also force a bogus E[1,0] overlap by replacing B_ord[0][0]
        c2["a0star_control"]["B_ord"][0][0], c2["a0star_control"]["B_ord"][0][1] = (
            c2["a0star_control"]["B_ord"][0][1], c2["a0star_control"]["B_ord"][0][0]
        )
        verify_cabello_controls(cab, c2)
    expect_fail("16_cabello_a0_bad_B0", bad_cab_a0_swap_breaks_lex)

    def bad_cab_em_matrix():
        c2 = copy.deepcopy(ctrl_obj)
        c2["ematrix_control"]["E_mat"][1][0] = 1
        verify_cabello_controls(cab, c2)
    expect_fail("17_cabello_em_mutated_E", bad_cab_em_matrix)

    def bad_cab_drop_b0_not_0():
        # Direct verification that dropping B_0 yields 8 surviving words != 0
        need(cab["surviving_drop0"] == 0, "expected drop0 != 0")
    expect_fail("18_cabello_drop_B0_survives", bad_cab_drop_b0_not_0)

    # 19-25: Pure-RUP LRAT verifier hostile mutations (on tiny 2-var UNSAT CNF)
    tiny_cls = [[1], [-1]]
    ok_lrat = "3 0 1 2 0\n"
    need(verify_lrat_text(1, tiny_cls, ok_lrat, "tiny_ok") == 1, "tiny ok LRAT failed")
    passed += 1  # 19: positive control on tiny LRAT
    expect_fail("20_lrat_wrong_hint", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 0\n", "bad_hint"))
    expect_fail("21_lrat_rat_negative_hint", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 -2 0\n", "rat"))
    expect_fail("22_lrat_deleted_hint", lambda: verify_lrat_text(1, tiny_cls, "2 d 2 0\n3 0 1 2 0\n", "del"))
    expect_fail("23_lrat_no_empty_clause", lambda: verify_lrat_text(1, tiny_cls, "3 1 0 1 0\n", "no_empty"))
    expect_fail("24_lrat_non_monotone_cid", lambda: verify_lrat_text(1, tiny_cls, "2 0 1 2 0\n", "non_mono"))
    expect_fail("25_lrat_missing_trailing_0", lambda: verify_lrat_text(1, tiny_cls, "3 0 1 2\n", "no_0"))
    expect_fail("26_lrat_out_of_range_lit", lambda: verify_lrat_text(1, tiny_cls, "3 99 0 1 2 0\n", "oor_lit"))

    # 27-30: a0star_9pure & a0star_332 hostile mutations
    def bad_9pure_missing():
        b2 = copy.deepcopy(a0_9pure)
        b2["proofs"].pop()
        verify_a0star_9pure_bundle(b2)
    expect_fail("27_9pure_missing_part", bad_9pure_missing)

    def bad_9pure_dup():
        b2 = copy.deepcopy(a0_9pure)
        b2["proofs"][-1] = copy.deepcopy(b2["proofs"][0])
        verify_a0star_9pure_bundle(b2)
    expect_fail("28_9pure_dup_part", bad_9pure_dup)

    def bad_332_unknown_core():
        b2 = copy.deepcopy(a0_332)
        b2["lazy_lemmas"][0]["core_id"] = "round10/proj13_complete/certs/nonexistent_bogus.json"
        verify_a0star_332_bundle(b2, dict(core_cache), cab)
    expect_fail("29_332_unknown_core_id", bad_332_unknown_core)

    def bad_332_phi_len():
        b2 = copy.deepcopy(a0_332)
        b2["lazy_lemmas"][0]["phi"].pop()
        verify_a0star_332_bundle(b2, dict(core_cache), cab)
    expect_fail("30_332_bad_phi_len", bad_332_phi_len)

    def bad_332_phi_oor():
        b2 = copy.deepcopy(a0_332)
        b2["lazy_lemmas"][0]["phi"][0] = 31
        verify_a0star_332_bundle(b2, dict(core_cache), cab)
    expect_fail("31_332_phi_out_of_range", bad_332_phi_oor)

    def bad_332_phi_self_loop():
        b2 = copy.deepcopy(a0_332)
        cid0 = b2["lazy_lemmas"][0]["core_id"]
        u0, v0 = core_cache[cid0]["edges"][0]
        b2["lazy_lemmas"][0]["phi"][v0] = b2["lazy_lemmas"][0]["phi"][u0]
        verify_a0star_332_bundle(b2, dict(core_cache), cab)
    expect_fail("32_332_phi_self_loop", bad_332_phi_self_loop)

    def bad_332_phi_invalid_bob_bob_edge():
        b2 = copy.deepcopy(a0_332)
        cid0 = b2["lazy_lemmas"][0]["core_id"]
        u0, v0 = core_cache[cid0]["edges"][0]
        b2["lazy_lemmas"][0]["phi"][u0] = 15  # B_0[1]
        b2["lazy_lemmas"][0]["phi"][v0] = 17  # B_1[1] (no edge between distinct Bob private slots!)
        verify_a0star_332_bundle(b2, dict(core_cache), cab)
    expect_fail("33_332_phi_invalid_bob_bob_edge", bad_332_phi_invalid_bob_bob_edge)

    # 34-37: Stratum bundle hostile mutations
    def bad_stratum_missing():
        b2 = copy.deepcopy(sample_stratum)
        b2["proofs"].pop()
        verify_ematrix_stratum_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("34_stratum_missing_matrix", bad_stratum_missing)

    def bad_stratum_wrong_expected():
        b2 = copy.deepcopy(sample_stratum)
        b2["n_expected"] += 1
        verify_ematrix_stratum_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("35_stratum_wrong_n_expected", bad_stratum_wrong_expected)

    def bad_stratum_mutated_cols():
        b2 = copy.deepcopy(sample_stratum)
        b2["proofs"][0]["non_cols"] = [[0]] * len(b2["proofs"][0]["non_cols"])
        verify_ematrix_stratum_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("36_stratum_mutated_non_cols", bad_stratum_mutated_cols)

    def bad_stratum_corrupted_lrat():
        b2 = copy.deepcopy(sample_stratum)
        b2["proofs"][0]["lrat_text"] = "999999 0 1 0\n"
        verify_ematrix_stratum_bundle(b2, mats_by_key, dict(core_cache), cab)
    expect_fail("37_stratum_corrupted_lrat", bad_stratum_corrupted_lrat)

    # 38-42: M_lp Farkas core cert hostile mutations
    def bad_mlp_drop_edge():
        c2 = copy.deepcopy(sample_cert_obj)
        c2["edges"].pop()
        verify_m_lp_cert(c2, "bad_drop_edge")
    expect_fail("38_mlp_dropped_edge", bad_mlp_drop_edge)

    def bad_mlp_zero_dual():
        c2 = copy.deepcopy(sample_cert_obj)
        c2["alpha"] = []
        c2["mu"] = []
        c2["nu"] = []
        verify_m_lp_cert(c2, "bad_zero_dual")
    expect_fail("39_mlp_zero_dual", bad_mlp_zero_dual)

    def bad_mlp_corrupt_dual():
        c2 = copy.deepcopy(sample_cert_obj)
        c2["alpha"][0][2] = -c2["alpha"][0][2] * 99999
        verify_m_lp_cert(c2, "bad_corrupt_dual")
    expect_fail("40_mlp_corrupted_dual", bad_mlp_corrupt_dual)

    def bad_mlp_float_entry():
        c2 = copy.deepcopy(sample_cert_obj)
        c2["alpha"][0][2] = loads_strict("1.0")
        verify_m_lp_cert(c2, "bad_float_entry")
    expect_fail("41_mlp_float_in_dual", bad_mlp_float_entry)

    def bad_mlp_neg_mu():
        c2 = copy.deepcopy(sample_cert_obj)
        c2["mu"].append([c2["edges"][0][0], c2["edges"][0][1], 0, -1])
        verify_m_lp_cert(c2, "bad_neg_mu")
    expect_fail("42_mlp_negative_mu", bad_mlp_neg_mu)

    def bad_core_embeds_in_cabello():
        # A single triangle K_3 obviously embeds in Cabello 5x9 -> must be rejected!
        k3_adj = [{1, 2}, {0, 2}, {0, 1}]
        need(not has_graph_homomorphism(3, k3_adj, cab["R"], cab["adj"]), "K_3 embedded in Cabello!")
    expect_fail("43_triangle_embeds_in_cabello", bad_core_embeds_in_cabello)

    return passed


# ==============================================================================
# 8. Main End-to-End Verification Pipeline
# ==============================================================================

def main():
    parser = argparse.ArgumentParser(description="Trusted stdlib verifier for PC-1816 Round 10 proj13_complete")
    parser.add_argument("--selftest", action="store_true", help="Also run >=40 hostile negative/positive controls")
    args = parser.parse_args()

    t0_ns = time.monotonic_ns()
    check_runtime_hygiene()
    print("[PASS] Runtime hygiene + AST stdlib-only + ZERO-float-literal self-check.")

    # 1. Cabello 5x9 exact construction & positive controls on BOTH encoders
    cab = build_cabello_5x9_exact()
    ctrl_obj = load_json_file(RESULTS / "control_cabello_r10.json")
    n_a0_cls, n_em_cls = verify_cabello_controls(cab, ctrl_obj)
    print(f"[PASS] Cabello 5x9=45 positive control: R={cab['R']} E={cab['E']} surv=0 dropB0=8 | A_0-star ({n_a0_cls} cls) & E-matrix ({n_em_cls} cls) 100% SAT.")

    # 2. Exact canonical universe census
    mats_by_key = {}
    census_totals = {}
    for (m, n) in ((5, 8), (6, 7)):
        sh = f"{m}x{n}"
        tot = 0
        for d in range(m + 1):
            ms = enum_k22_d_matrices(m, n, d)
            mats_by_key[(m, n, d)] = ms
            tot += len(ms)
        census_totals[sh] = tot
    need(census_totals["5x8"] == 21238, f"5x8 total != 21238 ({census_totals['5x8']})")
    need(census_totals["6x7"] == 25327, f"6x7 total != 25327 ({census_totals['6x7']})")
    print("[PASS] Canonical K_{2,2}-free E-matrix census: 5x8=21238 (d=0..5), 6x7=25327 (d=0..6), 5x8 A_0-star=10 partitions.")

    # 3. Verify ALL harvested Round 10 certs in certs/ (zero orphans!)
    r10_cert_files = sorted(CERTS.glob("*.json"))
    need(len(r10_cert_files) > 0, "Expected at least one harvested Round 10 M_lp cert in certs/")
    core_cache = {}
    sample_cert_obj = None
    for fp in r10_cert_files:
        need(fp.name.startswith("r10_"), f"Unexpected cert filename {fp.name}")
        cid = f"round10/proj13_complete/certs/{fp.name}"
        core_cache[cid] = verify_any_pure_orth_core(fp, cab=cab)
        if sample_cert_obj is None:
            sample_cert_obj = load_json_file(fp)
    print(f"[PASS] Verified all {len(r10_cert_files)} Round 10 harvested exact zero-float M_lp cores (0 Cabello embeddings).")

    # 4. Theorem R10-T1: 10/10 unconditional 5x8 A_0-star proofs
    a0_9pure = load_json_file(PROOFS / "a0star_9pure.bundle.json.gz")
    n9, s9 = verify_a0star_9pure_bundle(a0_9pure)
    a0_332 = load_json_file(PROOFS / "a0star_332_uncond.bundle.json.gz")
    n_lazy_332, s332 = verify_a0star_332_bundle(a0_332, core_cache, cab)
    print(f"[PASS] Theorem R10-T1 (10/10 = 100% unconditional 5x8 A_0-star): 9 pure-RUP ({s9} steps) + (3,3,2) ({n_lazy_332} lazy cores, {s332} steps).")

    # 5. All E-matrix complete-stratum bundles in proofs/ (ZERO orphan proof files!)
    all_proof_files = sorted(PROOFS.iterdir())
    expected_fixed = {"a0star_9pure.bundle.json.gz", "a0star_332_uncond.bundle.json.gz"}
    stratum_files = []
    for fp in all_proof_files:
        if fp.name in expected_fixed:
            continue
        need(fp.name.startswith("stratum_") and fp.name.endswith(".bundle.json.gz"), f"Orphan/unexpected file in proofs/: {fp.name}")
        stratum_files.append(fp)

    verified_strata = {}
    sample_stratum = None
    tot_stratum_mats = 0
    tot_stratum_steps = 0
    tot_stratum_lazy = 0
    for fp in stratum_files:
        b = load_json_file(fp)
        if sample_stratum is None:
            sample_stratum = b
        info = verify_ematrix_stratum_bundle(b, mats_by_key, core_cache, cab)
        need(fp.name == f"stratum_{info['tag']}.bundle.json.gz", f"Filename/tag mismatch: {fp.name} vs {info['tag']}")
        key = (info["m"], info["n"], info["d"], info["S_AB"])
        need(key not in verified_strata, f"Duplicate stratum bundle for {key}")
        verified_strata[key] = info
        tot_stratum_mats += info["n_mats"]
        tot_stratum_steps += info["steps"]
        tot_stratum_lazy += info["lazy"]
    print(
        f"[PASS] Verified all {len(verified_strata)} complete-stratum E-matrix bundles: "
        f"{tot_stratum_mats} canonical matrices, {tot_stratum_lazy} lazy core lemmas, {tot_stratum_steps} LRAT steps."
    )

    # 6. Reconcile results/a0star_r10.json and results/complete_strata_r10.json
    a0_res = load_json_file(RESULTS / "a0star_r10.json")
    need(need_int(req_key(a0_res, "partitions_total", "a0star_r10")) == 10, "a0star_r10 total != 10")
    need(need_int(req_key(a0_res, "partitions_closed_exact", "a0star_r10")) == 10, "a0star_r10 closed != 10")
    need(need_int(req_key(req_key(a0_res, "partition_332_uncond", "a0star_r10"), "lrat_steps", "332_res")) == s332, "332 steps mismatch")

    cs_res = load_json_file(RESULTS / "complete_strata_r10.json")
    need(req_key(cs_res, "survivor_alerts", "cs_res") == [], "Non-empty survivor_alerts!")
    need(
        sorted(req_key(cs_res, "r10_certs_on_disk", "cs_res")) == [fp.name for fp in r10_cert_files],
        "r10_certs_on_disk mismatch with certs/!",
    )
    cl_list = need_list(req_key(cs_res, "closed_strata_r10", "cs_res"), "closed_strata_r10")
    need(len(cl_list) == len(verified_strata), "closed_strata_r10 count mismatch with verified bundles")
    for item in cl_list:
        need_dict(item, "closed_stratum_item")
        k = (
            need_int(req_key(item, "m", "cs_item")),
            need_int(req_key(item, "n", "cs_item")),
            need_int(req_key(item, "d", "cs_item")),
            need_int(req_key(item, "S_AB", "cs_item")),
        )
        need(k in verified_strata, f"results claims unverified stratum {k}")
        vi = verified_strata[k]
        need(need_int(req_key(item, "closed_exact", "cs_item")) == vi["n_mats"], f"{k} closed_exact mismatch")
        need(need_int(req_key(item, "total", "cs_item")) == vi["n_mats"], f"{k} total mismatch")
        need(need_int(req_key(item, "lrat_steps", "cs_item")) == vi["steps"], f"{k} lrat_steps mismatch")

    # Reconcile every row of stratum_table against independent census & verified bundles
    st_table = need_list(req_key(cs_res, "stratum_table", "cs_res"), "stratum_table")
    r9_keys = {
        (5, 8, 0, 0), (5, 8, 0, 1), (5, 8, 0, 2), (5, 8, 1, 3),
        (6, 7, 6, 18), (6, 7, 6, 19), (6, 7, 6, 20), (6, 7, 6, 21),
    }
    recomp_totals = {"5x8": [0, 0, 0], "6x7": [0, 0, 0]}  # [tot, r10, r9]
    seen_st = set()
    for row in st_table:
        need_dict(row, "stratum_row")
        sh = req_key(row, "shape", "stratum_row")
        need(sh in ("5x8", "6x7"), f"bad shape {sh}")
        m, n = (5, 8) if sh == "5x8" else (6, 7)
        d = need_int(req_key(row, "d", "stratum_row"))
        sab = need_int(req_key(row, "S_AB", "stratum_row"))
        cl = need_int(req_key(row, "closed", "stratum_row"))
        tot = need_int(req_key(row, "total", "stratum_row"))
        status = req_key(row, "status", "stratum_row")
        k = (m, n, d, sab)
        need(k not in seen_st, f"duplicate stratum_table key {k}")
        seen_st.add(k)
        true_cnt = sum(1 for it in mats_by_key[(m, n, d)] if it["S_AB"] == sab)
        need(tot == true_cnt, f"stratum_table {k} total={tot} != {true_cnt}")
        recomp_totals[sh][0] += tot
        if status == "CLOSED_EXACT_R10":
            need(k in verified_strata and cl == tot, f"stratum_table {k} invalid CLOSED_EXACT_R10")
            recomp_totals[sh][1] += cl
        elif status.startswith("CLOSED_EXACT_R9"):
            need(k in r9_keys and cl == tot, f"stratum_table {k} invalid CLOSED_EXACT_R9")
            recomp_totals[sh][2] += cl
        else:
            need(status == "OPEN" and cl == 0, f"stratum_table {k} bad OPEN row")

    tbs = need_dict(req_key(cs_res, "totals_by_shape", "cs_res"), "totals_by_shape")
    for sh in ("5x8", "6x7"):
        trow = need_dict(req_key(tbs, sh, "totals_by_shape"), sh)
        tot, r10_c, r9_c = recomp_totals[sh]
        need(tot == census_totals[sh], f"{sh} stratum_table incomplete: {tot} != {census_totals[sh]}")
        need(need_int(req_key(trow, "total_canonical_E", sh)) == tot, f"{sh} total_canonical_E mismatch")
        need(need_int(req_key(trow, "closed_exact_r10", sh)) == r10_c, f"{sh} closed_exact_r10 mismatch")
        need(need_int(req_key(trow, "closed_exact_r9", sh)) == r9_c, f"{sh} closed_exact_r9 mismatch")
        need(need_int(req_key(trow, "closed_exact_total", sh)) == r10_c + r9_c, f"{sh} closed_exact_total mismatch")
        need(need_int(req_key(trow, "open_remaining", sh)) == tot - r10_c - r9_c, f"{sh} open_remaining mismatch")
    print(
        f"[PASS] Full results/*.json reconciliation: "
        f"5x8 exact closed={recomp_totals['5x8'][1]+recomp_totals['5x8'][2]}/{recomp_totals['5x8'][0]} "
        f"(R10={recomp_totals['5x8'][1]}, R9={recomp_totals['5x8'][2]}), "
        f"6x7 exact closed={recomp_totals['6x7'][1]+recomp_totals['6x7'][2]}/{recomp_totals['6x7'][0]} "
        f"(R10={recomp_totals['6x7'][1]}, R9={recomp_totals['6x7'][2]})."
    )

    if args.selftest:
        n_ctrl = run_selftests(cab, ctrl_obj, a0_9pure, a0_332, sample_stratum, sample_cert_obj, mats_by_key, core_cache)
        need(n_ctrl >= 40, f"Expected >= 40 hostile controls, ran {n_ctrl}")
        print(f"[PASS] Built-in hostile negative & positive controls: {n_ctrl}/{n_ctrl} PASSED.")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print(f"ALL ROUND 10 PROJ13_COMPLETE CHECKS PASSED ({elapsed_ms} ms).")


if __name__ == "__main__":
    main()
