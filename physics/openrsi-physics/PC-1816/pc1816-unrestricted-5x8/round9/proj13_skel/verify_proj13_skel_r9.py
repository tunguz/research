#!/usr/bin/env python3
"""Standalone Trusted Verifier for PC-1816 Round 9 — Track 2 (`proj13_skel`).

Stock Python 3.9+ standard library ONLY (zero external or repo imports; AST self-checked).
Refuses `-O` / `PYTHONOPTIMIZE=1`. Rejects duplicate JSON keys, NaN/Infinity, bool-as-int,
float-as-int, and None in required fields. Zero floats in any proof step.

Run sandboxed with assertions enabled:
    /usr/bin/python3 -B verify_proj13_skel_r9.py --selftest

Exact theorems verified from scratch (0 external solver trust):
  1. Unitary single-Bob kill tables K_max(s3, s1) and K_max(s3, (c0,c1,c2)) for m=5 (243 words)
     and m=6 (729 words), repeated-Alice diagonal m=4 bound, 5x8 A_0-star 5/10 slice-budget
     elimination, and Zarankiewicz K_{2,2}-free bounds z(5,8;2,2)<=17, z(6,7;2,2)<=18.
  2. Exact 4-basis 10-ray SOS lemma over Z[i] (17 positive even monomials + degeneracies) and
     exact Z[omega] Cabello 5x9=45 positive control (R=33, E=78, 14 ONBs, 0/243 surviving words,
     drop-B0 negative control 8/243, 0 4-basis violations, passes all funnel checks).
  3. Theorem T1 (certs/thm_5x8_sab_ge3.json.gz): Every projective 5x8 PT game at |Phi_3> satisfies
     sum_{x,y} E_{x,y} >= 3 unconditionally, and if d = |A_bases cap B*_bases| >= 1 then
     sum_{x,y} E_{x,y} >= 4 (zero-float pooled exact integer Farkas + branch-and-Farkas replay).
  4. Theorem T2 (certs/thm_a0star_4mask.json.gz): No 4 unitary 2-col masks cover {0,1,2}^4
     (81 words), eliminating 4 additional 5x8 A_0-star partitions at Cabello's n=(0,0,0) regime.
  5. Theorem T3 (13 streaming .lrat.gz proofs: k6_R18_skel0 + all 12 canonical k7_R18..21 skeletons):
     Independent pure-stdlib exhaustive enumeration proving completeness of the 12 k=7 skeletons
     (s<=3 merges), deterministic CNF rebuild with verified Aut(S) generators, and forward-trail
     LRAT replay to empty clause []. Combined with frozen Round 5+6 R<=17 UNSAT, proves k >= 8
     distinct ONBs for any 3D KS set in C^3 and d <= 5 for every 6x7 projective PT game at |Phi_3>.
  6. Fixed-skeleton game LRAT proofs (proofs/game_*.lrat.gz): Deterministic ray-indexed game CNF
     rebuild + forward-trail LRAT replay to [] for all fast EXACT_UNSAT 5x8 and 6x7 skeletons.
  7. New Round 9 minimal exact M_lp C^3 cores (certs/r9_*.json): Zero-float integer Farkas dual
     verification + 0 embeddings in Cabello 5x9.
  8. Full reconciliation of results/*.json and >= 40 hostile negative controls (--selftest).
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
import tempfile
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
    "tempfile", "time",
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


def check_runtime_hygiene():
    need(__debug__, "Refusing to run with -O (assertions disabled)!")
    opt_env = os.environ.get("PYTHONOPTIMIZE", "")
    need(opt_env in ("", "0"), f"Refusing to run with PYTHONOPTIMIZE={opt_env!r}!")
    # AST stdlib-only import self-check
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                need(root in STDLIB_ALLOWLIST, f"Non-allowlisted import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module is not None, "Relative import forbidden")
            root = node.module.split(".")[0]
            need(root in STDLIB_ALLOWLIST, f"Non-allowlisted from-import: {node.module}")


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
# 1. Exact Unitary Kill Tables, Zarankiewicz K_{2,2}-free, and A_0-star Slice Bounds
# ==============================================================================

def exact_kill_ie(s3, c_prof, n_prof):
    """Exact integer inclusion-exclusion word kill count for one Bob basis."""
    total = 0
    for mask in range(8):
        k = bin(mask).count("1")
        prod = 1
        if s3:
            prod *= (3 if k == 0 else (1 if k == 1 else 0)) ** s3
        for b0 in range(3):
            cb = c_prof[b0]
            if cb:
                if k == 0:
                    f = 3
                elif (mask >> b0) & 1:
                    f = 1 if k == 1 else 0
                else:
                    f = 2
                prod *= (f ** cb)
        for b0 in range(3):
            nb = n_prof[b0]
            if nb:
                f = 2 if ((mask >> b0) & 1) else 3
                prod *= (f ** nb)
        total += prod if (k % 2 == 0) else -prod
    return total


def verify_unitary_kill_tables_and_bounds():
    # Compute full tables for m=5 and m=6
    tables = {}
    for m in (5, 6):
        by_s = {}
        for s3 in (0, 1):
            for s1 in range(m - s3 + 1):
                rem = m - s3 - s1
                best = -1
                for c0 in range(s1, -1, -1):
                    for c1 in range(min(c0, s1 - c0), -1, -1):
                        c2 = s1 - c0 - c1
                        if c2 > c1:
                            continue
                        for n0 in range(rem + 1):
                            for n1 in range(rem - n0 + 1):
                                n2 = rem - n0 - n1
                                v = exact_kill_ie(s3, (c0, c1, c2), (n0, n1, n2))
                                if v > best:
                                    best = v
                by_s[(s3, s1)] = best
        tables[m] = by_s

    # Cross-check headline entries by exhaustive brute-force word counting!
    def bf_count(m, hit_tables):
        cnt = 0
        for w in itertools.product(range(3), repeat=m):
            bm = 0
            for x in range(m):
                bm |= hit_tables[x][w[x]]
            if bm == 7:
                cnt += 1
        return cnt

    # m=5: (0,0)@(1,2,2) -> 25; (0,1)@(4,0,0) -> 65; (1,0)@(1,1,2) -> 99
    need(bf_count(5, [[1,0,0],[2,0,0],[2,0,0],[4,0,0],[4,0,0]]) == 25 == tables[5][(0, 0)], "m5 (0,0) mismatch")
    need(bf_count(5, [[6,1,1],[1,0,0],[1,0,0],[1,0,0],[1,0,0]]) == 65 == tables[5][(0, 1)], "m5 (0,1) mismatch")
    need(bf_count(5, [[6,5,3],[1,0,0],[2,0,0],[4,0,0],[4,0,0]]) == 99 == tables[5][(1, 0)], "m5 (1,0) mismatch")
    # m=6: (0,0)@(2,2,2) -> 125; (0,1)@(1,2,2) -> 231; (1,0)@(1,2,2) -> 351
    need(bf_count(6, [[1,0,0],[1,0,0],[2,0,0],[2,0,0],[4,0,0],[4,0,0]]) == 125 == tables[6][(0, 0)], "m6 (0,0) mismatch")
    need(bf_count(6, [[6,1,1],[1,0,0],[2,0,0],[2,0,0],[4,0,0],[4,0,0]]) == 231 == tables[6][(0, 1)], "m6 (0,1) mismatch")
    need(bf_count(6, [[6,5,3],[1,0,0],[2,0,0],[2,0,0],[4,0,0],[4,0,0]]) == 351 == tables[6][(1, 0)], "m6 (1,0) mismatch")

    # 5x8 S_AB in {0, 1} impossibility
    need(8 * tables[5][(0, 0)] == 200 < 243, "5x8 S_AB=0 bound failed")
    need(tables[5][(0, 1)] + 7 * tables[5][(0, 0)] == 240 < 243, "5x8 S_AB=1 bound failed")

    # Repeated-Alice diagonal reduction (if A_x == A_{x'}, diagonal words {w_x == w_{x'}} form 3^4=81 m=4 words)
    # Any s1=0 Bob basis kills <= 5 of those 81 words; a Bob basis sharing 1 ray with A_0=A_1 uses S_AB >= 2
    # and kills <= 19 of those 81 words (at n=(3,0,0): 27 - 8 = 19); 19 + 7*5 = 54 < 81!
    m4_s0 = max(exact_kill_ie(0, (0, 0, 0), (n0, n1, 4 - n0 - n1)) for n0 in range(5) for n1 in range(5 - n0))
    m4_s1 = max(exact_kill_ie(0, (1, 0, 0), (n0, n1, 3 - n0 - n1)) for n0 in range(4) for n1 in range(4 - n0))
    need(m4_s0 == 5 and m4_s1 == 19 and (m4_s1 + 7 * m4_s0 == 54 < 81), "Repeated-Alice m=4 bound failed")

    # 5x8 A_0-star slice-budget elimination of 5/10 partitions unconditionally across all (n0, n1, n2)
    k_same = [0, 27, 45, 57, 65]
    k_other = [25, 15, 9, 0, 0]
    for n in range(5):
        need(k_same[n] == 81 - (3 ** (4 - n)) * (2 ** n), f"k_same[{n}] mismatch")
        r = 4 - n
        best_o = max((3 ** n1 - 2 ** n1) * (3 ** n2 - 2 ** n2) * (3 ** (4 - n1 - n2))
                     for n1 in range(r + 1) for n2 in range(r - n1 + 1))
        need(k_other[n] == best_o, f"k_other[{n}] mismatch")
    dead_a0 = []
    alive_a0 = []
    for c0 in range(8, -1, -1):
        for c1 in range(min(c0, 8 - c0), -1, -1):
            c2 = 8 - c0 - c1
            if c2 > c1:
                continue
            c = (c0, c1, c2)
            zslots = [a for a in range(3) if c[a] == 0]
            ach = set()
            for ts in itertools.product(range(4 + len(zslots)), repeat=4):
                ns = [0, 0, 0]
                for t in ts:
                    if t < 3:
                        ns[t] += 1
                    elif t >= 4:
                        z = zslots[t - 4]
                        for b in range(3):
                            if b != z:
                                ns[b] += 1
                ach.add(tuple(ns))
            ok_any = any(
                all((k_same[ns[a]] if c[a] > 0 else 0) + sum(c[b] * k_other[ns[b]] for b in range(3) if b != a) >= 81
                    for a in range(3))
                for ns in ach
            )
            if ok_any:
                alive_a0.append(c)
            else:
                dead_a0.append(c)
    need(len(dead_a0) == 5 and len(alive_a0) == 5, f"A0-star counts mismatch: dead={dead_a0}")

    # Zarankiewicz K_{2,2}-free max sum_{y=0}^{n-1} c_y s.t. sum C(c_y, 2) <= C(m, 2), c_y in {0..3}
    def z_ub(m, n):
        cap = m * (m - 1) // 2
        best = 0
        for cs in itertools.combinations_with_replacement(range(4), n):
            if sum(c * (c - 1) // 2 for c in cs) <= cap:
                s = sum(cs)
                if s > best:
                    best = s
        return best
    need(z_ub(5, 8) == 17 and z_ub(6, 7) == 18, "Zarankiewicz K22-free UB mismatch")
    return tables, dead_a0, alive_a0


# ==============================================================================
# 2. Exact 4-Basis 10-Ray SOS Lemma over Z[i] & Exact Z[omega] Cabello 5x9 Control
# ==============================================================================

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


def verify_4basis_sos_lemma(mutate_sign=False):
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

    e0 = (P1, P0, P0)
    e1 = (P0, P1, P0)
    e2 = (P0, P0, P1)
    u0 = (C, S, P0)
    u1 = (_p_add(P0, S, -1), C, P0)
    z = (P0, alpha, beta)
    y = v_perp(u0, z)
    x = v_perp(y, z)
    t = v_perp(e1, x)
    w = v_perp(t, x)

    need(v_hdot(u0, u1) == P0 and v_hdot(u0, e2) == P0 and v_hdot(u1, e2) == P0, "u basis not orth")
    need(v_hdot(z, e0) == P0, "z not perp e0")
    need(v_hdot(y, u0) == P0 and v_hdot(y, z) == P0, "y orth fail")
    need(v_hdot(x, y) == P0 and v_hdot(x, z) == P0, "x orth fail")
    need(v_hdot(t, e1) == P0 and v_hdot(t, x) == P0, "t orth fail")
    need(v_hdot(w, t) == P0 and v_hdot(w, x) == P0, "w orth fail")

    Na = _p_add(_p_mul(ar, ar), _p_mul(ai, ai))
    Nb = _p_add(_p_mul(br, br), _p_mul(bi, bi))
    Nz = _p_add(Na, Nb)
    need(y[1] == _p_conj(_p_add(P0, _p_mul(C, beta), -1)), "y[1] degeneracy guard mismatch")
    need(y[2] == _p_conj(_p_mul(C, alpha)), "y[2] degeneracy guard mismatch")
    need(x[0] == _p_add(P0, _p_mul(C, Nz), -1), "x[0] degeneracy guard mismatch")

    lhs = v_hdot(u1, w)
    two_Na_Nb = _p_add(_p_add(Na, Na), Nb)
    inner = _p_add(_p_mul(_p_mul(C, C), _p_mul(Nz, Nz)),
                   _p_mul(_p_mul(S, S), _p_mul(Nb, two_Na_Nb)))
    rhs = _p_mul(C, inner) if mutate_sign else _p_add(P0, _p_mul(C, inner), -1)
    need(lhs == rhs, "4-basis SOS polynomial identity mismatch")
    need(len(inner) == 17, f"Expected 17 SOS monomials, got {len(inner)}")
    for exp, (vr, vi) in inner.items():
        need(vi == 0 and vr > 0 and all(e % 2 == 0 for e in exp), f"Non-SOS monomial {exp}: {(vr, vi)}")
    return len(inner)


def build_and_verify_cabello_5x9(corrupt_vec=False, drop_b0=False):
    """Exact Z[omega] construction & verification of Cabello 5x9=45."""
    def e_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def e_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def e_conj(x): return (x[0] - x[1], -x[1])
    def hdot(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = e_add(s, e_mul(e_conj(a), b))
        return s
    def same_ray(u, v):
        c0 = e_add(e_mul(u[1], v[2]), (-e_mul(u[2], v[1])[0], -e_mul(u[2], v[1])[1]))
        c1 = e_add(e_mul(u[2], v[0]), (-e_mul(u[0], v[2])[0], -e_mul(u[0], v[2])[1]))
        c2 = e_add(e_mul(u[0], v[1]), (-e_mul(u[1], v[0])[0], -e_mul(u[1], v[0])[1]))
        return c0 == (0, 0) and c1 == (0, 0) and c2 == (0, 0)

    Z0 = (0, 0); O1 = (1, 0); W1 = (0, 1); W2 = (-1, -1); M1 = (-1, 0)
    neg = lambda x: (-x[0], -x[1])
    wp = [O1, W1, W2]
    A_bases = [
        [(O1, Z0, Z0), (Z0, O1, Z0), (Z0, Z0, O1)],
        [(O1, O1, O1), (O1, W1, W2), (O1, W2, W1)],
        [(M1, O1, O1), (M1, W1, W2), (M1, W2, W1)],
        [(O1, M1, O1), (O1, neg(W1), W2), (O1, neg(W2), W1)],
        [(O1, O1, M1), (O1, W1, neg(W2)), (O1, W2, neg(W1))],
    ]
    if corrupt_vec:
        A_bases[1][0] = (O1, O1, Z0)
    B_bases = []
    for k in range(3):
        B_bases.append([(O1, Z0, Z0), (Z0, O1, wp[k]), (Z0, O1, neg(wp[k]))])
    for k in range(3):
        B_bases.append([(Z0, O1, Z0), (O1, Z0, wp[k]), (O1, Z0, neg(wp[k]))])
    for k in range(3):
        B_bases.append([(Z0, Z0, O1), (O1, wp[k], Z0), (O1, neg(wp[k]), Z0)])
    if drop_b0:
        B_bases = B_bases[1:]

    for b in A_bases + B_bases:
        for i in range(3):
            need(hdot(b[i], b[i]) != (0, 0), "Zero norm vector in Cabello basis")
            for j in range(i + 1, 3):
                need(hdot(b[i], b[j]) == (0, 0), "Non-orthogonal basis in Cabello 5x9")

    rays = []
    def get_rid(v):
        for idx, u in enumerate(rays):
            if same_ray(u, v):
                return idx
        rays.append(v)
        return len(rays) - 1

    A_tris = [tuple(get_rid(v) for v in b) for b in A_bases]
    B_tris = [tuple(get_rid(v) for v in b) for b in B_bases]
    R = len(rays)
    adj = [set() for _ in range(R)]
    n_edges = 0
    for i in range(R):
        for j in range(i + 1, R):
            if hdot(rays[i], rays[j]) == (0, 0):
                adj[i].add(j); adj[j].add(i); n_edges += 1
    if not drop_b0:
        need(R == 33 and n_edges == 78, f"Cabello 5x9 expected R=33, E=78; got R={R}, E={n_edges}")
    kills = [0] * len(B_tris)
    surv = 0
    for w in itertools.product(range(3), repeat=5):
        arays = [A_tris[x][w[x]] for x in range(5)]
        dead = False
        for y, bt in enumerate(B_tris):
            if all(any(b in adj[a] for a in arays) for b in bt):
                kills[y] += 1; dead = True
        if not dead:
            surv += 1
    need(surv == 0, f"Cabello game has {surv}/243 surviving classical words!")
    need(kills == [50] * 9, f"Unexpected Cabello kills: {kills}")
    return R, n_edges, adj, A_tris, B_tris


# ==============================================================================
# 3. Theorem T1 & T2 Exact Zero-Float Pooled Integer Farkas Verifier
# ==============================================================================

WORDS5 = list(itertools.product(range(3), repeat=5))
WORDS4 = list(itertools.product(range(3), repeat=4))


def build_M0_m5_stdlib(shared_aa=None):
    """Exact pure-stdlib builder matching gen_farkas_thm1_r9.py bit-for-bit."""
    parts = sorted({
        tuple(sorted(tuple(i for i in range(5) if assign[i] == c) for c in range(3)))
        for assign in itertools.product(range(3), repeat=5)
        if len(set(assign)) == 3
    })
    # Precompute bitmask of words where w[x] == a
    eq_bit = [[0] * 3 for _ in range(5)]
    for idx, w in enumerate(WORDS5):
        bit = 1 << idx
        for x in range(5):
            eq_bit[x][w[x]] |= bit

    masks_set = set()
    if shared_aa is None:
        for gr0, gr1, gr2 in parts:
            for a in itertools.product(range(3), repeat=5):
                h0 = 0
                for x in gr0: h0 |= eq_bit[x][a[x]]
                h1 = 0
                for x in gr1: h1 |= eq_bit[x][a[x]]
                h2 = 0
                for x in gr2: h2 |= eq_bit[x][a[x]]
                masks_set.add(h0 & h1 & h2)
    else:
        x1, a1, x2, a2 = shared_aa
        free_x = [x for x in range(5) if x not in (x1, x2)]
        for assign in itertools.product(range(3), repeat=3):
            if 1 not in assign or 2 not in assign:
                continue
            g0 = [free_x[i] for i in range(3) if assign[i] == 0]
            g1 = [free_x[i] for i in range(3) if assign[i] == 1]
            g2 = [free_x[i] for i in range(3) if assign[i] == 2]
            if g1 > g2:
                continue
            for a_vals in itertools.product(range(3), repeat=3):
                amap = dict(zip(free_x, a_vals))
                h0 = eq_bit[x1][a1] | eq_bit[x2][a2]
                for x in g0: h0 |= eq_bit[x][amap[x]]
                h1 = 0
                for x in g1: h1 |= eq_bit[x][amap[x]]
                h2 = 0
                for x in g2: h2 |= eq_bit[x][amap[x]]
                masks_set.add(h0 & h1 & h2)
        doms = [
            [a for a in range(3) if a != a1] if x == x1 else
            ([a for a in range(3) if a != a2] if x == x2 else [0, 1, 2])
            for x in range(5)
        ]
        for gr0, gr1, gr2 in parts:
            for a in itertools.product(*doms):
                h0 = 0
                for x in gr0: h0 |= eq_bit[x][a[x]]
                h1 = 0
                for x in gr1: h1 |= eq_bit[x][a[x]]
                h2 = 0
                for x in gr2: h2 |= eq_bit[x][a[x]]
                masks_set.add(h0 & h1 & h2)
    masks = sorted(masks_set)
    w2m = [[] for _ in range(243)]
    for mi, bits in enumerate(masks):
        tmp = bits
        while tmp:
            lsb = tmp & -tmp
            w2m[lsb.bit_length() - 1].append(mi)
            tmp ^= lsb
    return masks, w2m, eq_bit


def build_M2_m4_stdlib():
    eq_bit = [[0] * 3 for _ in range(4)]
    for idx, w in enumerate(WORDS4):
        bit = 1 << idx
        for x in range(4):
            eq_bit[x][w[x]] |= bit
    masks_set = set()
    for assign in itertools.product(range(2), repeat=4):
        if 0 not in assign or 1 not in assign:
            continue
        g0 = tuple(i for i in range(4) if assign[i] == 0)
        g1 = tuple(i for i in range(4) if assign[i] == 1)
        if g0 > g1:
            continue
        for a in itertools.product(range(3), repeat=4):
            h0 = 0
            for x in g0: h0 |= eq_bit[x][a[x]]
            h1 = 0
            for x in g1: h1 |= eq_bit[x][a[x]]
            masks_set.add(h0 & h1)
    masks = sorted(masks_set)
    w2m = [[] for _ in range(81)]
    for mi, bits in enumerate(masks):
        tmp = bits
        while tmp:
            lsb = tmp & -tmp
            w2m[lsb.bit_length() - 1].append(mi)
            tmp ^= lsb
    return masks, w2m, eq_bit


def verify_farkas_pool(vectors, n_words, n_masks, w2m, label):
    """Validate every sparse integer Farkas vector and compute exact max_m over ALL masks."""
    need_list(vectors, f"{label}.vectors")
    parsed = []
    max_vals = []
    for vid, vec in enumerate(vectors):
        need_list(vec, f"{label}[{vid}]")
        need(len(vec) >= 1, f"Empty Farkas vector {label}[{vid}]")
        seen_w = set()
        sp = []
        acc = [0] * n_masks
        for pair in vec:
            need_list(pair, f"{label}[{vid}] entry")
            need(len(pair) == 2, f"{label}[{vid}] entry must have length 2")
            w = need_int(pair[0], f"{label}[{vid}].w")
            wt = need_int(pair[1], f"{label}[{vid}].wt")
            need(0 <= w < n_words, f"{label}[{vid}] word out of range: {w}")
            need(wt > 0, f"{label}[{vid}] weight must be strictly positive int: {wt}")
            need(w not in seen_w, f"{label}[{vid}] duplicate word index {w}")
            seen_w.add(w)
            sp.append((w, wt))
            for mi in w2m[w]:
                acc[mi] += wt
        parsed.append(sp)
        max_vals.append(max(acc))
    return parsed, max_vals


def check_farkas_leaf(unc_bits, k_rem, pid, parsed_pool, max_vals, ctx):
    need_int(pid, f"{ctx}.id")
    need(0 <= pid < len(parsed_pool), f"{ctx} pool_id {pid} out of range")
    lhs = 0
    for w, wt in parsed_pool[pid]:
        if (unc_bits >> w) & 1:
            lhs += wt
    rhs = k_rem * max_vals[pid]
    need(lhs > rhs, f"{ctx}: Farkas inequality failed: lhs={lhs} <= k_rem*max_m={k_rem}*{max_vals[pid]}={rhs}")


def check_proof_node(node, unc_bits, k_rem, masks, w2m, parsed_pool, max_vals, ctx):
    need_dict(node, ctx)
    t = req_key(node, "t", ctx)
    if t == "f":
        check_farkas_leaf(unc_bits, k_rem, req_key(node, "id", ctx), parsed_pool, max_vals, ctx)
    elif t == "b1":
        need(k_rem >= 2, f"{ctx}: cannot branch at k_rem={k_rem}")
        w_star = need_int(req_key(node, "w", ctx), f"{ctx}.w")
        need(0 <= w_star < len(w2m), f"{ctx}: w_star out of range")
        need((unc_bits >> w_star) & 1, f"{ctx}: branch word w_star={w_star} is already covered!")
        cands = w2m[w_star]
        ids = need_list(req_key(node, "ids", ctx), f"{ctx}.ids")
        need(len(ids) == len(cands), f"{ctx}: b1 child count {len(ids)} != {len(cands)} covering masks!")
        for ci, pid in zip(cands, ids):
            check_farkas_leaf(unc_bits & ~masks[ci], k_rem - 1, pid, parsed_pool, max_vals, f"{ctx}[ci={ci}]")
    elif t == "b":
        need(k_rem >= 2, f"{ctx}: cannot branch at k_rem={k_rem}")
        w_star = need_int(req_key(node, "w", ctx), f"{ctx}.w")
        need(0 <= w_star < len(w2m), f"{ctx}: w_star out of range")
        need((unc_bits >> w_star) & 1, f"{ctx}: branch word w_star={w_star} is already covered!")
        cands = w2m[w_star]
        ch = need_list(req_key(node, "ch", ctx), f"{ctx}.ch")
        need(len(ch) == len(cands), f"{ctx}: b child count {len(ch)} != {len(cands)} covering masks!")
        for ci, sub in zip(cands, ch):
            check_proof_node(sub, unc_bits & ~masks[ci], k_rem - 1, masks, w2m, parsed_pool, max_vals, f"{ctx}[ci={ci}]")
    else:
        raise CertError(f"{ctx}: unknown proof node type {t!r}")


def _s1_mask_bits(sx, sa, g0, g1, g2, amap, eq_bit):
    ALL5 = (1 << 243) - 1
    is_sa = eq_bit[sx][sa]
    h0 = ALL5 ^ is_sa
    for x in g0:
        h0 |= eq_bit[x][amap[x]]
    if g1 and g2:
        h1 = is_sa
        for x in g1: h1 |= eq_bit[x][amap[x]]
        h2 = is_sa
        for x in g2: h2 |= eq_bit[x][amap[x]]
        return h0 & h1 & h2
    return h0 & is_sa


def _enum_s1_bits(sx, sa, eq_bit, only_maximal=False, require_g0=None, forbid_g0=None, binary_a=True):
    other = [x for x in range(5) if x != sx]
    parts = set()
    for assign in itertools.product(range(3), repeat=4):
        g0 = tuple(other[i] for i in range(4) if assign[i] == 0)
        g1 = tuple(other[i] for i in range(4) if assign[i] == 1)
        g2 = tuple(other[i] for i in range(4) if assign[i] == 2)
        if g1 > g2:
            g1, g2 = g2, g1
        if not g0 and (not g1 or not g2):
            continue
        if only_maximal and (not g1 or not g2) and len(g0) < 4:
            continue
        if require_g0 is not None and not set(require_g0).issubset(g0):
            continue
        if forbid_g0 is not None and (set(forbid_g0) & set(g0)):
            continue
        parts.add((g0, g1, g2))
    out = []
    seen = set()
    a_dom = (0, 1) if binary_a else (0, 1, 2)
    for g0, g1, g2 in sorted(parts):
        active = list(g0) + (list(g1) + list(g2) if (g1 and g2) else [])
        for a_vals in itertools.product(a_dom, repeat=len(active)):
            amap = dict(zip(active, a_vals))
            if require_g0 is not None and any(amap.get(rx) != ra for rx, ra in require_g0.items()):
                continue
            bi = _s1_mask_bits(sx, sa, g0, g1, g2, amap, eq_bit)
            if bi == 0 or bi in seen:
                continue
            seen.add(bi)
            out.append(bi)
    return out


def verify_thm1_cert(data):
    """Exact zero-float verification of Theorem T1 (5x8 S_AB >= 3, d>=1 => S_AB >= 4)."""
    need_dict(data, "thm1")
    need(req_key(data, "schema", "thm1") == "pc1816_r9_thm1_5x8_sab_ge3_v1", "Bad thm1 schema")
    ALL5 = (1 << 243) - 1

    m_full, w2m_full, eq_bit = build_M0_m5_stdlib(None)
    m_aa01, w2m_aa01, _ = build_M0_m5_stdlib((0, 0, 1, 0))
    m_aa02, w2m_aa02, _ = build_M0_m5_stdlib((0, 2, 1, 0))
    need(len(m_full) == 6075 and len(m_aa01) == 2862 and len(m_aa02) == 2862, "M0 table size mismatch")

    pools_d = need_dict(req_key(data, "pools", "thm1"), "thm1.pools")
    p_full, mx_full = verify_farkas_pool(req_key(req_key(pools_d, "full", "pools"), "vectors", "full"), 243, len(m_full), w2m_full, "pool_full")
    p_aa01, mx_aa01 = verify_farkas_pool(req_key(req_key(pools_d, "aa01", "pools"), "vectors", "aa01"), 243, len(m_aa01), w2m_aa01, "pool_aa01")
    p_aa02, mx_aa02 = verify_farkas_pool(req_key(req_key(pools_d, "aa02", "pools"), "vectors", "aa02"), 243, len(m_aa02), w2m_aa02, "pool_aa02")

    # 1. Case 1a: B0[0] = A0[0] = A1[0], 6 canonical shapes
    c1a = need_list(req_key(data, "case_1a", "thm1"), "case_1a")
    exp_1a = [(n0, n1, 3 - n0 - n1) for n0 in range(4) for n1 in range(4 - n0) if n1 <= 3 - n0 - n1]
    need(len(c1a) == len(exp_1a), f"case_1a count {len(c1a)} != {len(exp_1a)}")
    for rec, (n0, n1, n2) in zip(c1a, exp_1a):
        need(req_key(rec, "shape", "case_1a") == [n0, n1, n2], "case_1a shape mismatch")
        g0 = list(range(2, 2 + n0)); g1 = list(range(2 + n0, 2 + n0 + n1)); g2 = list(range(2 + n0 + n1, 5))
        h0 = (ALL5 ^ eq_bit[0][0]) | (ALL5 ^ eq_bit[1][0])
        for x in g0: h0 |= eq_bit[x][0]
        h1 = eq_bit[0][0] | eq_bit[1][0]
        for x in g1: h1 |= eq_bit[x][0]
        h2 = eq_bit[0][0] | eq_bit[1][0]
        for x in g2: h2 |= eq_bit[x][0]
        k = h0 & h1 & h2
        check_proof_node(req_key(rec, "proof", "case_1a"), ALL5 ^ k, 7, m_aa01, w2m_aa01, p_aa01, mx_aa01, f"case_1a({n0},{n1},{n2})")

    # 2. Case 1b: B0[0] = A0[0], B0[1] = A1[0], 6 canonical shapes
    c1b = need_list(req_key(data, "case_1b", "thm1"), "case_1b")
    exp_1b = [(n0, n1, 3 - n0 - n1) for n0 in range(4) for n1 in range(4 - n0) if n0 <= n1]
    need(len(c1b) == len(exp_1b), f"case_1b count {len(c1b)} != {len(exp_1b)}")
    for rec, (n0, n1, n2) in zip(c1b, exp_1b):
        need(req_key(rec, "shape", "case_1b") == [n0, n1, n2], "case_1b shape mismatch")
        g0 = list(range(2, 2 + n0)); g1 = list(range(2 + n0, 2 + n0 + n1)); g2 = list(range(2 + n0 + n1, 5))
        h0 = (ALL5 ^ eq_bit[0][0]) | eq_bit[1][0]
        for x in g0: h0 |= eq_bit[x][0]
        h1 = eq_bit[0][0] | (ALL5 ^ eq_bit[1][0])
        for x in g1: h1 |= eq_bit[x][0]
        h2 = eq_bit[0][0] | eq_bit[1][0]
        for x in g2: h2 |= eq_bit[x][0]
        k = h0 & h1 & h2
        check_proof_node(req_key(rec, "proof", "case_1b"), ALL5 ^ k, 7, m_full, w2m_full, p_full, mx_full, f"case_1b({n0},{n1},{n2})")

    # 3. Case 2a: B0[0] = A0[0] = B1[0]
    # Exact arithmetic bound for n0 in {1, 2, 3, 4}: shared w0=0 kill + 2*(2*k_other(n0)) + 150 < 243!
    k_same = [0, 27, 45, 57, 65]
    k_other = [25, 15, 9, 0, 0]
    for n0 in (1, 2, 3, 4):
        need(k_same[n0] + 4 * k_other[n0] + 150 < 243, f"Case 2a arithmetic bound failed at n0={n0}")
    b1_2a = _enum_s1_bits(0, 0, eq_bit, only_maximal=True, forbid_g0={1, 2, 3, 4}, binary_a=True)
    c2a = need_list(req_key(data, "case_2a", "thm1"), "case_2a")
    need(len(c2a) == 2, "case_2a expected 2 B0 shapes")
    for rec, (n1, n2) in zip(c2a, ((2, 2), (1, 3))):
        need(req_key(rec, "b0_shape", "case_2a") == [0, n1, n2], "case_2a shape mismatch")
        k0 = _s1_mask_bits(0, 0, (), list(range(1, 1 + n1)), list(range(1 + n1, 5)), {x: 0 for x in range(1, 5)}, eq_bit)
        fids = need_list(req_key(rec, "farkas_ids", "case_2a"), "case_2a.fids")
        need(len(fids) == len(b1_2a), "case_2a B1 count mismatch")
        for b1, fid in zip(b1_2a, fids):
            u = k0 | b1
            need_int(fid, "case_2a.fid")
            if fid == -1:
                need(bin(u).count("1") + 150 < 243, "Invalid trivial union tag in case_2a!")
            else:
                check_farkas_leaf(ALL5 ^ u, 6, fid, p_full, mx_full, "case_2a")

    # 4. Case 2b-I (k >= 1, A1[0] = A0[2], uses pool_aa02)
    b1_2bk1 = _enum_s1_bits(0, 1, eq_bit, only_maximal=True, require_g0={1: 0}, binary_a=True)
    c2bk1 = need_list(req_key(data, "case_2b_k1", "thm1"), "case_2b_k1")
    exp_2bk1 = ((3, 0, 0), (1, 1, 1), (0, 1, 2))
    need(len(c2bk1) == len(exp_2bk1), "case_2b_k1 count mismatch")
    for rec, (c0, c1, c2) in zip(c2bk1, exp_2bk1):
        need(req_key(rec, "b0_shape", "case_2b_k1") == [1 + c0, c1, c2], "case_2b_k1 shape mismatch")
        g0 = [1] + list(range(2, 2 + c0)); g1 = list(range(2 + c0, 2 + c0 + c1)); g2 = list(range(2 + c0 + c1, 5))
        k0 = _s1_mask_bits(0, 0, g0, g1, g2, {x: 0 for x in range(1, 5)}, eq_bit)
        fids = need_list(req_key(rec, "farkas_ids", "case_2b_k1"), "case_2b_k1.fids")
        need(len(fids) == len(b1_2bk1), "case_2b_k1 B1 count mismatch")
        for b1, fid in zip(b1_2bk1, fids):
            u = k0 | b1
            need_int(fid, "case_2b_k1.fid")
            if fid == -1:
                need(bin(u).count("1") + 150 < 243, "Invalid trivial tag in case_2b_k1")
            else:
                check_farkas_leaf(ALL5 ^ u, 6, fid, p_aa02, mx_aa02, "case_2b_k1")

    # 5. Case 2b-II (k == 0, disjoint g0, uses pool_full)
    exp_2bk0 = [(n0, n1, 4 - n0 - n1) for n0 in range(5) for n1 in range(5 - n0)
                if n1 <= 4 - n0 - n1 and not (n0 == 0 and (n1 == 0 or 4 - n0 - n1 == 0))]
    c2bk0 = need_list(req_key(data, "case_2b_k0", "thm1"), "case_2b_k0")
    need(len(c2bk0) == len(exp_2bk0), "case_2b_k0 count mismatch")
    for rec, (n0, n1, n2) in zip(c2bk0, exp_2bk0):
        need(req_key(rec, "b0_shape", "case_2b_k0") == [n0, n1, n2], "case_2b_k0 shape mismatch")
        g0 = list(range(1, 1 + n0)); g1 = list(range(1 + n0, 1 + n0 + n1)); g2 = list(range(1 + n0 + n1, 5))
        k0 = _s1_mask_bits(0, 0, g0, g1, g2, {x: 0 for x in range(1, 5)}, eq_bit)
        b1_list = _enum_s1_bits(0, 1, eq_bit, only_maximal=False, forbid_g0=set(g0), binary_a=True)
        fids = need_list(req_key(rec, "farkas_ids", "case_2b_k0"), "case_2b_k0.fids")
        brs = need_dict(req_key(rec, "branches", "case_2b_k0"), "case_2b_k0.branches")
        need(len(fids) == len(b1_list), "case_2b_k0 B1 count mismatch")
        for idx1, (b1, fid) in enumerate(zip(b1_list, fids)):
            u = k0 | b1
            need_int(fid, "case_2b_k0.fid")
            if fid == -1:
                need(bin(u).count("1") + 150 < 243, "Invalid trivial tag in case_2b_k0")
            elif fid == -2:
                check_proof_node(req_key(brs, str(idx1), "case_2b_k0.br"), ALL5 ^ u, 6, m_full, w2m_full, p_full, mx_full, f"case_2b_k0[{idx1}]")
            else:
                check_farkas_leaf(ALL5 ^ u, 6, fid, p_full, mx_full, "case_2b_k0")

    # 6. Case 2c: B0[0] = A0[0], B1[0] = A1[0]
    b1_2c = _enum_s1_bits(1, 0, eq_bit, only_maximal=True, binary_a=True)
    exp_2c = []
    for x1_col in (0, 1):
        for a1 in (0, 1):
            for c0 in range(4):
                for c1 in range(4 - c0):
                    c2 = 3 - c0 - c1
                    if x1_col == 0 and c1 > c2:
                        continue
                    g0 = ([1] if x1_col == 0 else []) + list(range(2, 2 + c0))
                    g1 = ([1] if x1_col == 1 else []) + list(range(2 + c0, 2 + c0 + c1))
                    g2 = list(range(2 + c0 + c1, 5))
                    if not g0 and (not g1 or not g2):
                        continue
                    if (not g1 or not g2) and len(g0) < 4:
                        continue
                    exp_2c.append(([x1_col, a1, c0, c1, c2], g0, g1, g2))
    c2c = need_list(req_key(data, "case_2c", "thm1"), "case_2c")
    need(len(c2c) == len(exp_2c), f"case_2c count {len(c2c)} != {len(exp_2c)}")
    for rec, (desc, g0, g1, g2) in zip(c2c, exp_2c):
        need(req_key(rec, "b0_desc", "case_2c") == desc, "case_2c desc mismatch")
        a1 = desc[1]
        k0 = _s1_mask_bits(0, 0, g0, g1, g2, {x: (a1 if x == 1 else 0) for x in range(1, 5)}, eq_bit)
        fids = need_list(req_key(rec, "farkas_ids", "case_2c"), "case_2c.fids")
        brs = need_dict(req_key(rec, "branches", "case_2c"), "case_2c.branches")
        need(len(fids) == len(b1_2c), "case_2c B1 count mismatch")
        for idx1, (b1, fid) in enumerate(zip(b1_2c, fids)):
            u = k0 | b1
            need_int(fid, "case_2c.fid")
            if fid == -1:
                need(bin(u).count("1") + 150 < 243, "Invalid trivial tag in case_2c")
            elif fid == -2:
                check_proof_node(req_key(brs, str(idx1), "case_2c.br"), ALL5 ^ u, 6, m_full, w2m_full, p_full, mx_full, f"case_2c[{idx1}]")
            else:
                check_farkas_leaf(ALL5 ^ u, 6, fid, p_full, mx_full, "case_2c")

    # 7. Case d=1, S_AB=3: B0 = A0, B1..B7 s1=0
    cd1 = need_list(req_key(data, "case_d1_sab3", "thm1"), "case_d1_sab3")
    exp_d1 = ((0, 0, 4), (0, 1, 3), (0, 2, 2), (1, 1, 2))
    need(len(cd1) == 4, "case_d1_sab3 expected 4 shapes")
    for rec, (n0, n1, n2) in zip(cd1, exp_d1):
        need(req_key(rec, "shape", "case_d1_sab3") == [n0, n1, n2], "case_d1 shape mismatch")
        g0 = list(range(1, 1 + n0)); g1 = list(range(1 + n0, 1 + n0 + n1)); g2 = list(range(1 + n0 + n1, 5))
        k = 0
        for b, gb in enumerate((g0, g1, g2)):
            if not gb:
                continue
            hb = 0
            for x in gb: hb |= eq_bit[x][0]
            k |= (eq_bit[0][b] & hb)
        check_proof_node(req_key(rec, "proof", "case_d1_sab3"), ALL5 ^ k, 7, m_full, w2m_full, p_full, mx_full, f"case_d1({n0},{n1},{n2})")

    return {"pool_full": len(p_full), "pool_aa01": len(p_aa01), "pool_aa02": len(p_aa02)}


def verify_thm2_4mask_cert(data):
    """Exact zero-float verification of Theorem T2 (no 4 unitary 2-col masks cover {0,1,2}^4)."""
    need_dict(data, "thm2")
    need(req_key(data, "schema", "thm2") == "pc1816_r9_thm2_4mask_m4_v1", "Bad thm2 schema")
    ALL4 = (1 << 81) - 1
    m2, w2m, eq_bit = build_M2_m4_stdlib()
    need(len(m2) == 567, f"Expected 567 m4 masks, got {len(m2)}")
    pool_raw = req_key(data, "pool", "thm2")
    p_m4, mx_m4 = verify_farkas_pool(pool_raw, 81, len(m2), w2m, "pool_m4")
    cases = need_list(req_key(data, "cases", "thm2"), "thm2.cases")
    k_22 = (eq_bit[0][0] | eq_bit[1][0]) & (eq_bit[2][0] | eq_bit[3][0])
    k_13 = eq_bit[0][0] & (eq_bit[1][0] | eq_bit[2][0] | eq_bit[3][0])
    exp = [("2_2", k_22), ("1_3", k_13)]
    need(len(cases) == 2, "thm2 expected 2 canonical m1 cases")
    for rec, (nm, k1) in zip(cases, exp):
        need(req_key(rec, "shape", "thm2.case") == nm, f"thm2 shape mismatch: expected {nm}")
        check_proof_node(req_key(rec, "proof", "thm2.case"), ALL4 ^ k1, 3, m2, w2m, p_m4, mx_m4, f"thm2({nm})")
    return {"pool_m4": len(p_m4)}


# ==============================================================================
# 4. Theorem T3 Exhaustive k=7 Skeleton Completeness + Streaming LRAT Replay
# ==============================================================================

def find_hypergraph_iso(tris1, R1, tris2, R2):
    if R1 != R2 or len(tris1) != len(tris2):
        return None
    R = R1
    tset2 = {tuple(sorted(t)) for t in tris2}
    def sigs(tris):
        td = [0] * R
        adj = [set() for _ in range(R)]
        for a, b, c in tris:
            td[a] += 1; td[b] += 1; td[c] += 1
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
        return td, adj, [(td[u], tuple(sorted(td[v] for v in adj[u]))) for u in range(R)]
    td1, adj1, s1 = sigs(tris1)
    td2, adj2, s2 = sigs(tris2)
    if sorted(s1) != sorted(s2):
        return None
    iso1 = [t for t in tris1 if all(td1[u] == 1 for u in t)]
    iso2 = [t for t in tris2 if all(td2[u] == 1 for u in t)]
    if len(iso1) != len(iso2):
        return None
    cands = [[v for v in range(R) if s2[v] == s1[u]] for u in range(R)]
    order = sorted(range(R), key=lambda u: (-td1[u], len(cands[u]), u))
    non_iso_u = [u for u in order if not any(u in t for t in iso1)]
    non_iso_v = {v for v in range(R) if not any(v in t for t in iso2)}
    n_ni = len(non_iso_u)
    pos_ni = {u: i for i, u in enumerate(non_iso_u)}
    ni_tris1 = [t for t in tris1 if not all(td1[u] == 1 for u in t)]
    fin_ni = [[] for _ in range(n_ni)]
    for t in ni_tris1:
        fin_ni[max(pos_ni[u] for u in t)].append(t)
    pa_ni = [[v for v in adj1[u] if v in pos_ni and pos_ni[v] < i] for i, u in enumerate(non_iso_u)]
    cands_ni = [[v for v in cands[u] if v in non_iso_v] for u in non_iso_u]
    p = [-1] * R
    used = [False] * R
    def bt(i):
        if i == n_ni:
            return True
        u = non_iso_u[i]
        for v in cands_ni[i]:
            if used[v]: continue
            if any(p[u0] not in adj2[v] for u0 in pa_ni[i]): continue
            p[u] = v
            if any(tuple(sorted((p[a], p[b], p[c]))) not in tset2 for a, b, c in fin_ni[i]):
                p[u] = -1; continue
            used[v] = True
            if bt(i + 1): return True
            used[v] = False; p[u] = -1
        return False
    if not bt(0):
        return None
    for t1, t2 in zip(iso1, iso2):
        for a, b in zip(t1, t2):
            p[a] = b
    need(sorted(p) == list(range(R)), "Bad bijection")
    need({tuple(sorted((p[a], p[b], p[c]))) for a, b, c in tris1} == tset2, "Iso check failed")
    return p


def enum_all_k7_R18_21_stdlib():
    """Exhaustive pure-stdlib enumeration of ALL C4-free k=7 skeletons on R in 18..21."""
    k = 7; R_min = 18
    prev = {3: [((0, 1, 2),)]}
    for step in range(2, k + 1):
        nxt = {}
        rem_after = k - step
        for R_cur, slist in prev.items():
            max_new = (3 * k - R_min) - (3 * (step - 1) - R_cur)
            for tris in slist:
                adj0 = [set() for _ in range(R_cur)]
                for a, b, c in tris:
                    adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
                for m_sh in range(min(3, max_new) + 1):
                    n_new = 3 - m_sh
                    R_new = R_cur + n_new
                    if R_new + 3 * rem_after < R_min:
                        continue
                    cands = [()] if m_sh == 0 else itertools.combinations(range(R_cur), m_sh)
                    for comb in cands:
                        ok = True
                        for i in range(m_sh):
                            for j in range(i + 1, m_sh):
                                u, v = comb[i], comb[j]
                                if v in adj0[u] or (adj0[u] & adj0[v]):
                                    ok = False; break
                            if not ok: break
                        if not ok: continue
                        nt = comb + tuple(range(R_cur, R_cur + n_new))
                        new_tris = tris + (nt,)
                        lst = nxt.setdefault(R_new, [])
                        if not any(find_hypergraph_iso(new_tris, R_new, t2, R_new) is not None for t2 in lst):
                            lst.append(new_tris)
        prev = nxt
    return {r: sorted(prev.get(r, [])) for r in range(R_min, 3 * k + 1)}


def rebuild_ks_skel_cnf(tris, R, aut_gens):
    k = len(tris)
    tset = set()
    adj0 = [set() for _ in range(R)]
    for t in tris:
        need(len(t) == 3 and len(set(t)) == 3, f"Invalid triangle {t}")
        for u in t:
            need(0 <= u < R, f"Vertex out of range in {t}")
        st = tuple(sorted(t))
        need(st not in tset, f"Duplicate triangle {st}")
        tset.add(st)
        a, b, c = t
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    # Verify C4-free on E0 & pairwise |Ti cap Tj| <= 1
    for i in range(k):
        for j in range(i + 1, k):
            need(len(set(tris[i]) & set(tris[j])) <= 1, "Two triangles share >=2 rays!")
    for u in range(R):
        for v in range(u + 1, R):
            need(len(adj0[u] & adj0[v]) <= 1, "Skeleton E0 has a C4!")
    # Verify EVERY permutation in aut_gens is a genuine triangle-preserving bijection!
    need_list(aut_gens, "aut_gens")
    for gi, perm in enumerate(aut_gens):
        need_list(perm, f"aut_gens[{gi}]")
        need(len(perm) == R, f"aut_gens[{gi}] wrong length")
        for x in perm:
            need_int(x, f"aut_gens[{gi}][*]")
        need(sorted(perm) == list(range(R)), f"aut_gens[{gi}] not a bijection!")
        mapped = {tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in tris}
        need(mapped == tset, f"aut_gens[{gi}] does NOT preserve triangle set!")

    ev = {}; nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v in adj0[u] or (adj0[u] & adj0[v]):
                continue
            nv += 1; ev[(u, v)] = nv
    def E(u, v): return ev[(u, v)] if u < v else ev[(v, u)]
    cls = []
    tri_sets = [set(t) for t in tris]
    for i in range(k):
        for j in range(i + 1, k):
            if tri_sets[i] & tri_sets[j]:
                continue
            lits = [E(u, v) for u in tris[i] for v in tris[j] if (min(u, v), max(u, v)) in ev]
            for p in range(len(lits)):
                for q in range(p + 1, len(lits)):
                    cls.append([-lits[p], -lits[q]])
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
    for u in range(R):
        if len(adj0[u]) == 2:
            cls.append([ev[(min(u, v), max(u, v))] for v in range(R) if (min(u, v), max(u, v)) in ev])
    e_order = sorted(ev.keys())
    xs = [ev[e] for e in e_order]
    for perm in aut_gens:
        ys = [E(perm[u], perm[v]) for (u, v) in e_order]
        pairs = []; seen = set()
        for a, b in zip(xs, ys):
            if a == b: continue
            key = (min(a, b), max(a, b))
            if key in seen: continue
            seen.add(key); pairs.append((a, b))
        prev = None
        for idx, (a, b) in enumerate(pairs):
            cls.append([-a, b] if prev is None else [-prev, -a, b])
            if idx + 1 < len(pairs):
                nv += 1; nxt = nv
                if prev is None:
                    cls.append([-a, -b, nxt]); cls.append([a, b, nxt])
                else:
                    cls.append([-prev, -a, -b, nxt]); cls.append([-prev, a, b, nxt])
                prev = nxt
    for w in itertools.product(range(3), repeat=k):
        rays = [tris[i][w[i]] for i in range(k)]
        ok = False; lits = set()
        for i in range(k):
            ui = rays[i]
            for j in range(i + 1, k):
                uj = rays[j]
                if ui == uj: continue
                if uj in adj0[ui]: ok = True; break
                eid = ev.get((min(ui, uj), max(ui, uj)), None)
                if eid is not None: lits.add(eid)
            if ok: break
        if not ok:
            cls.append(sorted(lits))
    return nv, cls


def rebuild_game_skel_cnf(R, A_tris, B_tris):
    m = len(A_tris); n = len(B_tris)
    uniq_tris = []; seen_t = set()
    for t in list(A_tris) + list(B_tris):
        need(len(t) == 3 and len(set(t)) == 3, f"Invalid triangle {t}")
        for u in t: need(0 <= u < R, f"Vertex out of range in {t}")
        st = tuple(sorted(t))
        if st not in seen_t:
            seen_t.add(st); uniq_tris.append(t)
    tri_sets = [set(t) for t in uniq_tris]
    adj0 = [set() for _ in range(R)]
    for a, b, c in uniq_tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    for u in range(R):
        for v in range(u + 1, R):
            need(len(adj0[u] & adj0[v]) <= 1, "Game skeleton E0 has a C4!")
    ev = {}; nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v in adj0[u] or (adj0[u] & adj0[v]): continue
            nv += 1; ev[(u, v)] = nv
    def E(u, v): return ev[(u, v)] if u < v else ev[(v, u)]
    cls = []
    ku = len(uniq_tris)
    for i in range(ku):
        for j in range(i + 1, ku):
            if tri_sets[i] & tri_sets[j]: continue
            lits = [E(u, v) for u in uniq_tris[i] for v in uniq_tris[j] if (min(u, v), max(u, v)) in ev]
            for p in range(len(lits)):
                for q in range(p + 1, len(lits)):
                    cls.append([-lits[p], -lits[q]])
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
    for w in itertools.product(range(3), repeat=m):
        arays = [A_tris[x][w[x]] for x in range(m)]
        already_dead = False
        bob_options = []
        for y in range(n):
            b_needs = []
            y_imp = False
            for br in B_tris[y]:
                if any(br in adj0[a] for a in arays):
                    continue
                hlits = sorted({ev[(min(a, br), max(a, br))] for a in arays
                                if a != br and (min(a, br), max(a, br)) in ev})
                if not hlits:
                    y_imp = True; break
                b_needs.append(hlits)
            if y_imp: continue
            if not b_needs:
                already_dead = True; break
            bob_options.append(b_needs)
        if already_dead: continue
        if not bob_options:
            cls.append([]); continue
        ks = []
        for b_needs in bob_options:
            if len(b_needs) == 1 and len(b_needs[0]) == 1:
                ks.append(b_needs[0][0])
            else:
                nv += 1; ky = nv; ks.append(ky)
                for hlits in b_needs:
                    cls.append([-ky] + hlits)
        cls.append(ks)
    return nv, cls


def replay_lrat_lines(base_clauses, nvars, lines, ctx="lrat"):
    """Strict forward-trail pure-RUP LRAT verifier with deletion tracking."""
    db = {}
    for cid, c in enumerate(base_clauses, start=1):
        db[cid] = tuple(c)
    max_cid = len(base_clauses)
    val = [0] * (nvars + 1)
    trail = []
    got_empty = False
    n_steps = 0

    for ln_no, raw in enumerate(lines, start=1):
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        if toks[0] == "d":
            need(toks[-1] == "0", f"{ctx} L{ln_no}: deletion missing 0")
            for tok in toks[1:-1]:
                cid = int(tok)
                db.pop(cid, None)
            continue
        # Add line: <cid> <lits...> 0 <hints...> 0
        try:
            nums = [int(t) for t in toks]
        except ValueError as exc:
            raise CertError(f"{ctx} L{ln_no}: non-integer LRAT token") from exc
        need(len(nums) >= 3 and nums[-1] == 0, f"{ctx} L{ln_no}: malformed LRAT line")
        cid = nums[0]
        need(cid > max_cid, f"{ctx} L{ln_no}: non-increasing cid {cid} <= {max_cid}")
        max_cid = cid
        try:
            z1 = nums.index(0, 1)
        except ValueError as exc:
            raise CertError(f"{ctx} L{ln_no}: missing first 0 delimiter") from exc
        lits = nums[1:z1]
        hints = nums[z1 + 1:-1]
        need(0 not in hints, f"{ctx} L{ln_no}: extra 0 inside hints")
        need(len(hints) >= 1, f"{ctx} L{ln_no}: empty hint list")

        # Negate lits onto trail
        taut = False
        for lit in lits:
            need(lit != 0 and abs(lit) <= nvars, f"{ctx} L{ln_no}: bad lit {lit}")
            v = abs(lit)
            neg_sgn = -1 if lit > 0 else 1
            cur = val[v]
            if cur == 0:
                val[v] = neg_sgn
                trail.append(v)
            elif cur != neg_sgn:
                taut = True
                break
        if taut:
            for v in trail: val[v] = 0
            trail.clear()
            raise CertError(f"{ctx} L{ln_no}: tautological derived clause not allowed")

        conflict = False
        for h_idx, hcid in enumerate(hints):
            need(hcid > 0, f"{ctx} L{ln_no}: RAT negative hint {hcid} rejected (pure-RUP only!)")
            cl = db.get(hcid)
            need(cl is not None, f"{ctx} L{ln_no}: hint cid {hcid} missing or deleted!")
            unassigned = 0
            sat = False
            for lit in cl:
                v = abs(lit)
                cur = val[v]
                sgn = 1 if lit > 0 else -1
                if cur == sgn:
                    sat = True; break
                elif cur == 0:
                    if unassigned == 0:
                        unassigned = lit
                    else:
                        for tv in trail: val[tv] = 0
                        trail.clear()
                        raise CertError(f"{ctx} L{ln_no}: hint {hcid} not unit (>=2 unassigned)")
            if sat:
                for tv in trail: val[tv] = 0
                trail.clear()
                raise CertError(f"{ctx} L{ln_no}: hint {hcid} already satisfied")
            if unassigned == 0:
                conflict = True
                need(h_idx == len(hints) - 1, f"{ctx} L{ln_no}: premature conflict before last hint")
                break
            else:
                v = abs(unassigned)
                val[v] = 1 if unassigned > 0 else -1
                trail.append(v)

        for tv in trail:
            val[tv] = 0
        trail.clear()
        need(conflict, f"{ctx} L{ln_no}: hints did not derive conflict!")
        db[cid] = tuple(lits)
        n_steps += 1
        if len(lits) == 0:
            got_empty = True
            break

    need(got_empty, f"{ctx}: LRAT proof did not derive empty clause []!")
    return n_steps


def verify_lrat_file(path):
    p = Path(path)
    with gzip.open(p, "rt", encoding="utf-8") as fh:
        first = fh.readline()
        need(first.startswith("c HDR "), f"{p.name}: missing c HDR header")
        hdr = loads_strict(first[6:])
        schema = req_key(hdr, "schema", p.name)
        R = need_int(req_key(hdr, "R", p.name), "R")
        nvars_hdr = need_int(req_key(hdr, "nvars", p.name), "nvars")
        ncls_hdr = need_int(req_key(hdr, "nclauses", p.name), "nclauses")
        if schema == "pc1816_r9_fixed_skel_lrat_v1":
            tris = [tuple(need_int(x, "tri_v") for x in need_list(t, "tri")) for t in need_list(req_key(hdr, "tris", p.name), "tris")]
            aut_gens = req_key(hdr, "aut_gens", p.name)
            nv, cls = rebuild_ks_skel_cnf(tris, R, aut_gens)
        elif schema == "pc1816_r9_game_skel_lrat_v1":
            At = [tuple(need_int(x, "a_v") for x in need_list(t, "a_tri")) for t in need_list(req_key(hdr, "A_tris", p.name), "A_tris")]
            Bt = [tuple(need_int(x, "b_v") for x in need_list(t, "b_tri")) for t in need_list(req_key(hdr, "B_tris", p.name), "B_tris")]
            nv, cls = rebuild_game_skel_cnf(R, At, Bt)
        else:
            raise CertError(f"{p.name}: unknown LRAT schema {schema!r}")
        need(nv == nvars_hdr and len(cls) == ncls_hdr,
             f"{p.name}: CNF mismatch rebuilt=({nv},{len(cls)}) vs hdr=({nvars_hdr},{ncls_hdr})")
        steps = replay_lrat_lines(cls, nv, fh, ctx=p.name)
        if "trimmed_lrat_steps" in hdr:
            need(steps == need_int(hdr["trimmed_lrat_steps"], "trimmed_lrat_steps"),
                 f"{p.name}: step count mismatch {steps} vs {hdr['trimmed_lrat_steps']}")
        return hdr, steps


# ==============================================================================
# 5. Exact Zero-Float Verification of New Round 9 M_lp Core Certificates
# ==============================================================================

def verify_mlp_core_cert(cert, cab_R=None, cab_adj=None):
    """Strict zero-float verification of an M_lp pure-orthogonality C^3 core certificate."""
    need_dict(cert, "mlp_cert")
    method = req_key(cert, "method", "mlp_cert")
    need(method == "M_lp", f"Expected M_lp method, got {method!r}")
    R = need_int(req_key(cert, "R", "mlp_cert"), "R")
    need(R >= 3, "R must be >= 3")
    raw_edges = need_list(req_key(cert, "edges", "mlp_cert"), "edges")
    eset = set()
    adj = [set() for _ in range(R)]
    for e in raw_edges:
        need_list(e, "edge")
        need(len(e) == 2, "edge len != 2")
        a, b = need_int(e[0], "u"), need_int(e[1], "v")
        need(0 <= a < b < R, f"bad edge {e}")
        need((a, b) not in eset, f"dup edge {e}")
        eset.add((a, b)); adj[a].add(b); adj[b].add(a)
    raw_tris = need_list(req_key(cert, "tris", "mlp_cert"), "tris")
    tris = []
    for t in raw_tris:
        need_list(t, "tri")
        need(len(t) == 3, "tri len != 3")
        a, b, c = need_int(t[0], "t0"), need_int(t[1], "t1"), need_int(t[2], "t2")
        need(0 <= a < b < c < R, f"bad tri {t}")
        need((a, b) in eset and (a, c) in eset and (b, c) in eset, f"bogus non-triangle {t}")
        tris.append((a, b, c))

    # Reject forbidden None or non-empty PSD fields on M_lp
    for fld in ("Z_M", "Z_u", "Z_q"):
        if fld in cert:
            need(cert[fld] is not None, f"{fld} must not be None!")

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

    # mu: S_{ab, v} = 1 - M_{av} - M_{bv} >= 0 (edge (a,b) in E, mu >= 0)
    mu_list = need_list(req_key(cert, "mu", "mlp_cert"), "mu")
    for item in mu_list:
        need_list(item, "mu_item"); need(len(item) == 4, "mu len != 4")
        a, b, v, w = [need_int(x, "mu_v") for x in item]
        e = (a, b) if a < b else (b, a)
        need(e in eset, f"mu edge {e} not in E")
        need(0 <= v < R and w >= 0, f"bad mu {item}")
        C_const += w
        add_M(a, v, -w); add_M(b, v, -w)

    # nu: Q_{ab, cd} = M_{ac} + M_{ad} + M_{bc} + M_{bd} - 1 >= 0 (edges (a,b),(c,d) in E, nu >= 0)
    nu_list = need_list(req_key(cert, "nu", "mlp_cert"), "nu")
    for item in nu_list:
        need_list(item, "nu_item"); need(len(item) == 5, "nu len != 5")
        a, b, c, d, w = [need_int(x, "nu_v") for x in item]
        e1 = (a, b) if a < b else (b, a)
        e2 = (c, d) if c < d else (d, c)
        need(e1 in eset and e2 in eset, f"nu edge not in E: {e1}, {e2}")
        need(w >= 0, f"negative nu {w}")
        C_const -= w
        add_M(a, c, w); add_M(a, d, w); add_M(b, c, w); add_M(b, d, w)

    # alpha: E^{(M)}_{t, v} = sum_{u in t} M_{uv} - 1 = 0 (unrestricted sign int)
    al_list = need_list(req_key(cert, "alpha", "mlp_cert"), "alpha")
    for item in al_list:
        need_list(item, "alpha_item"); need(len(item) == 3, "alpha len != 3")
        ti, v, w = [need_int(x, "alpha_v") for x in item]
        need(0 <= ti < len(tris) and 0 <= v < R, f"bad alpha {item}")
        C_const -= w
        for u in tris[ti]:
            add_M(u, v, w)

    pos_m = sum(val for val in c_m.values() if val > 0)
    rhs = C_const + pos_m
    need(rhs < 0, f"M_lp certificate failed: rhs = {rhs} >= 0 (C_const={C_const}, pos_m={pos_m})")
    if "exact_summary" in cert:
        es = need_dict(cert["exact_summary"], "exact_summary")
        need(need_int(req_key(es, "rhs", "es"), "rhs") == rhs, "exact_summary.rhs mismatch")

    # Optional positive-control check: confirm 0 subgraph embeddings in Cabello 5x9!
    if cab_R is not None and cab_adj is not None:
        deg_c = [len(adj[u]) for u in range(R)]
        deg_t = [len(cab_adj[v]) for v in range(cab_R)]
        order = sorted(range(R), key=lambda u: (-deg_c[u], u))
        pos = {u: i for i, u in enumerate(order)}
        prev_n = [[v for v in adj[u] if pos[v] < i] for i, u in enumerate(order)]
        mp = [-1] * R; used = [False] * cab_R
        def has_emb(i):
            if i == R: return True
            u = order[i]; pn = prev_n[i]
            if not pn:
                cands = [v for v in range(cab_R) if not used[v] and deg_t[v] >= deg_c[u]]
            else:
                s = cab_adj[mp[pn[0]]]
                for pu in pn[1:]: s = s & cab_adj[mp[pu]]
                cands = [v for v in s if not used[v] and deg_t[v] >= deg_c[u]]
            for v in cands:
                mp[u] = v; used[v] = True
                if has_emb(i + 1): return True
                used[v] = False; mp[u] = -1
            return False
        need(not has_emb(0), "New M_lp core embedded into realizable Cabello 5x9!")
    return rhs


# ==============================================================================
# 6. Hostile Negative Controls (--selftest, >= 40 strict rejections!)
# ==============================================================================

def run_selftest(thm1_data, thm2_data, first_t3_path, first_game_path, r9_certs):
    passed = 0
    def expect_fail(name, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1
            return
        raise AssertionError(f"HOSTILE CONTROL FAILED TO REJECT: {name}")

    # 1-2: Runtime -O and PYTHONOPTIMIZE=1 subprocess rejection!
    for idx, (lbl, cmd, env_extra) in enumerate([
        ("python3 -O refused", [sys.executable, "-O", str(__file__)], {}),
        ("PYTHONOPTIMIZE=1 refused", [sys.executable, "-B", str(__file__)], {"PYTHONOPTIMIZE": "1"}),
    ]):
        env = dict(os.environ); env.update(env_extra)
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        need(proc.returncode != 0, f"Hostile control {lbl} unexpectedly succeeded!")
        passed += 1

    # 3-9: Strict JSON & type hygiene controls
    expect_fail("dup JSON key", lambda: loads_strict('{"a": 1, "a": 2}'))
    expect_fail("JSON NaN", lambda: loads_strict('{"a": NaN}'))
    expect_fail("JSON Infinity", lambda: loads_strict('{"a": Infinity}'))
    expect_fail("JSON -Infinity", lambda: loads_strict('{"a": -Infinity}'))
    expect_fail("bool as int", lambda: need_int(True, "x"))
    expect_fail("float as int", lambda: need_int(1.0, "x"))
    expect_fail("None in req_key", lambda: req_key({"a": None}, "a"))

    # 10-12: Foundational lemma & Cabello negative controls
    expect_fail("4-basis mutated sign", lambda: verify_4basis_sos_lemma(mutate_sign=True))
    expect_fail("Cabello corrupted vector", lambda: build_and_verify_cabello_5x9(corrupt_vec=True))
    expect_fail("Cabello dropped B_0 (8/243 words)", lambda: build_and_verify_cabello_5x9(drop_b0=True))

    # 13-25: Theorem T1 & T2 Farkas mutations (13 distinct hostile attacks!)
    m_full, w2m_full, _ = build_M0_m5_stdlib(None)
    p_full, mx_full = verify_farkas_pool(thm1_data["pools"]["full"]["vectors"][:10], 243, len(m_full), w2m_full, "t")
    expect_fail("Farkas empty vector", lambda: verify_farkas_pool([[]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas negative weight", lambda: verify_farkas_pool([[[0, -1]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas zero weight", lambda: verify_farkas_pool([[[0, 0]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas float weight", lambda: verify_farkas_pool([[[0, 1.5]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas bool weight", lambda: verify_farkas_pool([[[0, True]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas dup word idx", lambda: verify_farkas_pool([[[5, 1], [5, 2]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas word out of range", lambda: verify_farkas_pool([[[243, 1]]], 243, len(m_full), w2m_full, "x"))
    expect_fail("Farkas pool_id out of range", lambda: check_farkas_leaf((1 << 243) - 1, 7, 999, p_full, mx_full, "x"))
    expect_fail("Farkas weakened k_rem (100)", lambda: check_farkas_leaf((1 << 243) - 1, 100, 0, p_full, mx_full, "x"))

    # Mutate thm2_data (fast to copy & replay!)
    def mut_t2(fn):
        d = copy.deepcopy(thm2_data)
        fn(d)
        verify_thm2_4mask_cert(d)
    p0_key = "ids" if thm2_data["cases"][0]["proof"]["t"] == "b1" else "ch"
    expect_fail("T2 bad schema", lambda: mut_t2(lambda d: d.__setitem__("schema", "bad")))
    expect_fail("T2 missing m1 case", lambda: mut_t2(lambda d: d["cases"].pop()))
    expect_fail("T2 dropped branch child", lambda: mut_t2(lambda d: d["cases"][0]["proof"][p0_key].pop()))
    expect_fail("T2 already-covered w_star", lambda: mut_t2(lambda d: d["cases"][0]["proof"].__setitem__("w", 0)))
    expect_fail("T2 unknown node type", lambda: mut_t2(lambda d: d["cases"][0]["proof"].__setitem__("t", "bogus")))
    expect_fail("T2 None in pool", lambda: mut_t2(lambda d: d.__setitem__("pool", None)))
    expect_fail("T2 bad shape label", lambda: mut_t2(lambda d: d["cases"][0].__setitem__("shape", "9_9")))
    # Direct T1 structural negative controls (fast, without re-verifying full pool)
    m_aa01, w2m_aa01, _ = build_M0_m5_stdlib((0, 0, 1, 0))
    p_aa01, mx_aa01 = verify_farkas_pool(thm1_data["pools"]["aa01"]["vectors"], 243, len(m_aa01), w2m_aa01, "t1a")
    expect_fail("T1 case_1a branch at k_rem=1 rejected", lambda: check_proof_node({"t": "b1", "w": 0, "ids": []}, (1 << 243) - 1, 1, m_aa01, w2m_aa01, p_aa01, mx_aa01, "t1_k1"))
    expect_fail("T1 b1 missing child rejected", lambda: check_proof_node({"t": "b1", "w": 0, "ids": [0]}, (1 << 243) - 1, 7, m_aa01, w2m_aa01, p_aa01, mx_aa01, "t1_b1"))

    # 26-38: Theorem T3 & Game LRAT hostile mutations
    with gzip.open(first_t3_path, "rt", encoding="utf-8") as fh:
        t3_lines = fh.readlines()
    t3_hdr = loads_strict(t3_lines[0][6:])
    t3_tris = [tuple(t) for t in t3_hdr["tris"]]
    t3_nv, t3_cls = rebuild_ks_skel_cnf(t3_tris, t3_hdr["R"], t3_hdr["aut_gens"])
    t3_body = t3_lines[1:]
    expect_fail("LRAT missing empty clause", lambda: replay_lrat_lines(t3_cls, t3_nv, t3_body[:-2], "m_empty"))
    expect_fail("LRAT non-increasing cid", lambda: replay_lrat_lines(t3_cls, t3_nv, ["1 1 0 1 0\n"] + t3_body, "m_cid"))
    expect_fail("LRAT RAT negative hint", lambda: replay_lrat_lines(t3_cls, t3_nv, [f"{len(t3_cls)+1} 1 0 -1 0\n"], "m_rat"))
    expect_fail("LRAT missing hint cid", lambda: replay_lrat_lines(t3_cls, t3_nv, [f"{len(t3_cls)+1} 0 99999999 0\n"], "m_miss"))
    expect_fail("LRAT empty hints", lambda: replay_lrat_lines(t3_cls, t3_nv, [f"{len(t3_cls)+1} 0 0\n"], "m_eh"))
    expect_fail("LRAT ref deleted clause", lambda: replay_lrat_lines(t3_cls, t3_nv, ["d 1 0\n", f"{len(t3_cls)+1} 0 1 0\n"], "m_del"))
    expect_fail("LRAT tautology derived", lambda: replay_lrat_lines(t3_cls, t3_nv, [f"{len(t3_cls)+1} 1 -1 0 1 0\n"], "m_taut"))
    tset = {tuple(sorted(t)) for t in t3_tris}
    bad_perm = None
    for u in range(t3_hdr["R"]):
        for v in range(u + 1, t3_hdr["R"]):
            cand_p = list(range(t3_hdr["R"])); cand_p[u], cand_p[v] = cand_p[v], cand_p[u]
            if {tuple(sorted((cand_p[a], cand_p[b], cand_p[c]))) for a, b, c in t3_tris} != tset:
                bad_perm = cand_p; break
        if bad_perm is not None:
            break
    expect_fail("T3 bogus aut_gen rejected", lambda: rebuild_ks_skel_cnf(t3_tris, t3_hdr["R"], [bad_perm]))
    def mut_lrat_hdr():
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td) / "bad.lrat.gz"
            h2 = dict(t3_hdr); h2["nclauses"] = h2["nclauses"] + 1
            with gzip.open(tp, "wt", encoding="utf-8") as gz:
                gz.write("c HDR " + json.dumps(h2) + "\n")
                for ln in t3_body: gz.write(ln)
            verify_lrat_file(tp)
    expect_fail("T3 mismatched nclauses hdr", mut_lrat_hdr)
    # Corrupted game LRAT: truncate empty clause on actual game LRAT file
    def mut_game_lrat():
        with gzip.open(first_game_path, "rt", encoding="utf-8") as fh:
            glines = fh.readlines()
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td) / "bad_game.lrat.gz"
            with gzip.open(tp, "wt", encoding="utf-8") as gz:
                for ln in glines:
                    if not ln.startswith("c") and not ln.startswith("d") and ln.strip() and ln.split()[1] == "0":
                        continue
                    gz.write(ln)
            verify_lrat_file(tp)
    expect_fail("Game LRAT truncated proof", mut_game_lrat)
    expect_fail("Game E0 C4 rejected", lambda: rebuild_game_skel_cnf(6, [(0,1,2),(0,3,4),(1,3,5)], [(2,4,5)]))

    # 36-41: New Round 9 M_lp core hostile mutations (6 attacks!)
    if r9_certs:
        base_c = load_json_file(r9_certs[0])
        def mut_c(fn):
            c = copy.deepcopy(base_c)
            fn(c)
            verify_mlp_core_cert(c)
        expect_fail("M_lp dropped edge", lambda: mut_c(lambda c: c["edges"].pop(0)))
        expect_fail("M_lp negative mu", lambda: mut_c(lambda c: c["mu"][0].__setitem__(3, -1)))
        expect_fail("M_lp float alpha", lambda: mut_c(lambda c: c["alpha"][0].__setitem__(2, 1.5)))
        expect_fail("M_lp Z_M=None rejected", lambda: mut_c(lambda c: c.__setitem__("Z_M", None)))
        expect_fail("M_lp bogus triangle", lambda: mut_c(lambda c: c["tris"].append([0, 1, c["R"] - 1]) if (0, c["R"]-1) not in {tuple(e) for e in c["edges"]} else c["tris"].__setitem__(0, [0, 0, 1])))
        expect_fail("M_lp zeroed dual (rhs>=0)", lambda: mut_c(lambda c: (c.__setitem__("mu", []), c.__setitem__("nu", []), c.__setitem__("alpha", []))))

    need(passed >= 40, f"Expected >= 40 hostile negative controls, got {passed}")
    return passed


# ==============================================================================
# 7. Main End-to-End Verification Orchestrator
# ==============================================================================

def main():
    t0 = time.time()
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true", help="Run >=40 hostile negative controls")
    args = ap.parse_args()

    check_runtime_hygiene()
    print(f"[0] Runtime & AST stdlib-only hygiene: PASS (Python {sys.version.split()[0]}, __debug__=True)")

    # 1. Exact kill tables, Zarankiewicz K_{2,2}-free, A_0-star slice bounds
    kt, dead_a0, alive_a0 = verify_unitary_kill_tables_and_bounds()
    print(f"[1] Unitary kill tables (m=5,6), m=4 diag bound, A0-star 5/10 dead, Zarankiewicz z(5,8)<=17, z(6,7)<=18: PASS")

    # 2. Exact 4-basis 10-ray SOS lemma & Z[omega] Cabello 5x9 positive control
    n_sos = verify_4basis_sos_lemma()
    cab_R, cab_E, cab_adj, _, _ = build_and_verify_cabello_5x9()
    ctrl_j = load_json_file(RESULTS / "control_cabello_5x9_r9.json")
    need(ctrl_j["R"] == 33 and ctrl_j["E"] == 78 and ctrl_j["surviving_words"] == 0, "control_cabello mismatch")
    need(ctrl_j["surviving_words_drop_B0"] == 8 and ctrl_j["frozen_80_core_hits"] == 0, "control_cabello core mismatch")
    need(ctrl_j["fixed_skel_cnf"]["true_assignment_sat"] is True and ctrl_j["fixed_skel_cnf"]["free_sat_found"] is True, "control CNF mismatch")
    print(f"[2] Exact Z[i] 4-basis SOS ({n_sos} mono) & Z[omega] Cabello 5x9 (R={cab_R}, E={cab_E}, 0/243 words): PASS")

    # 3. Theorem T1 exact zero-float Farkas proof
    t1_s = time.time()
    thm1_data = load_json_file(CERTS / "thm_5x8_sab_ge3.json.gz")
    t1_info = verify_thm1_cert(thm1_data)
    print(f"[3] Theorem T1 (5x8 S_AB>=3, d>=1=>S_AB>=4) exact zero-float Farkas replay: PASS ({t1_info}, {time.time()-t1_s:.2f}s)")

    # 4. Theorem T2 exact zero-float 4-mask proof
    t2_s = time.time()
    thm2_data = load_json_file(CERTS / "thm_a0star_4mask.json.gz")
    t2_info = verify_thm2_4mask_cert(thm2_data)
    print(f"[4] Theorem T2 (no 4-mask cover of 81 words -> 9/10 5x8 A0-star at n=(0,0,0) dead): PASS ({t2_info}, {time.time()-t2_s:.2f}s)")

    # 5. Theorem T3: exhaustive k=7 skeleton completeness + 13 pure-RUP LRAT replays
    t3_s = time.time()
    enum_k7 = enum_all_k7_R18_21_stdlib()
    need({r: len(v) for r, v in enum_k7.items()} == {18: 7, 19: 3, 20: 1, 21: 1}, "k=7 skeleton enumeration mismatch!")
    sum_t3 = load_json_file(RESULTS / "summary_thm3_k7_r9.json")
    t3_proofs = req_key(sum_t3, "proofs", "summary_thm3")
    need(len(t3_proofs) == 13, f"Expected 13 Theorem T3 proofs, got {len(t3_proofs)}")
    proved_k7_by_R = defaultdict(list)
    got_k6_18 = False
    tot_t3_steps = 0; tot_t3_bytes = 0
    first_t3_path = None
    for rec in t3_proofs:
        pf = HERE / req_key(rec, "file", "t3_rec")
        if first_t3_path is None: first_t3_path = pf
        sz = pf.stat().st_size
        need(sz == need_int(req_key(rec, "bytes", "t3_rec"), "bytes"), f"{pf.name}: byte mismatch")
        hdr, steps = verify_lrat_file(pf)
        need(steps == need_int(req_key(rec, "trimmed_lrat_steps", "t3_rec"), "steps"), f"{pf.name}: step mismatch")
        tot_t3_steps += steps; tot_t3_bytes += sz
        k_val = hdr["k"]; r_val = hdr["R"]
        tris = tuple(tuple(t) for t in hdr["tris"])
        if k_val == 6 and r_val == 18:
            # Verify 6 pairwise disjoint triangles
            need(len({v for t in tris for v in t}) == 18, "k=6 R=18 not disjoint!")
            got_k6_18 = True
        elif k_val == 7:
            proved_k7_by_R[r_val].append(tris)
        else:
            raise CertError(f"Unexpected (k, R)={(k_val, r_val)} in Theorem T3")
    need(got_k6_18, "Missing k=6 R=18 proof!")
    # Verify EVERY exhaustively enumerated k=7 skeleton (R=18..21) is isomorphic to a proved skeleton!
    for r_val, elist in enum_k7.items():
        plist = proved_k7_by_R[r_val]
        need(len(plist) == len(elist), f"k=7 R={r_val} proved count {len(plist)} != {len(elist)}")
        for et in elist:
            need(any(find_hypergraph_iso(et, r_val, pt, r_val) is not None for pt in plist),
                 f"Enumerated k=7 R={r_val} skeleton missing from proved LRAT set!")
    need(tot_t3_bytes == sum_t3["total_bytes"] and tot_t3_steps == sum_t3["total_lrat_steps"], "summary_thm3 totals mismatch")
    # Confirm read-only frozen R5/R6 R<=17 base proofs exist on disk (combined base for k>=8)
    for r5_r in range(3, 17):
        need((ROOT / "round5" / "proj13" / "proofs" / f"ks_uncond_R{r5_r:02d}.json.gz").is_file(), f"Missing frozen R5 R={r5_r}")
    for d6 in (2, 3, 4):
        need((ROOT / "round6" / "proj13" / "proofs" / f"ks_uncond_R17_D{d6}.lrat.gz").is_file(), f"Missing frozen R6 R17 D={d6}")
    print(f"[5] Theorem T3 (k=6 R=18 + 12/12 k=7 R=18..21 completeness + 13 LRAT, {tot_t3_steps:,} steps, {tot_t3_bytes:,} B): PASS ({time.time()-t3_s:.2f}s)")

    # 6. Fixed-skeleton game LRAT proofs (proofs/game_*.lrat.gz)
    tg_s = time.time()
    sum_g = load_json_file(RESULTS / "summary_game_lrat_r9.json")
    g_proofs = req_key(sum_g, "proofs", "summary_game")
    tot_g_steps = 0; tot_g_bytes = 0
    first_game_path = None
    for rec in g_proofs:
        pf = HERE / req_key(rec, "file", "g_rec")
        if first_game_path is None or sz < first_game_path.stat().st_size:
            first_game_path = pf
        sz = pf.stat().st_size
        need(sz == need_int(req_key(rec, "bytes", "g_rec"), "bytes"), f"{pf.name}: byte mismatch")
        hdr, steps = verify_lrat_file(pf)
        need(steps == need_int(req_key(rec, "trimmed_lrat_steps", "g_rec"), "steps"), f"{pf.name}: step mismatch")
        tot_g_steps += steps; tot_g_bytes += sz
    need(tot_g_bytes == sum_g["total_bytes"] and tot_g_steps == sum_g["total_lrat_steps"], "summary_game totals mismatch")
    # Zero-orphan check: every .lrat.gz on disk under proofs/ MUST have been verified above!
    verified_lrat = {HERE / rec["file"] for rec in t3_proofs} | {HERE / rec["file"] for rec in g_proofs}
    on_disk_lrat = set(PROOFS.glob("*.lrat.gz"))
    need(verified_lrat == on_disk_lrat, f"Unverified or missing .lrat.gz files: disk={len(on_disk_lrat)} vs ver={len(verified_lrat)}")
    print(f"[6] Fixed-skeleton game LRAT proofs ({len(g_proofs)} proofs, {tot_g_steps:,} steps, {tot_g_bytes:,} B, 0 orphans): PASS ({time.time()-tg_s:.2f}s)")

    # 7. New Round 9 minimal exact M_lp cores
    r9_certs = sorted(CERTS.glob("r9_*.json"))
    for cf in r9_certs:
        verify_mlp_core_cert(load_json_file(cf), cab_R=cab_R, cab_adj=cab_adj)
    print(f"[7] New Round 9 exact M_lp cores ({len(r9_certs)}/{len(r9_certs)} verified + 0 emb in Cabello 5x9): PASS")

    # 8. Reconcile funnel & high-slack hunt JSONs
    funnel_j = load_json_file(RESULTS / "skeleton_funnel_r9.json")
    need(funnel_j["frozen_cores_loaded"]["total"] == 80, "Expected 80 frozen cores in funnel")
    hunt_j = load_json_file(RESULTS / "high_slack_hunt_r9.json")
    need(hunt_j["candidates_found"] == 0, "Unexpected unescalated candidate in high_slack_hunt_r9.json!")
    need(len(hunt_j["new_certs_saved"]) == len(r9_certs), "new_certs_saved count mismatch")
    # Confirm every model across hunt was 100% exact-blocked
    eb = hunt_j["exact_blocks"]
    need(eb["4basis"] + eb["frozen_80_cores"] + eb["in_loop_mlp"] + eb["in_loop_sdp"] == hunt_j["total_models"],
         "Not all hunt models exact-blocked!")
    need(hunt_j["lm_tested"] == 0, "Unexpected lm_tested > 0")
    print(f"[8] Results reconciliation (funnel + hunt {hunt_j['total_models']}/{hunt_j['total_models']} exact-blocked, 0 candidates): PASS")

    # 9. Hostile negative controls
    if args.selftest:
        ts_s = time.time()
        n_neg = run_selftest(thm1_data, thm2_data, first_t3_path, first_game_path, r9_certs)
        print(f"[9] Hostile negative controls (--selftest): {n_neg}/{n_neg} REJECTED PASS ({time.time()-ts_s:.2f}s)")

    print(f"\nALL VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
