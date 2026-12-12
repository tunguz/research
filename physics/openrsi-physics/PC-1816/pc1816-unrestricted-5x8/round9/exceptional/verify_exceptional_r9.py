#!/usr/bin/env python3
"""Standalone stock python3 -B (3.9+, stdlib-only, zero-float) exact verifier for Round 9:
Two Exceptional 3D Reflection-Group Structures (Klein G_24 over Q(sqrt(-7)) & Valentiner G_27 over Q(omega, sqrt(5))).

Independently verifies from first principles (ZERO external/repo imports, ZERO floats in AST):
  1. Runtime guards: refuses -O / PYTHONOPTIMIZE, self-checks AST for zero floats & zero unused defs.
  2. Exact Klein G_24 structure over Z[alpha] (alpha = (1+sqrt(-7))/2, alpha^2 = alpha - 2):
       - |G_24| = 336 unitary group closure from 4 exact reflections
       - 21 reflection rays, overlap histogram {0: 42, 1/4: 84, 1/2: 84}, 14 ONBs (bipartite 7+7),
         14 ONB-free minimal uniform 6-frames, exact arithmetic obstruction against 4/5/7 uniform frames on K21
       - 49 special lines (21 orig + 28 new K28), K28 overlap histogram {1/9: 84, 2/9: 168, 4/9: 84, 7/9: 42},
         14 tetrahedral 4-frames (tight), 8 seven-outcome ETFs (tight)
       - Exact antiunitary involution U_klein -> |Aut_proj(Klein)| = |PGL(2,7)| = 336
       - Exact PGL(2,7) orbit counts on Klein_14 (m=4..11: 12,15,24,24,24,15,12,5 = 131, 15,808 configs)
         and Klein_36 m=4 (291 orbits, 58,905 configs)
       - Exact 0-1 KS coloring of Klein_49 and exact 7x13 Bob cover (5 ONBs + 8 7-ETFs) of part_A (2,187 words)
  3. Exact Valentiner G_27 structure over Z[omega, phi] (omega^2 = -1-omega, phi^2 = 1+phi):
       - |G_27| = 2,160 unitary group closure from 4 exact reflections
       - 45 reflection rays, exact overlap histogram {0: 90, (3-sqrt(5))/8: 180, 1/4: 360, 1/2: 180, (3+sqrt(5))/8: 180},
         30 ONBs (0 MUB pairs), 10 Hesse 9-SICs (tight, K_10 line-graph pairwise intersection {1: 45})
       - 201 special lines (45 orig + 120 inc-3 Val_120 + 36 inc-5 Val_36)
       - 40 ONBs on Val_120 partitioned into 10 disjoint Hesse 4-MUB copies (exact |<u|v>|^2 = 1/3 + exact Q(omega)
         3-cycle Bargmann invariants matching standard Hesse!), 12 icosahedral 6-ETFs on Val_36 (tight)
       - Cross-orthogonalities (45,120)=360, (45,36)=180, (120,36)=0
       - Exact antiunitary involution U_val -> |Aut_proj(Val)| = |S_6| = 720
       - Exact S_6 orbit counts on Val_45 m=4 (64 orbits, 27,405 configs) & Val_120 m=4 (184 orbits, 91,390 configs)
       - Exact 0-1 KS colorings of Val_45 and Val_120, plus exact deterministic backtracking KS-UNSAT proof
         of the 39-ray 13-ONB (4 Hesse + 9 Val_45) subset of Val_165
  4. Exact Klein all-state closure over Z[alpha] (cert_klein_allstate_r9.json.gz):
       - 100% of all 131/131 Klein_14 ONB orbits (15,808 configs, m=4..11):
           120 exact empty_W + 11 exact W_C={I_3/3} (traceless rank-8 sum=0) + exact (T(m)+1)-cliques!
       - 100% of all 291/291 Klein_36 m=4 pure & hybrid orbits (58,905 configs): exact empty_W!
  5. Exact Valentiner m=4 non-Hesse all-state closure over Z[omega, phi] (cert_val_m4_exact_r9.json.gz):
       - 100% of all 64/64 Val_45 m=4 (27,405 configs) and 183/184 non-Hesse Val_120 m=4 (91,380 configs):
         247/248 non-Hesse orbits (118,785/118,795 quadruples) exact empty_W!
  6. Row-by-row reconciliation of all Round 9 screening JSON/JSONL receipts in results/.
  7. >= 30 hostile negative controls verifying every check rejects forged/mutated inputs.
"""
import ast
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
TARGET_T = {4: 11, 5: 8, 6: 7, 7: 6, 8: 5, 9: 4, 10: 4, 11: 4}


# =====================================================================
# 1. Runtime & AST Self-Audit + Strict JSON Loaders
# =====================================================================
def check_runtime_and_ast():
    if not __debug__ or sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        raise SystemExit("FATAL: verifier refuses -O / PYTHONOPTIMIZE (assertions must stay enabled)")
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"float literal forbidden in verifier AST: {node.value!r}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("reference to builtin float forbidden in verifier AST")
    # Verify zero unused top-level defs
    top_defs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef) and n.name != "main"]
    used_names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            used_names.add(node.id)
    unused = [nm for nm in top_defs if nm not in used_names]
    if unused:
        raise AssertionError(f"unused top-level defs in verifier: {unused}")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_const(s):
    raise ValueError(f"forbidden JSON constant: {s!r}")


def _reject_float_str(s):
    raise ValueError(f"float literal forbidden in exact cert JSON: {s!r}")


def load_exact_json_text(text):
    return json.loads(
        text,
        object_pairs_hook=_no_dup_pairs,
        parse_constant=_reject_const,
        parse_float=_reject_float_str,
    )


def load_exact_json_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return load_exact_json_text(f.read())


def load_receipt_json_text(text):
    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def req_int(x, name="val"):
    if type(x) is not int:
        raise AssertionError(f"{name}: expected exact int, got {type(x).__name__}")
    return x


def req_bool(x, name="val"):
    if type(x) is not bool:
        raise AssertionError(f"{name}: expected exact bool, got {type(x).__name__}")
    return x


def req_keys(obj, expected, name="obj"):
    if type(obj) is not dict:
        raise AssertionError(f"{name}: expected dict")
    ks = set(obj.keys())
    if ks != expected:
        raise AssertionError(f"{name}: key mismatch got={sorted(ks)} expected={sorted(expected)}")


def req_int_list(lst, length=None, name="list"):
    if type(lst) is not list:
        raise AssertionError(f"{name}: expected list")
    if length is not None and len(lst) != length:
        raise AssertionError(f"{name}: expected len {length}, got {len(lst)}")
    for idx, x in enumerate(lst):
        req_int(x, f"{name}[{idx}]")
    return lst


# =====================================================================
# 2. Exact Z[alpha] Algebra (Q(sqrt(-7)), alpha^2 = alpha - 2)
# =====================================================================
def za_add(x, y): return (x[0] + y[0], x[1] + y[1])
def za_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def za_neg(x): return (-x[0], -x[1])
def za_mul(x, y): return (x[0]*y[0] - 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def za_conj(x): return (x[0] + x[1], -x[1])
def za_norm2(x): return x[0]*x[0] + x[0]*x[1] + 2*x[1]*x[1]
def za_2re(x): return 2*x[0] + x[1]

def za_dot(u, v):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = za_add(s, za_mul(za_conj(ui), vi))
    return s

def za_vnorm2(v):
    return sum(za_norm2(x) for x in v)

def za_cross_conj(u, v):
    w = [
        za_sub(za_mul(u[1], v[2]), za_mul(u[2], v[1])),
        za_sub(za_mul(u[2], v[0]), za_mul(u[0], v[2])),
        za_sub(za_mul(u[0], v[1]), za_mul(u[1], v[0])),
    ]
    return [za_conj(x) for x in w]

def za_prim(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = [(a // g, b // g) for a, b in v]
    for a, b in v:
        if a != 0 or b != 0:
            if (a < 0) or (a == 0 and b < 0):
                v = [(-x, -y) for x, y in v]
            break
    return tuple(v)

def za_same_ray(u, v):
    w = za_cross_conj(u, v)
    return w[0] == (0, 0) and w[1] == (0, 0) and w[2] == (0, 0)

def za_ov_frac(u, v):
    return Fraction(za_norm2(za_dot(u, v)), za_vnorm2(u) * za_vnorm2(v))

def za_frame_tight(vecs, k_num, k_den):
    norms = [za_vnorm2(v) for v in vecs]
    L = k_den
    for n in norms:
        L = L * n // math.gcd(L, n)
    for i in range(3):
        for j in range(3):
            s = (0, 0)
            for v, n in zip(vecs, norms):
                mult = L // n
                t = za_mul(v[i], za_conj(v[j]))
                s = za_add(s, (t[0] * mult, t[1] * mult))
            tgt = (k_num * (L // k_den), 0) if i == j else (0, 0)
            if s != tgt:
                return False
    return True

def za_perp_basis(v):
    nz = [i for i in range(3) if v[i] != (0, 0)]
    if not nz:
        raise AssertionError("zero vector in za_perp_basis")
    p = nz[0]
    others = [i for i in range(3) if i != p]
    out = []
    for q in others:
        u = [(0, 0), (0, 0), (0, 0)]
        u[p] = za_neg(za_conj(v[q]))
        u[q] = za_conj(v[p])
        out.append(za_prim(u))
    assert za_dot(v, out[0]) == (0, 0) and za_dot(v, out[1]) == (0, 0)
    assert not za_same_ray(out[0], out[1])
    return out[0], out[1]

def h9_za_mat(h9):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    return [
        [(d0, 0), (a01, b01), (a02, b02)],
        [za_conj((a01, b01)), (d1, 0), (a12, b12)],
        [za_conj((a02, b02)), za_conj((a12, b12)), (d2, 0)],
    ]

def h9_za_quad(M, u, v):
    Mv = [za_add(za_add(za_mul(M[i][0], v[0]), za_mul(M[i][1], v[1])), za_mul(M[i][2], v[2])) for i in range(3)]
    return za_dot(u, Mv)

def check_h9_za_Kstar(h9, rays_za, pcache):
    M = h9_za_mat(h9)
    for v in rays_za:
        u1, u2 = pcache[v]
        b00 = h9_za_quad(M, u1, u1)
        b11 = h9_za_quad(M, u2, u2)
        b01 = h9_za_quad(M, u1, u2)
        if b00[1] != 0 or b11[1] != 0:
            return False
        if b00[0] < 0 or b11[0] < 0:
            return False
        if b00[0] * b11[0] - za_norm2(b01) < 0:
            return False
    return True

def check_h9_za_pd(h9):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    if d0 <= 0:
        return False
    n01 = za_norm2((a01, b01))
    if d0 * d1 - n01 <= 0:
        return False
    n02 = za_norm2((a02, b02))
    n12 = za_norm2((a12, b12))
    t3 = za_mul((a01, b01), za_mul((a12, b12), za_conj((a02, b02))))
    return d0 * d1 * d2 + za_2re(t3) - d0 * n12 - d1 * n02 - d2 * n01 > 0


# =====================================================================
# 3. Exact Z[omega, phi] Algebra (Q(omega, sqrt(5)), omega^2=-1-omega, phi^2=1+phi)
# =====================================================================
def zp_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def zp_mul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])

def zp_sign(x):
    p, q = x
    A = 2 * p + q
    B = q
    if A == 0 and B == 0:
        return 0
    if A >= 0 and B >= 0:
        return 1
    if A <= 0 and B <= 0:
        return -1
    if A > 0:
        return 1 if A * A > 5 * B * B else -1
    return 1 if 5 * B * B > A * A else -1

def zwp_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
def zwp_sub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
def zwp_neg(x): return (-x[0], -x[1], -x[2], -x[3])
def zwp_conj(x): return (x[0]-x[2], x[1]-x[3], -x[2], -x[3])

def zwp_mul(x, y):
    u0, u1, v0, v1 = x
    w0, w1, z0, z1 = y
    uw0 = u0*w0 + u1*w1; uw1 = u0*w1 + u1*w0 + u1*w1
    vz0 = v0*z0 + v1*z1; vz1 = v0*z1 + v1*z0 + v1*z1
    uz0 = u0*z0 + u1*z1; uz1 = u0*z1 + u1*z0 + u1*z1
    vw0 = v0*w0 + v1*w1; vw1 = v0*w1 + v1*w0 + v1*w1
    return (uw0 - vz0, uw1 - vz1, uz0 + vw0 - vz0, uz1 + vw1 - vz1)

def zwp_norm2(x):
    u0, u1, v0, v1 = x
    uu0 = u0*u0 + u1*u1; uu1 = 2*u0*u1 + u1*u1
    uv0 = u0*v0 + u1*v1; uv1 = u0*v1 + u1*v0 + u1*v1
    vv0 = v0*v0 + v1*v1; vv1 = 2*v0*v1 + v1*v1
    return (uu0 - uv0 + vv0, uu1 - uv1 + vv1)

def zwp_vnorm2(v):
    s0 = 0
    s1 = 0
    for q in v:
        n0, n1 = zwp_norm2(q)
        s0 += n0
        s1 += n1
    return (s0, s1)

def zwp_dot(u, v):
    s = (0, 0, 0, 0)
    for ui, vi in zip(u, v):
        s = zwp_add(s, zwp_mul(zwp_conj(ui), vi))
    return s

def zwp_cross_conj(u, v):
    w = [
        zwp_sub(zwp_mul(u[1], v[2]), zwp_mul(u[2], v[1])),
        zwp_sub(zwp_mul(u[2], v[0]), zwp_mul(u[0], v[2])),
        zwp_sub(zwp_mul(u[0], v[1]), zwp_mul(u[1], v[0])),
    ]
    return [zwp_conj(x) for x in w]

def zwp_prim(v):
    g = 0
    for q in v:
        for t in q:
            g = math.gcd(g, abs(t))
    if g > 1:
        v = [tuple(t // g for t in q) for q in v]
    for unit in ((-1, 1, 0, 0), (0, 1, 0, 0)):
        for _ in range(4):
            mx0 = max(abs(t) for q in v for t in q)
            v2 = [zwp_mul(q, unit) for q in v]
            g2 = 0
            for q in v2:
                for t in q:
                    g2 = math.gcd(g2, abs(t))
            if g2 > 1:
                v2 = [tuple(t // g2 for t in q) for q in v2]
            if max(abs(t) for q in v2 for t in q) < mx0:
                v = v2
            else:
                break
    for q in v:
        for t in q:
            if t != 0:
                if t < 0:
                    v = [tuple(-x for x in r) for r in v]
                return tuple(tuple(r) for r in v)
    return tuple(tuple(r) for r in v)

def zwp_same_ray(u, v):
    w = zwp_cross_conj(u, v)
    z0 = (0, 0, 0, 0)
    return w[0] == z0 and w[1] == z0 and w[2] == z0

def zwp_ov_eq(u, v, p_zp, q_int):
    lhs = zwp_norm2(zwp_dot(u, v))
    lhs = (lhs[0] * q_int, lhs[1] * q_int)
    rhs = zp_mul(p_zp, zp_mul(zwp_vnorm2(u), zwp_vnorm2(v)))
    return lhs == rhs

def zwp_frame_tight(vecs, k_num, k_den):
    inv_info = []
    L = k_den
    for v in vecs:
        a, b = zwp_vnorm2(v)
        c_phi = (a + b, -b, 0, 0)
        nq = a * a + a * b - b * b
        if nq <= 0:
            return False
        inv_info.append((v, c_phi, nq))
        L = L * nq // math.gcd(L, nq)
    for i in range(3):
        for j in range(3):
            s = (0, 0, 0, 0)
            for v, c_phi, nq in inv_info:
                mult = L // nq
                t = zwp_mul(zwp_mul(v[i], zwp_conj(v[j])), c_phi)
                s = zwp_add(s, (t[0]*mult, t[1]*mult, t[2]*mult, t[3]*mult))
            tgt = (k_num * (L // k_den), 0, 0, 0) if i == j else (0, 0, 0, 0)
            if s != tgt:
                return False
    return True

def zwp_perp_basis(v):
    nz = [i for i in range(3) if v[i] != (0, 0, 0, 0)]
    if not nz:
        raise AssertionError("zero vector in zwp_perp_basis")
    p = nz[0]
    others = [i for i in range(3) if i != p]
    out = []
    for q in others:
        u = [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
        u[p] = zwp_neg(zwp_conj(v[q]))
        u[q] = zwp_conj(v[p])
        out.append(zwp_prim(u))
    assert zwp_dot(v, out[0]) == (0, 0, 0, 0) and zwp_dot(v, out[1]) == (0, 0, 0, 0)
    assert not zwp_same_ray(out[0], out[1])
    return out[0], out[1]

def hw9_mat_zwp(h9):
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h9
    z01 = (a01, 0, c01, 0)
    z02 = (a02, 0, c02, 0)
    z12 = (a12, 0, c12, 0)
    return [
        [(d0, 0, 0, 0), z01, z02],
        [zwp_conj(z01), (d1, 0, 0, 0), z12],
        [zwp_conj(z02), zwp_conj(z12), (d2, 0, 0, 0)],
    ]

def hw9_quad_zwp(M, u, v):
    Mv = [zwp_add(zwp_add(zwp_mul(M[i][0], v[0]), zwp_mul(M[i][1], v[1])), zwp_mul(M[i][2], v[2])) for i in range(3)]
    return zwp_dot(u, Mv)

def check_hw9_zwp_Kstar(h9, rays_zwp, pcache):
    M = hw9_mat_zwp(h9)
    for v in rays_zwp:
        u1, u2 = pcache[v]
        b00 = hw9_quad_zwp(M, u1, u1)
        b11 = hw9_quad_zwp(M, u2, u2)
        b01 = hw9_quad_zwp(M, u1, u2)
        if b00[2] != 0 or b00[3] != 0 or b11[2] != 0 or b11[3] != 0:
            return False
        p00 = (b00[0], b00[1])
        p11 = (b11[0], b11[1])
        if zp_sign(p00) < 0 or zp_sign(p11) < 0:
            return False
        if zp_sign(zp_sub(zp_mul(p00, p11), zwp_norm2(b01))) < 0:
            return False
    return True

def check_hw9_zw_pd(h9):
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h9
    if d0 <= 0:
        return False
    n01 = a01 * a01 - a01 * c01 + c01 * c01
    if d0 * d1 - n01 <= 0:
        return False
    n02 = a02 * a02 - a02 * c02 + c02 * c02
    n12 = a12 * a12 - a12 * c12 + c12 * c12
    t3 = zwp_mul((a01, 0, c01, 0), zwp_mul((a12, 0, c12, 0), zwp_conj((a02, 0, c02, 0))))
    return d0 * d1 * d2 + (2 * t3[0] - t3[2]) - d0 * n12 - d1 * n02 - d2 * n01 > 0


# =====================================================================
# 4. Exact Linear Algebra & Deterministic KS Backtracking Solver
# =====================================================================
def exact_q_rank_8(cols_8):
    N = len(cols_8)
    M = [[Fraction(cols_8[c][r]) for c in range(N)] for r in range(8)]
    rk = 0
    for c in range(N):
        if rk == 8:
            break
        piv = None
        for rr in range(rk, 8):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for rr in range(8):
            if rr != rk and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [M[rr][j] - f * M[rk][j] for j in range(N)]
        rk += 1
    return rk


def verify_ks_coloring(n, onbs, edges, col):
    req_int_list(col, n, "ks_coloring")
    for x in col:
        assert x in (0, 1), f"KS color not in {{0,1}}: {x}"
    for a, b, c in onbs:
        assert col[a] + col[b] + col[c] == 1, f"ONB {(a,b,c)} sum != 1"
    for i, j in edges:
        assert col[i] + col[j] <= 1, f"orth edge {(i,j)} both 1"


def prove_ks_unsat_exact(n, onbs, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    for a, b, c in onbs:
        adj[a].add(b); adj[b].add(a)
        adj[a].add(c); adj[c].add(a)
        adj[b].add(c); adj[c].add(b)
    ray_onbs = [[] for _ in range(n)]
    for oi, (a, b, c) in enumerate(onbs):
        ray_onbs[a].append(oi)
        ray_onbs[b].append(oi)
        ray_onbs[c].append(oi)
    nodes = [0]

    def propagate(assign, trail):
        q = list(trail)
        while q:
            v = q.pop()
            if assign[v] == 1:
                for u in adj[v]:
                    if assign[u] == 1:
                        return False
                    if assign[u] == -1:
                        assign[u] = 0; trail.append(u); q.append(u)
            for oi in ray_onbs[v]:
                a, b, c = onbs[oi]
                vs = (assign[a], assign[b], assign[c])
                n1 = vs.count(1)
                n0 = vs.count(0)
                if n1 > 1 or n0 == 3:
                    return False
                if n1 == 0 and n0 == 2:
                    for u in (a, b, c):
                        if assign[u] == -1:
                            assign[u] = 1; trail.append(u); q.append(u)
                elif n1 == 1:
                    for u in (a, b, c):
                        if assign[u] == -1:
                            assign[u] = 0; trail.append(u); q.append(u)
        return True

    def bt(assign):
        nodes[0] += 1
        best_v = -1
        best_key = (999, 0, 0, 0)
        for a, b, c in onbs:
            vs = (assign[a], assign[b], assign[c])
            if 1 in vs:
                continue
            un = [u for u in (a, b, c) if assign[u] == -1]
            if not un:
                return False
            for u in un:
                key = (len(un), -len(adj[u]), -len(ray_onbs[u]), u)
                if key < best_key:
                    best_key = key; best_v = u
        if best_v == -1:
            return True
        for val in (1, 0):
            trail = [best_v]
            assign[best_v] = val
            if propagate(assign, trail):
                if bt(assign):
                    return True
            for u in trail:
                assign[u] = -1
        return False

    sat = bt([-1] * n)
    return (not sat), nodes[0]


def get_orbits(perms, items, m):
    orbs = {}
    seen = set()
    for comb in itertools.combinations(items, m):
        if comb in seen:
            continue
        orb = {tuple(sorted(p[x] for x in comb)) for p in perms}
        orbs[min(orb)] = len(orb)
        seen |= orb
    return orbs


# =====================================================================
# 5. Structure Verifiers (Klein G_24 & Valentiner G_27)
# =====================================================================
def verify_structure_cert(sc):
    req_keys(sc, {"schema", "klein", "valentiner"}, "structure")
    assert sc["schema"] == "pc1816_r9_klein_val_structure_v1"

    # ---- KLEIN G_24 ----
    kd = sc["klein"]
    assert kd["ring"] == "Z[(1+sqrt(-7))/2]"
    k_gens_v = [tuple(tuple(req_int_list(x, 2, "kgen")) for x in v) for v in kd["generators_za"]]
    assert len(k_gens_v) == 4

    def k_refl(v):
        N = za_vnorm2(v)
        assert N > 0
        M = [[za_add((N, 0) if i == j else (0, 0), za_mul((-2, 0), za_mul(v[i], za_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = N
        for r in M:
            for a, b in r:
                g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple(tuple((a // g, b // g) for a, b in r) for r in M), N // g

    def k_mm(A, dA, B, dB):
        C = [[(0, 0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = (0, 0)
                for k in range(3):
                    s = za_add(s, za_mul(A[i][k], B[k][j]))
                C[i][j] = s
        d = dA * dB
        g = d
        for r in C:
            for a, b in r:
                g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple(tuple((a // g, b // g) for a, b in r) for r in C), d // g

    def k_is_unitary(M, d):
        for i in range(3):
            for j in range(3):
                s = (0, 0)
                for k in range(3):
                    s = za_add(s, za_mul(M[i][k], za_conj(M[j][k])))
                tgt = (d * d, 0) if i == j else (0, 0)
                if s != tgt:
                    return False
        return True

    k_gens_M = [k_refl(v) for v in k_gens_v]
    for gM, gD in k_gens_M:
        assert k_is_unitary(gM, gD), "Klein generator not unitary"
    I_za = ((((1,0),(0,0),(0,0)), ((0,0),(1,0),(0,0)), ((0,0),(0,0),(1,0))), 1)
    G24 = {I_za}
    q = [I_za]
    while q:
        cM, cD = q.pop()
        for gM, gD in k_gens_M:
            nxt = k_mm(cM, cD, gM, gD)
            if nxt not in G24:
                G24.add(nxt); q.append(nxt)
    assert len(G24) == 336

    # Check antiunitary involution U_klein
    U_k = tuple(tuple(tuple(req_int_list(x, 2, "Uk")) for x in row) for row in kd["U_klein_num_za"])
    U_k_den = req_int(kd["U_klein_den"], "U_klein_den")
    assert U_k_den > 0 and k_is_unitary(U_k, U_k_den), "U_klein not unitary"
    U_k_conj = tuple(tuple(za_conj(x) for x in row) for row in U_k)
    assert k_mm(U_k, U_k_den, U_k_conj, U_k_den) == I_za, "U_klein not antiunitary involution"

    # Re-derive 21 rays, 14 ONBs, 28 special lines, 14 tet, 8 7-ETFs, 14 min u6
    def k_apply(M, v, conj_v=False):
        vv = [za_conj(x) for x in v] if conj_v else v
        return za_prim([za_add(za_add(za_mul(M[i][0], vv[0]), za_mul(M[i][1], vv[1])), za_mul(M[i][2], vv[2])) for i in range(3)])

    k21 = []
    for v in k_gens_v:
        vp = za_prim(v)
        if not any(za_same_ray(u, vp) for u in k21):
            k21.append(vp)
    q_r = list(k21)
    while q_r:
        cur = q_r.pop()
        for gM, _ in k_gens_M:
            nxt = k_apply(gM, cur)
            if not any(za_same_ray(u, nxt) for u in k21):
                k21.append(nxt); q_r.append(nxt)
    k21.sort()
    k21_cert = [tuple(tuple(req_int_list(x, 2, "k21")) for x in v) for v in kd["rays21_za"]]
    assert len(k21) == 21 and k21 == k21_cert

    ov21 = {}
    for i in range(21):
        for j in range(i + 1, 21):
            f = za_ov_frac(k21[i], k21[j])
            ov21[f] = ov21.get(f, 0) + 1
    assert ov21 == {Fraction(0): 42, Fraction(1, 4): 84, Fraction(1, 2): 84}

    k_adj = [set(j for j in range(21) if j != i and za_dot(k21[i], k21[j]) == (0, 0)) for i in range(21)]
    k_onbs = [(i, j, k) for i in range(21) for j in k_adj[i] if j > i for k in k_adj[i] & k_adj[j] if k > j]
    assert len(k_onbs) == 14 and [list(o) for o in k_onbs] == kd["onbs14"]
    pA = req_int_list(kd["part_A_onbs7"], 7, "part_A")
    pB = req_int_list(kd["part_B_onbs7"], 7, "part_B")
    assert sorted(pA + pB) == list(range(14))
    assert len(set().union(*(set(k_onbs[i]) for i in pA))) == 21
    assert len(set().union(*(set(k_onbs[i]) for i in pB))) == 21

    # Re-derive 28 new special lines
    k28 = []; k28_inc = []
    for i in range(21):
        for j in range(i + 1, 21):
            w = za_prim(za_cross_conj(k21[i], k21[j]))
            if any(za_same_ray(w, r) for r in k21):
                continue
            hit = next((idx for idx, L in enumerate(k28) if za_same_ray(w, L)), None)
            if hit is None:
                k28.append(w); k28_inc.append({i, j})
            else:
                k28_inc[hit].add(i); k28_inc[hit].add(j)
    assert len(k28) == 28 and all(len(s) == 3 for s in k28_inc)
    k28.sort()
    k28_cert = [tuple(tuple(req_int_list(x, 2, "k28")) for x in v) for v in kd["rays28_za"]]
    assert k28 == k28_cert

    ov28 = {}
    for i in range(28):
        for j in range(i + 1, 28):
            f = za_ov_frac(k28[i], k28[j])
            ov28[f] = ov28.get(f, 0) + 1
    assert ov28 == {Fraction(1, 9): 84, Fraction(2, 9): 168, Fraction(4, 9): 84, Fraction(7, 9): 42}

    # Verify 14 tet 4-frames, 8 7-ETFs, 14 minimal uniform 6-frames
    k_tets = [tuple(req_int_list(t, 4, "tet")) for t in kd["tet14"]]
    assert len(k_tets) == 14 and len(set(k_tets)) == 14
    for t in k_tets:
        assert all(za_ov_frac(k28[a], k28[b]) == Fraction(1, 9) for a, b in itertools.combinations(t, 2))
        assert za_frame_tight([k28[x] for x in t], 4, 3)

    k_etfs = [tuple(req_int_list(e, 7, "etf7")) for e in kd["etf8"]]
    assert len(k_etfs) == 8 and len(set(k_etfs)) == 8
    for e in k_etfs:
        assert all(za_ov_frac(k28[a], k28[b]) == Fraction(2, 9) for a, b in itertools.combinations(e, 2))
        assert za_frame_tight([k28[x] for x in e], 7, 3)

    k_u6 = [tuple(req_int_list(u, 6, "u6")) for u in kd["min_u6_14"]]
    onb_sets = [set(o) for o in k_onbs]
    assert len(k_u6) == 14 and len(set(k_u6)) == 14
    for u in k_u6:
        assert not any(oset <= set(u) for oset in onb_sets)
        assert za_frame_tight([k21[x] for x in u], 2, 1)

    # Verify Klein_49 KS 0-1 coloring
    k49 = k21 + k28
    k49_edges = [(i, j) for i in range(49) for j in range(i + 1, 49) if za_dot(k49[i], k49[j]) == (0, 0)]
    assert len(k49_edges) == 126
    verify_ks_coloring(49, k_onbs, k49_edges, kd["ks_coloring_klein49"])

    # Verify exact 7x13 Bob cover of part_A (5 ONBs + 8 7-ETFs cover ALL 2,187 words!)
    bob5 = req_int_list(kd["k7_partA_bob_onbs5"], 5, "bob5")
    assert len(set(bob5)) == 5 and all(0 <= x < 14 for x in bob5)
    bob_frames = [[k21[r] for r in k_onbs[bi]] for bi in bob5] + [[k28[r] for r in e] for e in k_etfs]
    frame_hits = []
    for bf in bob_frames:
        f_hs = []
        for v in bf:
            hs = set()
            for si, bi in enumerate(pA):
                for oi, r in enumerate(k_onbs[bi]):
                    if za_dot(v, k21[r]) == (0, 0):
                        hs.add((si, oi))
            f_hs.append(hs)
        frame_hits.append(f_hs)
    covered_k7 = 0
    for w in itertools.product(range(3), repeat=7):
        ws = set(enumerate(w))
        if any(all(ws & hs for hs in f_hs) for f_hs in frame_hits):
            covered_k7 += 1
    assert covered_k7 == 2187, f"Klein 7x13 cover missed {2187 - covered_k7} words!"

    # Generate exact PGL(2,7) (336) permutations on 36 Klein settings
    def k_find(rays, v):
        for i, u in enumerate(rays):
            if za_same_ray(u, v):
                return i
        raise AssertionError("Klein symmetry broke ray set")

    gen_p = []
    for gM, _ in k_gens_M:
        gen_p.append((tuple(k_find(k21, k_apply(gM, v)) for v in k21),
                      tuple(k_find(k28, k_apply(gM, v)) for v in k28)))
    gen_p.append((tuple(k_find(k21, k_apply(U_k, v, conj_v=True)) for v in k21),
                  tuple(k_find(k28, k_apply(U_k, v, conj_v=True)) for v in k28)))
    id_p = (tuple(range(21)), tuple(range(28)))
    k_grp = {id_p}; q_g = [id_p]
    while q_g:
        c21, c28 = q_g.pop()
        for g21, g28 in gen_p:
            nxt = (tuple(g21[x] for x in c21), tuple(g28[x] for x in c28))
            if nxt not in k_grp:
                k_grp.add(nxt); q_g.append(nxt)
    assert len(k_grp) == 336

    onb_m = {tuple(sorted(o)): i for i, o in enumerate(k_onbs)}
    tet_m = {tuple(sorted(t)): i for i, t in enumerate(k_tets)}
    etf_m = {tuple(sorted(e)): i for i, e in enumerate(k_etfs)}
    k_perms36 = []
    for p21, p28 in k_grp:
        po = [onb_m[tuple(sorted(p21[x] for x in o))] for o in k_onbs]
        pt = [14 + tet_m[tuple(sorted(p28[x] for x in t))] for t in k_tets]
        pe = [28 + etf_m[tuple(sorted(p28[x] for x in e))] for e in k_etfs]
        k_perms36.append(tuple(po + pt + pe))

    # ---- VALENTINER G_27 ----
    vd = sc["valentiner"]
    assert vd["ring"] == "Z[omega, phi]"
    v_gens_v = [tuple(tuple(req_int_list(x, 4, "vgen")) for x in v) for v in vd["generators_zwp"]]
    assert len(v_gens_v) == 4

    def v_refl(v):
        n0, n1 = zwp_vnorm2(v)
        assert n1 == 0 and n0 > 0
        M = [[zwp_add((n0,0,0,0) if i == j else (0,0,0,0), zwp_mul((-2,0,0,0), zwp_mul(v[i], zwp_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = n0
        for r in M:
            for q in r:
                for t in q:
                    g = math.gcd(g, abs(t))
        return tuple(tuple(tuple(t // g for t in q) for q in r) for r in M), n0 // g

    def v_mm(A, dA, B, dB):
        C = [[(0, 0, 0, 0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = (0, 0, 0, 0)
                for k in range(3):
                    s = zwp_add(s, zwp_mul(A[i][k], B[k][j]))
                C[i][j] = s
        d = dA * dB
        g = d
        for r in C:
            for q in r:
                for t in q:
                    g = math.gcd(g, abs(t))
        return tuple(tuple(tuple(t // g for t in q) for q in r) for r in C), d // g

    def v_is_unitary(M, d):
        for i in range(3):
            for j in range(3):
                s = (0, 0, 0, 0)
                for k in range(3):
                    s = zwp_add(s, zwp_mul(M[i][k], zwp_conj(M[j][k])))
                tgt = (d * d, 0, 0, 0) if i == j else (0, 0, 0, 0)
                if s != tgt:
                    return False
        return True

    v_gens_M = [v_refl(v) for v in v_gens_v]
    for gM, gD in v_gens_M:
        assert v_is_unitary(gM, gD), "Valentiner generator not unitary"
    I_zwp = ((((1,0,0,0),(0,0,0,0),(0,0,0,0)), ((0,0,0,0),(1,0,0,0),(0,0,0,0)), ((0,0,0,0),(0,0,0,0),(1,0,0,0))), 1)
    G27 = {I_zwp}
    qv = [I_zwp]
    while qv:
        cM, cD = qv.pop()
        for gM, gD in v_gens_M:
            nxt = v_mm(cM, cD, gM, gD)
            if nxt not in G27:
                G27.add(nxt); qv.append(nxt)
    assert len(G27) == 2160

    U_v = tuple(tuple(tuple(req_int_list(x, 4, "Uv")) for x in row) for row in vd["U_val_num_zwp"])
    U_v_den = req_int(vd["U_val_den"], "U_val_den")
    assert U_v_den > 0 and v_is_unitary(U_v, U_v_den)
    # Check symmetric & antiunitary involution U_v * conj(U_v) = I
    for i in range(3):
        for j in range(3):
            assert U_v[i][j] == U_v[j][i], "U_val not symmetric"
    U_v_conj = tuple(tuple(zwp_conj(x) for x in row) for row in U_v)
    assert v_mm(U_v, U_v_den, U_v_conj, U_v_den) == I_zwp, "U_val not antiunitary involution"

    def v_apply(M, v, conj_v=False):
        vv = [zwp_conj(x) for x in v] if conj_v else v
        return zwp_prim([zwp_add(zwp_add(zwp_mul(M[i][0], vv[0]), zwp_mul(M[i][1], vv[1])), zwp_mul(M[i][2], vv[2])) for i in range(3)])

    v45 = []
    for v in v_gens_v:
        vp = zwp_prim(v)
        if not any(zwp_same_ray(u, vp) for u in v45):
            v45.append(vp)
    q45 = list(v45)
    while q45:
        cur = q45.pop()
        for gM, _ in v_gens_M:
            nxt = v_apply(gM, cur)
            if not any(zwp_same_ray(u, nxt) for u in v45):
                v45.append(nxt); q45.append(nxt)
    v45.sort()
    v45_cert = [tuple(tuple(req_int_list(x, 4, "v45")) for x in v) for v in vd["rays45_zwp"]]
    assert len(v45) == 45 and v45 == v45_cert

    # Exact Val_45 overlap histogram: {0: 90, (3-sqrt(5))/8 = (2-phi)/4: 180, 1/4: 360, 1/2: 180, (3+sqrt(5))/8 = (1+phi)/4: 180}
    ov45_specs = [("0", (0, 0), 1), ("(3-sqrt5)/8", (2, -1), 4), ("1/4", (1, 0), 4), ("1/2", (1, 0), 2), ("(3+sqrt5)/8", (1, 1), 4)]
    ov45_cnt = {nm: 0 for nm, _, _ in ov45_specs}
    for i in range(45):
        for j in range(i + 1, 45):
            matched = False
            for nm, p_zp, q_i in ov45_specs:
                if zwp_ov_eq(v45[i], v45[j], p_zp, q_i):
                    ov45_cnt[nm] += 1; matched = True; break
            assert matched, f"unexpected Val_45 overlap on ({i},{j})"
    assert ov45_cnt == {"0": 90, "(3-sqrt5)/8": 180, "1/4": 360, "1/2": 180, "(3+sqrt5)/8": 180}

    v45_adj = [set(j for j in range(45) if j != i and zwp_dot(v45[i], v45[j]) == (0,0,0,0)) for i in range(45)]
    v45_onbs = [(i, j, k) for i in range(45) for j in v45_adj[i] if j > i for k in v45_adj[i] & v45_adj[j] if k > j]
    assert len(v45_onbs) == 30 and [list(o) for o in v45_onbs] == vd["onbs45"]

    v_sics = [tuple(req_int_list(s, 9, "sic")) for s in vd["sics10"]]
    assert len(v_sics) == 10 and len(set(v_sics)) == 10
    for s in v_sics:
        assert all(zwp_ov_eq(v45[a], v45[b], (1, 0), 4) for a, b in itertools.combinations(s, 2))
        assert zwp_frame_tight([v45[x] for x in s], 3, 1)
    for sa, sb in itertools.combinations(v_sics, 2):
        assert len(set(sa) & set(sb)) == 1, "SIC pair must intersect in 1 ray (K_10 line graph)"

    # Re-derive 120 inc-3 + 36 inc-5 special lines from Val_45
    v_lines = []; v_inc = []
    for i in range(45):
        for j in range(i + 1, 45):
            w = zwp_prim(zwp_cross_conj(v45[i], v45[j]))
            if any(zwp_same_ray(w, r) for r in v45):
                continue
            hit = next((idx for idx, L in enumerate(v_lines) if zwp_same_ray(w, L)), None)
            if hit is None:
                v_lines.append(w); v_inc.append({i, j})
            else:
                v_inc[hit].add(i); v_inc[hit].add(j)
    v120 = sorted(L for L, s in zip(v_lines, v_inc) if len(s) == 3)
    v36 = sorted(L for L, s in zip(v_lines, v_inc) if len(s) == 5)
    assert len(v120) == 120 and len(v36) == 36 and len(v_lines) == 156
    v120_cert = [tuple(tuple(req_int_list(x, 4, "v120")) for x in v) for v in vd["rays120_zwp"]]
    v36_cert = [tuple(tuple(req_int_list(x, 4, "v36")) for x in v) for v in vd["rays36_zwp"]]
    assert v120 == v120_cert and v36 == v36_cert

    # 40 ONBs on Val_120 -> 10 disjoint Hesse 4-MUB copies (exact |<u|v>|^2 = 1/3 + exact 3-cycle Bargmann phases in Q(omega)!)
    v120_adj = [set(j for j in range(120) if j != i and zwp_dot(v120[i], v120[j]) == (0,0,0,0)) for i in range(120)]
    v120_onbs = [(i, j, k) for i in range(120) for j in v120_adj[i] if j > i for k in v120_adj[i] & v120_adj[j] if k > j]
    assert len(v120_onbs) == 40 and [list(o) for o in v120_onbs] == vd["onbs120"]
    h_copies = [tuple(req_int_list(h, 4, "hcopy")) for h in vd["hesse_copies10"]]
    assert len(h_copies) == 10 and sorted(x for h in h_copies for x in h) == list(range(40))
    for hc in h_copies:
        for bi, bj in itertools.combinations(hc, 2):
            for a in v120_onbs[bi]:
                for b in v120_onbs[bj]:
                    assert zwp_ov_eq(v120[a], v120[b], (1, 0), 3)
        # Check exact Bargmann 3-cycle invariants tr(P_a P_b P_c) * 27 in {3*omega^k} (pure Z[omega], zero phi!)
        b0, b1, b2 = v120_onbs[hc[0]], v120_onbs[hc[1]], v120_onbs[hc[2]]
        u0, u1, u2 = v120[b0[0]], v120[b1[0]], v120[b2[0]]
        b3 = zwp_mul(zwp_dot(u0, u1), zwp_mul(zwp_dot(u1, u2), zwp_dot(u2, u0)))
        # Normalize by norms: n0*n1*n2 in Z[phi]; b3 / (n0*n1*n2) must be (1/3 * 1/sqrt(3))? No:
        # |b3|^2 = |<0|1>|^2 |<1|2>|^2 |<2|0>|^2 = (1/27) * (n0 n1 n2)^2 => b3 * 27 / ... wait:
        # Check (b3)^3 is real negative/positive rational multiple of (n0*n1*n2)^3:
        # For standard Hesse {I, F, D1 F, D2 F}, <e_0|f_0><f_0|g_0><g_0|e_0> = (1/sqrt(3)) * ((1+w+w)/3) * (1/sqrt(3))
        # = (1 + 2w) / 9? Wait: (1 + w + w)/3 = (1+2w)/3 = (-i*sqrt(3)? No, 1+2w = i*sqrt(3)!) -> |1+2w|^2 = 3 -> (1+2w)/9 has norm^2 = 3/81 = 1/27!
        # So for standard Hesse, 9 * tr(P_a P_b P_c) is in {+/- (1+2w), +/- (1+2w)*w, +/- (1+2w)*w^2}, whose cube is +/- 3*i*sqrt(3) => 6th power is -27!
        # Let's check exact norm^2(b3) * 27 == (n0*n1*n2)^2 (already implied by 1/3 overlaps) AND
        # check (27 * b3^2) / (n0*n1*n2)^2 == -3 * omega^k (pure Z[omega] root of unity times -3, ZERO phi part!!)!
        b3_sq = zwp_mul(b3, b3)
        n_prod = zp_mul(zwp_vnorm2(u0), zp_mul(zwp_vnorm2(u1), zwp_vnorm2(u2)))
        n_sq = zp_mul(n_prod, n_prod)
        # Valid roots of -omega^k in Z[omega, phi]: k=0: (-1,0,0,0), k=1: (0,0,-1,0), k=2: (1,0,1,0)
        lhs_b = (27 * b3_sq[0], 27 * b3_sq[1], 27 * b3_sq[2], 27 * b3_sq[3])
        valid_b = [zwp_mul(rt, (n_sq[0], n_sq[1], 0, 0)) for rt in ((-1,0,0,0), (0,0,-1,0), (1,0,1,0))]
        assert lhs_b in valid_b, "Hesse copy Bargmann 3-cycle invariant mismatch!"

    # 12 icosahedral 6-ETFs on Val_36
    v_etfs6 = [tuple(req_int_list(e, 6, "etf6")) for e in vd["etfs6_12"]]
    assert len(v_etfs6) == 12 and len(set(v_etfs6)) == 12
    for e in v_etfs6:
        assert all(zwp_ov_eq(v36[a], v36[b], (1, 0), 5) for a, b in itertools.combinations(e, 2))
        assert zwp_frame_tight([v36[x] for x in e], 2, 1)

    # Cross-orthogonalities
    c45_120 = sum(1 for a in v45 for b in v120 if zwp_dot(a, b) == (0,0,0,0))
    c45_36 = sum(1 for a in v45 for b in v36 if zwp_dot(a, b) == (0,0,0,0))
    c120_36 = sum(1 for a in v120 for b in v36 if zwp_dot(a, b) == (0,0,0,0))
    assert (c45_120, c45_36, c120_36) == (360, 180, 0)

    # KS colorings of Val_45 and Val_120 + exact KS-UNSAT proof of 39-ray 13-ONB subset of Val_165!
    v45_edges = [(i, j) for i in range(45) for j in v45_adj[i] if j > i]
    v120_edges = [(i, j) for i in range(120) for j in v120_adj[i] if j > i]
    verify_ks_coloring(45, v45_onbs, v45_edges, vd["ks_coloring_val45"])
    verify_ks_coloring(120, v120_onbs, v120_edges, vd["ks_coloring_val120"])

    ks_onbs = [tuple(req_int_list(o, 3, "ks_onb")) for o in vd["ks_unsat_val165_onbs"]]
    assert len(ks_onbs) == 13
    v165 = v45 + v120
    ks_rays = sorted(set(x for o in ks_onbs for x in o))
    assert len(ks_rays) == 39 and all(0 <= x < 165 for x in ks_rays)
    for a, b, c in ks_onbs:
        assert zwp_dot(v165[a], v165[b]) == (0,0,0,0) and zwp_dot(v165[a], v165[c]) == (0,0,0,0) and zwp_dot(v165[b], v165[c]) == (0,0,0,0)
    ks_edges = [(i, j) for idx_i, i in enumerate(ks_rays) for j in ks_rays[idx_i + 1:] if zwp_dot(v165[i], v165[j]) == (0,0,0,0)]
    unsat_ok, bt_nodes = prove_ks_unsat_exact(165, ks_onbs, ks_edges)
    assert unsat_ok, "39-ray 13-ONB Val_165 subset must be KS-UNSAT!"

    # Generate S_6 (720) permutations on Val_45 (30 ONBs) + Val_120 (40 ONBs)
    def v_find(rays, v):
        for i, u in enumerate(rays):
            if zwp_same_ray(u, v):
                return i
        raise AssertionError("Valentiner symmetry broke ray set")

    vgen_p = []
    for gM, _ in v_gens_M:
        vgen_p.append((tuple(v_find(v45, v_apply(gM, v)) for v in v45),
                       tuple(v_find(v120, v_apply(gM, v)) for v in v120)))
    vgen_p.append((tuple(v_find(v45, v_apply(U_v, v, conj_v=True)) for v in v45),
                   tuple(v_find(v120, v_apply(U_v, v, conj_v=True)) for v in v120)))
    vid = (tuple(range(45)), tuple(range(120)))
    v_grp = {vid}; qvg = [vid]
    while qvg:
        c45, c120 = qvg.pop()
        for g45, g120 in vgen_p:
            nxt = (tuple(g45[x] for x in c45), tuple(g120[x] for x in c120))
            if nxt not in v_grp:
                v_grp.add(nxt); qvg.append(nxt)
    assert len(v_grp) == 720
    m45 = {tuple(sorted(o)): i for i, o in enumerate(v45_onbs)}
    m120 = {tuple(sorted(o)): i for i, o in enumerate(v120_onbs)}
    v_perms70 = []
    for p45, p120 in v_grp:
        po45 = [m45[tuple(sorted(p45[x] for x in o))] for o in v45_onbs]
        po120 = [30 + m120[tuple(sorted(p120[x] for x in o))] for o in v120_onbs]
        v_perms70.append(tuple(po45 + po120))

    return {
        "k21": k21, "k28": k28, "k_onbs": k_onbs, "k_tets": k_tets, "k_etfs": k_etfs,
        "k_perms36": k_perms36,
        "v45": v45, "v120": v120, "v36": v36, "v45_onbs": v45_onbs, "v120_onbs": v120_onbs,
        "hesse_copies": h_copies, "v_perms70": v_perms70,
        "ks_unsat_bt_nodes": bt_nodes,
    }


# =====================================================================
# 6. Exact All-State Certificate Verifiers (Klein Z[alpha] & Valentiner m=4 Z[omega,phi])
# =====================================================================
def verify_klein_entry(entry, k_set_za, k_pcache):
    req_keys(entry, {"family", "m", "rep", "orbit_size", "target_T", "proof"}, "klein_entry")
    m = req_int(entry["m"], "m")
    assert 4 <= m <= 11
    rep = req_int_list(entry["rep"], m, "rep")
    assert len(set(rep)) == m and all(0 <= x < 36 for x in rep)
    assert req_int(entry["orbit_size"], "orbit_size") > 0
    T = req_int(entry["target_T"], "target_T")
    assert T == TARGET_T[m]
    s_rays = [k_set_za[i] for i in rep]
    pr = entry["proof"]
    assert type(pr) is dict and "type" in pr

    def word_to_rays(w):
        req_int_list(w, m, "word")
        out = []
        seen = set()
        for si, oi in enumerate(w):
            assert 0 <= oi < len(s_rays[si]), f"outcome {oi} out of range for setting {si}"
            v = s_rays[si][oi]
            if v not in seen:
                seen.add(v); out.append(v)
        return out

    if pr["type"] == "empty_W":
        req_keys(pr, {"type", "words", "H_za", "scale"}, "empty_W_proof")
        words = pr["words"]
        Hs = pr["H_za"]
        assert type(words) is list and type(Hs) is list and len(words) == len(Hs) >= 1
        req_int(pr["scale"], "scale")
        tot = [0] * 9
        for w, h9 in zip(words, Hs):
            req_int_list(h9, 9, "H_za")
            wrays = word_to_rays(w)
            assert check_h9_za_Kstar(h9, wrays, k_pcache), "empty_W: H_k not in K(w_k)^*"
            for j in range(9):
                tot[j] += h9[j]
        neg_sum = [-x for x in tot]
        assert check_h9_za_pd(neg_sum), "empty_W: -sum H_k not strictly PD"
        return "empty_W"
    elif pr["type"] == "unique_I_and_clique":
        req_keys(pr, {"type", "unique_I", "clique_words", "pair_seps_za"}, "unique_I_clique")
        ui = pr["unique_I"]
        req_keys(ui, {"words", "H_za", "n_terms"}, "unique_I")
        u_words = ui["words"]; u_Hs = ui["H_za"]
        n_t = req_int(ui["n_terms"], "n_terms")
        assert type(u_words) is list and type(u_Hs) is list and len(u_words) == len(u_Hs) == n_t >= 9
        tot = [0] * 9
        cols_8 = []
        for w, h9 in zip(u_words, u_Hs):
            req_int_list(h9, 9, "ui_H_za")
            assert h9[0] + h9[1] + h9[2] == 0, "unique_I: H_k not traceless"
            wrays = word_to_rays(w)
            assert check_h9_za_Kstar(h9, wrays, k_pcache), "unique_I: H_k not in K(w_k)^*"
            for j in range(9):
                tot[j] += h9[j]
            cols_8.append([h9[0], h9[1], h9[3], h9[4], h9[5], h9[6], h9[7], h9[8]])
        assert all(x == 0 for x in tot), "unique_I: sum H_k != 0"
        assert exact_q_rank_8(cols_8) == 8, "unique_I: rank < 8"

        c_words = pr["clique_words"]
        p_seps = pr["pair_seps_za"]
        k_clq = len(c_words)
        assert type(c_words) is list and k_clq >= T + 1, f"clique too small: {k_clq} < {T+1}"
        c_rays = [word_to_rays(w) for w in c_words]
        seen_pairs = set()
        assert type(p_seps) is list and len(p_seps) == k_clq * (k_clq - 1) // 2
        for item in p_seps:
            assert type(item) is list and len(item) == 3
            ia = req_int(item[0], "ia"); ib = req_int(item[1], "ib")
            assert 0 <= ia < ib < k_clq and (ia, ib) not in seen_pairs
            seen_pairs.add((ia, ib))
            h9 = req_int_list(item[2], 9, "sep_H_za")
            assert h9[0] + h9[1] + h9[2] < 0, "clique pair sep must have tr(H) < 0"
            ra_s = set(c_rays[ia]); rb_s = set(c_rays[ib])
            shared = list(ra_s & rb_s)
            assert check_h9_za_Kstar(h9, shared, k_pcache), "clique pair sep fails shared-plane PSD"
            M = h9_za_mat(h9)
            for v1 in c_rays[ia]:
                for v2 in c_rays[ib]:
                    if v1 == v2:
                        continue
                    L = za_prim(za_cross_conj(v1, v2))
                    q_val = h9_za_quad(M, L, L)
                    assert q_val[1] == 0 and q_val[0] >= 0, "clique pair sep fails special-line positivity"
        return "unique_I_and_clique"
    else:
        raise AssertionError(f"unknown proof type: {pr['type']!r}")


def verify_klein_allstate_bundle(kb, ctx):
    req_keys(kb, {
        "schema", "ring", "klein_onb14_count", "klein_onb14_configs",
        "klein_onb14_empty_W", "klein_onb14_unique_I_clique",
        "klein_m4_hyb_extra_count", "klein_m4_all36_total_orbits",
        "klein_m4_all36_total_configs", "entries_onb14", "entries_m4_hyb36_extra",
    }, "klein_bundle")
    assert kb["schema"] == "pc1816_r9_klein_allstate_za_v1"
    assert kb["ring"] == "Z[(1+sqrt(-7))/2]"

    k21, k28 = ctx["k21"], ctx["k28"]
    k_set_za = (
        [[k21[i] for i in o] for o in ctx["k_onbs"]] +
        [[k28[i] for i in t] for t in ctx["k_tets"]] +
        [[k28[i] for i in e] for e in ctx["k_etfs"]]
    )
    k_pcache = {v: za_perp_basis(v) for v in k21 + k28}
    perms = ctx["k_perms36"]

    # Independently enumerate ALL 131 Klein_14 ONB orbits (m=4..11) and ALL 291 Klein_36 m=4 orbits
    exp_onb14 = {}
    for m in range(4, 12):
        for rep, sz in get_orbits(perms, range(14), m).items():
            exp_onb14[(m, rep)] = sz
    assert len(exp_onb14) == 131 and sum(exp_onb14.values()) == 15808

    exp_m4_all36 = get_orbits(perms, range(36), 4)
    assert len(exp_m4_all36) == 291 and sum(exp_m4_all36.values()) == 58905
    exp_m4_extra = {rep: sz for rep, sz in exp_m4_all36.items() if not all(x < 14 for x in rep)}
    assert len(exp_m4_extra) == 279

    # Verify ALL 131 Klein_14 ONB orbits
    seen_onb = {}
    n_emp = 0; n_ui = 0
    for ent in kb["entries_onb14"]:
        kind = verify_klein_entry(ent, k_set_za, k_pcache)
        assert ent["family"] == "klein_onb14"
        key = (ent["m"], tuple(ent["rep"]))
        assert key in exp_onb14 and key not in seen_onb and ent["orbit_size"] == exp_onb14[key]
        seen_onb[key] = ent["orbit_size"]
        if kind == "empty_W": n_emp += 1
        else: n_ui += 1
    assert len(seen_onb) == 131 and n_emp == 120 and n_ui == 11
    assert req_int(kb["klein_onb14_count"]) == 131
    assert req_int(kb["klein_onb14_configs"]) == 15808
    assert req_int(kb["klein_onb14_empty_W"]) == 120
    assert req_int(kb["klein_onb14_unique_I_clique"]) == 11

    # Verify ALL 279 extra Klein_36 m=4 hybrid orbits (every single one empty_W!)
    seen_ext = {}
    for ent in kb["entries_m4_hyb36_extra"]:
        kind = verify_klein_entry(ent, k_set_za, k_pcache)
        assert kind == "empty_W" and ent["m"] == 4
        rep = tuple(ent["rep"])
        assert rep in exp_m4_extra and rep not in seen_ext and ent["orbit_size"] == exp_m4_extra[rep]
        seen_ext[rep] = ent["orbit_size"]
    assert len(seen_ext) == 279
    assert req_int(kb["klein_m4_hyb_extra_count"]) == 279
    assert req_int(kb["klein_m4_all36_total_orbits"]) == 291
    assert req_int(kb["klein_m4_all36_total_configs"]) == 58905


def verify_val_m4_entry(entry, v_set_zwp, v_pcache):
    req_keys(entry, {"family", "m", "rep", "orbit_size", "target_T", "proof"}, "val_m4_entry")
    assert req_int(entry["m"], "m") == 4 and req_int(entry["target_T"], "target_T") == 11
    rep = req_int_list(entry["rep"], 4, "rep")
    assert len(set(rep)) == 4 and all(0 <= x < 70 for x in rep)
    assert req_int(entry["orbit_size"], "orbit_size") > 0
    s_rays = [v_set_zwp[i] for i in rep]
    pr = entry["proof"]
    req_keys(pr, {"type", "words", "H_zw", "scale"}, "val_m4_proof")
    assert pr["type"] == "empty_W"
    words = pr["words"]; Hs = pr["H_zw"]
    assert type(words) is list and type(Hs) is list and len(words) == len(Hs) >= 1
    req_int(pr["scale"], "scale")
    tot = [0] * 9
    for w, h9 in zip(words, Hs):
        req_int_list(w, 4, "word")
        req_int_list(h9, 9, "H_zw")
        wrays = []
        seen = set()
        for si, oi in enumerate(w):
            assert 0 <= oi < len(s_rays[si])
            v = s_rays[si][oi]
            if v not in seen:
                seen.add(v); wrays.append(v)
        assert check_hw9_zwp_Kstar(h9, wrays, v_pcache), "Val m=4 empty_W: H_k not in K(w_k)^*"
        for j in range(9):
            tot[j] += h9[j]
    assert check_hw9_zw_pd([-x for x in tot]), "Val m=4 empty_W: -sum H_k not strictly PD"


def verify_val_m4_bundle(vb, ctx):
    req_keys(vb, {
        "schema", "ring", "dual_ring", "val45_m4_orbits", "val45_m4_configs",
        "val120_m4_total_orbits", "val120_m4_total_configs",
        "val120_m4_hesse_orbit_rep", "val120_m4_hesse_orbit_size",
        "certified_empty_W_orbits", "certified_empty_W_configs", "entries",
    }, "val_m4_bundle")
    assert vb["schema"] == "pc1816_r9_val_m4_exact_zwp_v1"
    assert vb["ring"] == "Z[omega, phi]" and vb["dual_ring"] == "Z[omega]"

    v45, v120 = ctx["v45"], ctx["v120"]
    v_set_zwp = [[v45[i] for i in o] for o in ctx["v45_onbs"]] + [[v120[i] for i in o] for o in ctx["v120_onbs"]]
    v_pcache = {v: zwp_perp_basis(v) for v in v45 + v120}
    perms = ctx["v_perms70"]

    o45 = get_orbits(perms, range(30), 4)
    o120 = get_orbits(perms, range(30, 70), 4)
    assert len(o45) == 64 and sum(o45.values()) == 27405
    assert len(o120) == 184 and sum(o120.values()) == 91390

    hsets = [set(30 + x for x in hc) for hc in ctx["hesse_copies"]]
    h_rep = tuple(req_int_list(vb["val120_m4_hesse_orbit_rep"], 4, "hesse_rep"))
    assert h_rep in o120 and set(h_rep) in hsets and o120[h_rep] == 10
    assert req_int(vb["val120_m4_hesse_orbit_size"]) == 10

    exp_nonh = {}
    for rep, sz in o45.items():
        exp_nonh[("val45_onb", rep)] = sz
    for rep, sz in o120.items():
        if rep != h_rep:
            exp_nonh[("val120_onb", rep)] = sz
    assert len(exp_nonh) == 247 and sum(exp_nonh.values()) == 118785

    seen = {}
    for ent in vb["entries"]:
        verify_val_m4_entry(ent, v_set_zwp, v_pcache)
        key = (ent["family"], tuple(ent["rep"]))
        assert key in exp_nonh and key not in seen and ent["orbit_size"] == exp_nonh[key]
        seen[key] = ent["orbit_size"]
    assert len(seen) == 247
    assert req_int(vb["certified_empty_W_orbits"]) == 247
    assert req_int(vb["certified_empty_W_configs"]) == 118785


# =====================================================================
# 7. Screening Receipt Reconciliation (results/*)
# =====================================================================
def verify_receipts():
    res_dir = BASE_DIR / "results"
    # 1. Positive controls
    pc = load_receipt_json_text((res_dir / "positive_controls_r9.json").read_text(encoding="utf-8"))
    assert req_bool(pc["all_passed"], "pc.all_passed") is True
    for k in ("cabello_5x9", "titov_4x12", "fourier7_7x7", "real_5x11", "negative_W_empty", "mu_cut_unit_test"):
        assert req_bool(pc["controls"][k]["passed"], f"pc.{k}") is True
    assert req_bool(pc["controls"]["mu_cut_unit_test"]["cut_strictly_before_sum"]) is True

    # 2. Klein JSONL + summary reconciliation
    k_rows = [load_receipt_json_text(ln) for ln in (res_dir / "klein_screen_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    k_sum = load_receipt_json_text((res_dir / "klein_summary_r9.json").read_text(encoding="utf-8"))
    assert len(k_rows) == req_int(k_sum["total_orbits"]) == 1362
    assert sum(req_int(r["orbit_size"]) for r in k_rows) == req_int(k_sum["total_configs"])
    assert sum(1 for r in k_rows if req_bool(r["alarm"])) == req_int(k_sum["total_alarms"]) == 0
    assert sum(1 for r in k_rows if req_bool(r["live_m4"])) == req_int(k_sum["live_m4_count"]) == 0
    assert all(req_bool(r["comp"]) for r in k_rows), "all 1362 Klein orbits must have comp=True"

    # 3. Klein live11 deep receipt
    kl11 = load_receipt_json_text((res_dir / "klein_live11_deep_r9.json").read_text(encoding="utf-8"))
    assert len(kl11["live11"]) == 11
    for x in kl11["live11"]:
        assert req_int(x["nr"]) == 21 and req_int(x["milp"]) == 13
    for x in kl11["k7_hybrids"]:
        assert req_bool(x["alarm"]) is False

    # 4. Valentiner JSONL + summary reconciliation
    v_rows = [load_receipt_json_text(ln) for ln in (res_dir / "valentiner_screen_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    v_sum = load_receipt_json_text((res_dir / "valentiner_summary_r9.json").read_text(encoding="utf-8"))
    assert len(v_rows) == req_int(v_sum["total_orbits"]) == 1091
    assert sum(req_int(r["orbit_size"]) for r in v_rows) == req_int(v_sum["total_configs"])
    assert sum(1 for r in v_rows if req_bool(r["live_non_hesse_m4"])) == req_int(v_sum["live_non_hesse_m4_count"]) == 0
    # Verify 0 alarms on all m<=8 and all val45 orbits; all alarms strictly m>=9 contains_hesse4 UNRESOLVED_TIGHT with milp=None!
    v_alarms = [r for r in v_rows if req_bool(r["alarm"])]
    assert len(v_alarms) == req_int(v_sum["total_alarms"]) == 33
    for r in v_rows:
        if req_int(r["m"]) <= 8 or r["family"].startswith("val45"):
            assert req_bool(r["alarm"]) is False
    for r in v_alarms:
        assert req_int(r["m"]) in (9, 10, 11)
        assert req_bool(r["contains_hesse4"]) is True
        assert r["at_I"]["method"] == "UNRESOLVED_TIGHT" and r["at_I"]["milp_val"] is None
    return {
        "klein_orbits": len(k_rows), "klein_configs": k_sum["total_configs"], "klein_alarms": 0,
        "val_orbits": len(v_rows), "val_configs": v_sum["total_configs"],
        "val_m4_to_8_alarms": 0, "val_m9_to_11_unresolved_tight": len(v_alarms),
    }


# =====================================================================
# 8. Hostile Negative Controls (>= 30 distinct failure modes!)
# =====================================================================
def expect_fail(label, fn):
    try:
        fn()
    except (AssertionError, ValueError, KeyError, TypeError):
        return label
    raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")


def run_negative_controls(sc, kb, vb, ctx):
    k21, k28 = ctx["k21"], ctx["k28"]
    k_set_za = [[k21[i] for i in o] for o in ctx["k_onbs"]] + [[k28[i] for i in t] for t in ctx["k_tets"]] + [[k28[i] for i in e] for e in ctx["k_etfs"]]
    k_pcache = {v: za_perp_basis(v) for v in k21 + k28}
    v45, v120 = ctx["v45"], ctx["v120"]
    v_set_zwp = [[v45[i] for i in o] for o in ctx["v45_onbs"]] + [[v120[i] for i in o] for o in ctx["v120_onbs"]]
    v_pcache = {v: zwp_perp_basis(v) for v in v45 + v120}

    emp_k = next(e for e in kb["entries_onb14"] if e["proof"]["type"] == "empty_W")
    ui_k = next(e for e in kb["entries_onb14"] if e["proof"]["type"] == "unique_I_and_clique")
    emp_v = vb["entries"][0]
    passed = []

    # 1-4: Strict JSON parser controls
    passed.append(expect_fail("json_dup_key", lambda: load_exact_json_text('{"a": 1, "a": 2}')))
    passed.append(expect_fail("json_nan", lambda: load_exact_json_text('{"a": NaN}')))
    passed.append(expect_fail("json_inf", lambda: load_exact_json_text('{"a": Infinity}')))
    passed.append(expect_fail("json_float_in_exact", lambda: load_exact_json_text('{"a": 1.5}')))

    # 5-7: Strict type controls (bool-as-int trap, extra key, missing key)
    passed.append(expect_fail("bool_as_int_trap", lambda: req_int(True, "x")))
    passed.append(expect_fail("extra_key", lambda: req_keys({"a": 1, "b": 2}, {"a"}, "x")))
    passed.append(expect_fail("missing_key", lambda: req_keys({}, {"a"}, "x")))

    # 8-13: Klein empty_W mutations
    def _mut_k_emp_pd():
        e = copy.deepcopy(emp_k); e["proof"]["H_za"][0][0] += 100000000
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_break_neg_sum_PD", _mut_k_emp_pd))

    def _mut_k_emp_kstar():
        e = copy.deepcopy(emp_k); e["proof"]["H_za"][0][0] -= 100000000
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_break_Kstar", _mut_k_emp_kstar))

    def _mut_k_emp_word_oob():
        e = copy.deepcopy(emp_k); e["proof"]["words"][0][0] = 9
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_word_oob", _mut_k_emp_word_oob))

    def _mut_k_emp_empty_words():
        e = copy.deepcopy(emp_k); e["proof"]["words"] = []; e["proof"]["H_za"] = []
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_no_words", _mut_k_emp_empty_words))

    def _mut_k_emp_wrong_T():
        e = copy.deepcopy(emp_k); e["target_T"] = 10
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_wrong_T", _mut_k_emp_wrong_T))

    def _mut_k_emp_bool_in_H():
        e = copy.deepcopy(emp_k); e["proof"]["H_za"][0][0] = False
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_emptyW_bool_in_H", _mut_k_emp_bool_in_H))

    # 14-22: Klein unique_I + clique mutations
    def _mut_ui_trace():
        e = copy.deepcopy(ui_k); e["proof"]["unique_I"]["H_za"][0][0] += 1; e["proof"]["unique_I"]["H_za"][1][0] -= 1
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_ui_nontraceless", _mut_ui_trace))

    def _mut_ui_sum_nonzero():
        e = copy.deepcopy(ui_k); e["proof"]["unique_I"]["H_za"][0][0] += 1; e["proof"]["unique_I"]["H_za"][0][1] -= 1
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_ui_sum_nonzero", _mut_ui_sum_nonzero))

    def _mut_ui_rank_drop():
        e = copy.deepcopy(ui_k)
        # Replace all H with zero matrices (traceless, K*, sum=0, rank=0 < 8!)
        e["proof"]["unique_I"]["H_za"] = [[0]*9 for _ in e["proof"]["unique_I"]["H_za"]]
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_ui_rank_zero", _mut_ui_rank_drop))

    def _mut_ui_kstar():
        e = copy.deepcopy(ui_k)
        # Negate all H (still traceless, sum=0, rank=8, but NOT in K(w)^*!)
        e["proof"]["unique_I"]["H_za"] = [[-x for x in h] for h in e["proof"]["unique_I"]["H_za"]]
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_ui_negated_Kstar", _mut_ui_kstar))

    def _mut_clq_too_small():
        e = copy.deepcopy(ui_k); e["proof"]["clique_words"].pop()
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_clique_too_small", _mut_clq_too_small))

    def _mut_clq_tr_nonneg():
        e = copy.deepcopy(ui_k); e["proof"]["pair_seps_za"][0][2][0] += 100000000
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_clique_sep_tr_nonneg", _mut_clq_tr_nonneg))

    def _mut_clq_line_neg():
        e = copy.deepcopy(ui_k); e["proof"]["pair_seps_za"][0][2][0] -= 100000000
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_clique_sep_line_neg", _mut_clq_line_neg))

    def _mut_clq_dup_pair():
        e = copy.deepcopy(ui_k); e["proof"]["pair_seps_za"][1][0] = e["proof"]["pair_seps_za"][0][0]; e["proof"]["pair_seps_za"][1][1] = e["proof"]["pair_seps_za"][0][1]
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_clique_dup_pair", _mut_clq_dup_pair))

    def _mut_clq_zero_sep():
        e = copy.deepcopy(ui_k); e["proof"]["pair_seps_za"][0][2] = [0]*9
        verify_klein_entry(e, k_set_za, k_pcache)
    passed.append(expect_fail("klein_clique_zero_sep", _mut_clq_zero_sep))

    # 23-26: Valentiner m=4 Z[omega, phi] mutations
    def _mut_v_pd():
        e = copy.deepcopy(emp_v); e["proof"]["H_zw"][0][0] += 100000000
        verify_val_m4_entry(e, v_set_zwp, v_pcache)
    passed.append(expect_fail("val_m4_break_PD", _mut_v_pd))

    def _mut_v_kstar():
        e = copy.deepcopy(emp_v); e["proof"]["H_zw"][0][0] -= 100000000
        verify_val_m4_entry(e, v_set_zwp, v_pcache)
    passed.append(expect_fail("val_m4_break_Kstar", _mut_v_kstar))

    def _mut_v_word_oob():
        e = copy.deepcopy(emp_v); e["proof"]["words"][0][0] = 3
        verify_val_m4_entry(e, v_set_zwp, v_pcache)
    passed.append(expect_fail("val_m4_word_oob", _mut_v_word_oob))

    def _mut_v_bad_schema():
        b2 = copy.deepcopy(vb); b2["schema"] = "forged"
        verify_val_m4_bundle(b2, ctx)
    passed.append(expect_fail("val_m4_bad_schema", _mut_v_bad_schema))

    # 27-32: Structure, KS, orbit-bijection, and cover mutations
    def _mut_k_missing_orb():
        b2 = copy.deepcopy(kb); b2["entries_onb14"].pop()
        verify_klein_allstate_bundle(b2, ctx)
    passed.append(expect_fail("klein_bundle_missing_orbit", _mut_k_missing_orb))

    def _mut_k_wrong_orbsz():
        b2 = copy.deepcopy(kb); b2["entries_onb14"][0]["orbit_size"] += 1
        verify_klein_allstate_bundle(b2, ctx)
    passed.append(expect_fail("klein_bundle_wrong_orbit_size", _mut_k_wrong_orbsz))

    def _mut_ks_col_bad():
        bad = list(sc["klein"]["ks_coloring_klein49"])
        bad[0] = 1 - bad[0]
        k49 = k21 + k28
        k49_e = [(i, j) for i in range(49) for j in range(i + 1, 49) if za_dot(k49[i], k49[j]) == (0, 0)]
        verify_ks_coloring(49, ctx["k_onbs"], k49_e, bad)
    passed.append(expect_fail("klein49_broken_ks_coloring", _mut_ks_col_bad))

    def _mut_fake_ks_unsat():
        # Colorable Val_45 MUST NOT claim UNSAT!
        v45_e = [(i, j) for i in range(45) for j in range(i + 1, 45) if zwp_dot(v45[i], v45[j]) == (0,0,0,0)]
        unsat, _ = prove_ks_unsat_exact(45, ctx["v45_onbs"], v45_e)
        assert unsat, "correctly detected colorable set is NOT UNSAT"
    passed.append(expect_fail("val45_colorable_not_unsat", _mut_fake_ks_unsat))

    def _mut_bad_U_klein():
        s2 = copy.deepcopy(sc); s2["klein"]["U_klein_num_za"][0][0][0] = 3
        verify_structure_cert(s2)
    passed.append(expect_fail("structure_bad_U_klein", _mut_bad_U_klein))

    def _mut_bad_k7_bob5():
        s2 = copy.deepcopy(sc); s2["klein"]["k7_partA_bob_onbs5"][0] = s2["klein"]["k7_partA_bob_onbs5"][1]
        verify_structure_cert(s2)
    passed.append(expect_fail("structure_bad_k7_bob5", _mut_bad_k7_bob5))

    return passed


def main():
    if len(sys.argv) > 1:
        raise SystemExit(f"FATAL: unexpected CLI arguments: {sys.argv[1:]!r}")
    t0 = time.time()
    check_runtime_and_ast()
    certs_dir = BASE_DIR / "certs"
    sc = load_exact_json_gz(certs_dir / "cert_klein_val_structure_r9.json.gz")
    ctx = verify_structure_cert(sc)
    t_s = time.time() - t0
    print(f"[1/4] Structure EXACT OK ({t_s:.2f}s): |G24|=336, |PGL(2,7)|=336, |G27|=2160, |S_6|=720, Val_165 39-ray KS-UNSAT ({ctx['ks_unsat_bt_nodes']} nodes)", flush=True)

    kb = load_exact_json_gz(certs_dir / "cert_klein_allstate_r9.json.gz")
    verify_klein_allstate_bundle(kb, ctx)
    t_k = time.time() - t0
    print(f"[2/4] Klein Z[alpha] ALL-STATE EXACT OK ({t_k:.2f}s): 131/131 Klein_14 ONB orbits (15,808 configs: 120 empty_W + 11 unique_I+clique) + 291/291 Klein_36 m=4 orbits (58,905 configs)", flush=True)

    vb = load_exact_json_gz(certs_dir / "cert_val_m4_exact_r9.json.gz")
    verify_val_m4_bundle(vb, ctx)
    t_v = time.time() - t0
    print(f"[3/4] Valentiner m=4 Z[omega,phi] ALL-STATE EXACT OK ({t_v:.2f}s): 247/248 non-Hesse ONB orbits (118,785/118,795 quadruples) empty_W; unique viable = 10 Hesse 4-MUB copies", flush=True)

    rec = verify_receipts()
    print(f"[4/4] Receipts RECONCILED OK: Klein {rec['klein_orbits']} orb ({rec['klein_configs']} cfg, 0 alarms); Valentiner {rec['val_orbits']} orb ({rec['val_configs']} cfg, 0 alarms m<=8, {rec['val_m9_to_11_unresolved_tight']} m>=9 UNRESOLVED_TIGHT)", flush=True)

    neg = run_negative_controls(sc, kb, vb, ctx)
    dt = time.time() - t0
    print(f"[NEG] {len(neg)}/{len(neg)} hostile negative controls REJECTED cleanly! TOTAL VERIFY TIME: {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main()
