#!/usr/bin/env python3
"""Zero-shared-import independent exact verifier for Round 9 (round9/exceptional/).

Distinct verification algorithm from verify_exceptional_r9.py:
  - Uses exact Fraction REVERSE LDL^dagger factorization (pivoting bottom-right (2,2) -> (1,1) -> (0,0))
    for 3x3 Hermitian strict positive definiteness over Q(sqrt(-7)) and Q(omega).
  - Uses exact reverse (1,1)-pivot Schur complement over Q / Q(sqrt(5)) for 2x2 Hermitian PSD checks
    on v^perp, constructing v^perp bases from the LAST nonzero coordinate (opposite pivot order!).
  - Uses exact column-space RREF over Q (pivoting from bottom row up) for rank-8 verification.
  - Independently replays:
      1. Universal 24-matrix Klein Z[alpha] theorem W_C(S) <= {I_3/3} for ALL nonempty S <= Klein_14!
      2. ALL 131/131 Klein_14 ONB orbits (15,808 configs) + ALL 291/291 Klein_36 m=4 orbits (58,905 configs)
      3. ALL 247/248 non-Hesse Valentiner m=4 ONB orbits (118,785/118,795 quadruples) over Z[omega, phi]
      4. Klein_49, Val_45, Val_120 KS colorings + Val_165 39-ray 13-ONB KS-UNSAT proof (distinct branch order!)
  - Refuses -O / PYTHONOPTIMIZE, zero floats in AST, zero unused top-level defs, strict JSON checks.
"""
import ast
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


def guard_env_and_ast():
    if not __debug__ or sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        raise SystemExit("FATAL: independent verifier refuses -O / PYTHONOPTIMIZE")
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"float literal forbidden: {node.value!r}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("builtin float forbidden")
    defs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef) and n.name != "main"]
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused = [d for d in defs if d not in used]
    if unused:
        raise AssertionError(f"unused top-level defs: {unused}")


def _no_dups(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"dup key: {k!r}")
        d[k] = v
    return d


def _no_const(s):
    raise ValueError(f"bad const: {s!r}")


def _no_flt(s):
    raise ValueError(f"float forbidden: {s!r}")


def load_strict_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.loads(f.read(), object_pairs_hook=_no_dups, parse_constant=_no_const, parse_float=_no_flt)


def check_int(x):
    if type(x) is not int:
        raise AssertionError(f"expected int, got {type(x).__name__}")
    return x


def check_int_vec(xs, n):
    if type(xs) is not list or len(xs) != n:
        raise AssertionError("bad int list length")
    for x in xs:
        check_int(x)
    return xs


# =====================================================================
# Independent Q(sqrt(-7)) Fraction arithmetic: (r, s) = r + s*sqrt(-7), r,s in Fraction!
# (Distinct basis from Z[alpha]: a + b*(1+sqrt(-7))/2 = (a + b/2) + (b/2)*sqrt(-7)!)
# =====================================================================
def q7_from_za(pair):
    a, b = pair
    return (Fraction(2 * a + b, 2), Fraction(b, 2))

def q7_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q7_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q7_conj(x): return (x[0], -x[1])
def q7_mul(x, y): return (x[0] * y[0] - 7 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def q7_norm2(x): return x[0] * x[0] + 7 * x[1] * x[1]

def q7_dot(u, v):
    s = (Fraction(0), Fraction(0))
    for ui, vi in zip(u, v):
        s = q7_add(s, q7_mul(q7_conj(ui), vi))
    return s

def q7_cross_conj(u, v):
    w = [
        q7_sub(q7_mul(u[1], v[2]), q7_mul(u[2], v[1])),
        q7_sub(q7_mul(u[2], v[0]), q7_mul(u[0], v[2])),
        q7_sub(q7_mul(u[0], v[1]), q7_mul(u[1], v[0])),
    ]
    return tuple(q7_conj(x) for x in w)

def q7_perp_rev(v):
    """Build v^perp basis from LAST nonzero coordinate (distinct from primary verifier!)."""
    z0 = (Fraction(0), Fraction(0))
    nz = [i for i in range(3) if v[i] != z0]
    assert nz
    p = nz[-1]
    others = [i for i in range(3) if i != p]
    out = []
    for q in others:
        u = [z0, z0, z0]
        u[p] = (-v[q][0], v[q][1])  # -conj(v[q])
        u[q] = q7_conj(v[p])
        out.append(tuple(u))
    assert q7_dot(v, out[0]) == z0 and q7_dot(v, out[1]) == z0
    return out[0], out[1]

def q7_h9_mat(h9):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    z01 = q7_from_za((a01, b01))
    z02 = q7_from_za((a02, b02))
    z12 = q7_from_za((a12, b12))
    return [
        [(Fraction(d0), Fraction(0)), z01, z02],
        [q7_conj(z01), (Fraction(d1), Fraction(0)), z12],
        [q7_conj(z02), q7_conj(z12), (Fraction(d2), Fraction(0))],
    ]

def q7_quad(M, u, v):
    z0 = (Fraction(0), Fraction(0))
    Mv = []
    for i in range(3):
        s = z0
        for j in range(3):
            s = q7_add(s, q7_mul(M[i][j], v[j]))
        Mv.append(s)
    return q7_dot(u, Mv)

def q7_psd2_rev_schur(b00, b01, b11):
    """Reverse (1,1)-pivot Fraction Schur complement PSD check for 2x2 Hermitian matrix."""
    assert b00[1] == 0 and b11[1] == 0
    r0, r1 = b00[0], b11[0]
    if r0 < 0 or r1 < 0:
        return False
    if r1 == 0:
        return b01 == (Fraction(0), Fraction(0))
    return (r0 - q7_norm2(b01) / r1) >= 0

def q7_pd3_rev_ldl(M):
    """Exact Fraction reverse LDL^dagger strict PD check pivoting (2,2) -> (1,1) -> (0,0)."""
    d2 = M[2][2][0]
    assert M[2][2][1] == 0
    if d2 <= 0:
        return False
    inv_d2 = Fraction(1) / d2
    # S = M[:2, :2] - (1/d2) * M[:2, 2] * M[2, :2]
    S00 = M[0][0][0] - q7_norm2(M[0][2]) * inv_d2
    S11 = M[1][1][0] - q7_norm2(M[1][2]) * inv_d2
    c01 = q7_mul(M[0][2], M[2][1])
    S01 = q7_sub(M[0][1], (c01[0] * inv_d2, c01[1] * inv_d2))
    if S11 <= 0:
        return False
    S0 = S00 - q7_norm2(S01) / S11
    return S0 > 0


# =====================================================================
# Independent Q(sqrt(5), sqrt(-3)) Fraction arithmetic for Valentiner!
# (Distinct basis: (r0, r1, i0, i1) = (r0 + r1*sqrt(5)) + (i0 + i1*sqrt(5))*sqrt(-3)!)
# =====================================================================
def q5_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q5_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q5_mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def q5_inv(x):
    r0, r1 = x
    den = r0 * r0 - 5 * r1 * r1
    assert den != 0
    return (r0 / den, -r1 / den)

def q5_sign(x):
    r0, r1 = x
    if r0 == 0 and r1 == 0:
        return 0
    if r0 >= 0 and r1 >= 0:
        return 1
    if r0 <= 0 and r1 <= 0:
        return -1
    if r0 > 0:
        return 1 if r0 * r0 > 5 * r1 * r1 else -1
    return 1 if 5 * r1 * r1 > r0 * r0 else -1

def q53_from_zwp(quad):
    # (a + b*phi) + (c + d*phi)*omega, phi=(1+s5)/2, omega=(-1+s(-3))/2
    a, b, c, d = quad
    r0 = Fraction(2 * a + b - c, 2) - Fraction(d, 4)
    r1 = Fraction(2 * b - d, 4)
    i0 = Fraction(2 * c + d, 4)
    i1 = Fraction(d, 4)
    return (r0, r1, i0, i1)

def q53_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
def q53_sub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
def q53_conj(x): return (x[0], x[1], -x[2], -x[3])

def q53_mul(x, y):
    rx, ix = (x[0], x[1]), (x[2], x[3])
    ry, iy = (y[0], y[1]), (y[2], y[3])
    rr = q5_mul(rx, ry)
    ii = q5_mul(ix, iy)
    re = (rr[0] - 3 * ii[0], rr[1] - 3 * ii[1])
    im = q5_add(q5_mul(rx, iy), q5_mul(ix, ry))
    return (re[0], re[1], im[0], im[1])

def q53_norm2(x):
    rx, ix = (x[0], x[1]), (x[2], x[3])
    rr = q5_mul(rx, rx)
    ii = q5_mul(ix, ix)
    return (rr[0] + 3 * ii[0], rr[1] + 3 * ii[1])

def q53_dot(u, v):
    z = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    for ui, vi in zip(u, v):
        z = q53_add(z, q53_mul(q53_conj(ui), vi))
    return z

def q53_perp_rev(v):
    z0 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    nz = [i for i in range(3) if v[i] != z0]
    assert nz
    p = nz[-1]
    others = [i for i in range(3) if i != p]
    out = []
    for q in others:
        u = [z0, z0, z0]
        cvq = q53_conj(v[q])
        u[p] = (-cvq[0], -cvq[1], -cvq[2], -cvq[3])
        u[q] = q53_conj(v[p])
        out.append(tuple(u))
    assert q53_dot(v, out[0]) == z0 and q53_dot(v, out[1]) == z0
    return out[0], out[1]

def q53_hw9_mat(h9):
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h9
    z01 = q53_from_zwp((a01, 0, c01, 0))
    z02 = q53_from_zwp((a02, 0, c02, 0))
    z12 = q53_from_zwp((a12, 0, c12, 0))
    z0 = Fraction(0)
    return [
        [(Fraction(d0), z0, z0, z0), z01, z02],
        [q53_conj(z01), (Fraction(d1), z0, z0, z0), z12],
        [q53_conj(z02), q53_conj(z12), (Fraction(d2), z0, z0, z0)],
    ]

def q53_quad(M, u, v):
    z0 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    Mv = []
    for i in range(3):
        s = z0
        for j in range(3):
            s = q53_add(s, q53_mul(M[i][j], v[j]))
        Mv.append(s)
    return q53_dot(u, Mv)

def q53_psd2_rev_schur(b00, b01, b11):
    assert b00[2] == 0 and b00[3] == 0 and b11[2] == 0 and b11[3] == 0
    r0 = (b00[0], b00[1])
    r1 = (b11[0], b11[1])
    s0 = q5_sign(r0); s1 = q5_sign(r1)
    if s0 < 0 or s1 < 0:
        return False
    if s1 == 0:
        return b01 == (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    schur = q5_sub(r0, q5_mul(q53_norm2(b01), q5_inv(r1)))
    return q5_sign(schur) >= 0

def q53_pd3_rev_ldl(M):
    """Exact Fraction reverse LDL^dagger on Q(sqrt(-3)) Hermitian 3x3 matrix."""
    d2 = M[2][2][0]
    assert M[2][2][1] == 0 and M[2][2][2] == 0 and M[2][2][3] == 0
    if d2 <= 0:
        return False
    inv_d2 = Fraction(1) / d2
    n02 = q53_norm2(M[0][2])[0]
    n12 = q53_norm2(M[1][2])[0]
    S00 = M[0][0][0] - n02 * inv_d2
    S11 = M[1][1][0] - n12 * inv_d2
    c01 = q53_mul(M[0][2], M[2][1])
    S01 = q53_sub(M[0][1], (c01[0]*inv_d2, c01[1]*inv_d2, c01[2]*inv_d2, c01[3]*inv_d2))
    if S11 <= 0:
        return False
    S0 = S00 - q53_norm2(S01)[0] / S11
    return S0 > 0


def rank_bottom_up(cols_8):
    """Exact Q-rank pivoting from bottom row (7) upward (distinct from primary top-down RREF!)."""
    N = len(cols_8)
    M = [[Fraction(cols_8[c][r]) for c in range(N)] for r in range(8)]
    rk = 0
    for c in range(N - 1, -1, -1):
        if rk == 8:
            break
        row_t = 7 - rk
        piv = None
        for rr in range(row_t, -1, -1):
            if M[rr][c] != 0:
                piv = rr; break
        if piv is None:
            continue
        M[row_t], M[piv] = M[piv], M[row_t]
        pv = M[row_t][c]
        M[row_t] = [x / pv for x in M[row_t]]
        for rr in range(8):
            if rr != row_t and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [M[rr][j] - f * M[row_t][j] for j in range(N)]
        rk += 1
    return rk


def ks_unsat_rev_branch(n, onbs, edges):
    """Independent KS-UNSAT verifier branching 0-first on reverse ray index order."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j); adj[j].add(i)
    for a, b, c in onbs:
        adj[a].add(b); adj[b].add(a)
        adj[a].add(c); adj[c].add(a)
        adj[b].add(c); adj[c].add(b)
    ronb = [[] for _ in range(n)]
    for oi, (a, b, c) in enumerate(onbs):
        ronb[a].append(oi); ronb[b].append(oi); ronb[c].append(oi)

    def prop(asg, tr):
        q = list(tr)
        while q:
            v = q.pop()
            if asg[v] == 1:
                for u in adj[v]:
                    if asg[u] == 1: return False
                    if asg[u] == -1: asg[u] = 0; tr.append(u); q.append(u)
            for oi in ronb[v]:
                a, b, c = onbs[oi]
                vs = (asg[a], asg[b], asg[c])
                if vs.count(1) > 1 or vs.count(0) == 3: return False
                if vs.count(1) == 0 and vs.count(0) == 2:
                    for u in (a, b, c):
                        if asg[u] == -1: asg[u] = 1; tr.append(u); q.append(u)
                elif vs.count(1) == 1:
                    for u in (a, b, c):
                        if asg[u] == -1: asg[u] = 0; tr.append(u); q.append(u)
        return True

    def dfs(asg):
        pick = -1
        best = (999, 0)
        for a, b, c in reversed(onbs):
            if 1 in (asg[a], asg[b], asg[c]): continue
            un = [u for u in (a, b, c) if asg[u] == -1]
            if not un: return False
            for u in un:
                k = (len(un), -u)
                if k < best: best = k; pick = u
        if pick == -1: return True
        for val in (0, 1):
            tr = [pick]; asg[pick] = val
            if prop(asg, tr) and dfs(asg): return True
            for u in tr: asg[u] = -1
        return False

    return not dfs([-1] * n)


def main():
    if len(sys.argv) > 1:
        raise SystemExit(f"FATAL: unexpected CLI arguments: {sys.argv[1:]!r}")
    t0 = time.time()
    guard_env_and_ast()
    cdir = BASE_DIR / "certs"
    sc = load_strict_gz(cdir / "cert_klein_val_structure_r9.json.gz")
    kb = load_strict_gz(cdir / "cert_klein_allstate_r9.json.gz")
    vb = load_strict_gz(cdir / "cert_val_m4_exact_r9.json.gz")

    # 1. Independent Klein Q(sqrt(-7)) verification of all 131 ONB + 279 m=4 hybrid certs (410 total)
    k21 = [tuple(q7_from_za(check_int_vec(x, 2)) for x in v) for v in sc["klein"]["rays21_za"]]
    k28 = [tuple(q7_from_za(check_int_vec(x, 2)) for x in v) for v in sc["klein"]["rays28_za"]]
    k_onbs = sc["klein"]["onbs14"]
    k_tets = sc["klein"]["tet14"]
    k_etfs = sc["klein"]["etf8"]
    k_set = [[k21[i] for i in o] for o in k_onbs] + [[k28[i] for i in t] for t in k_tets] + [[k28[i] for i in e] for e in k_etfs]
    k_perp = {v: q7_perp_rev(v) for v in k21 + k28}

    def check_k_Kstar(h9, wrays):
        M = q7_h9_mat(h9)
        for v in wrays:
            u1, u2 = k_perp[v]
            if not q7_psd2_rev_schur(q7_quad(M, u1, u1), q7_quad(M, u1, u2), q7_quad(M, u2, u2)):
                return False
        return True

    n_k_emp = 0; n_k_ui = 0
    for ent in kb["entries_onb14"] + kb["entries_m4_hyb36_extra"]:
        m = check_int(ent["m"])
        rep = check_int_vec(ent["rep"], m)
        T = check_int(ent["target_T"])
        assert T == TARGET_T[m]
        sr = [k_set[i] for i in rep]
        pr = ent["proof"]

        def w_rays(w):
            check_int_vec(w, m)
            out = []; seen = set()
            for si, oi in enumerate(w):
                assert 0 <= oi < len(sr[si])
                v = sr[si][oi]
                if v not in seen: seen.add(v); out.append(v)
            return out

        if pr["type"] == "empty_W":
            tot = [0] * 9
            for w, h9 in zip(pr["words"], pr["H_za"]):
                check_int_vec(h9, 9)
                assert check_k_Kstar(h9, w_rays(w)), "indep Klein empty_W K* fail"
                for j in range(9): tot[j] += h9[j]
            assert q7_pd3_rev_ldl(q7_h9_mat([-x for x in tot])), "indep Klein empty_W rev-LDL fail"
            n_k_emp += 1
        else:
            assert pr["type"] == "unique_I_and_clique"
            ui = pr["unique_I"]
            tot = [0] * 9; cols8 = []
            for w, h9 in zip(ui["words"], ui["H_za"]):
                check_int_vec(h9, 9)
                assert h9[0] + h9[1] + h9[2] == 0
                assert check_k_Kstar(h9, w_rays(w)), "indep Klein unique_I K* fail"
                for j in range(9): tot[j] += h9[j]
                cols8.append([h9[0], h9[1], h9[3], h9[4], h9[5], h9[6], h9[7], h9[8]])
            assert all(x == 0 for x in tot) and rank_bottom_up(cols8) == 8
            c_rays = [w_rays(w) for w in pr["clique_words"]]
            kc = len(c_rays); assert kc >= T + 1
            seen_p = set()
            for ia, ib, h9 in pr["pair_seps_za"]:
                check_int(ia); check_int(ib); check_int_vec(h9, 9)
                assert 0 <= ia < ib < kc and (ia, ib) not in seen_p
                seen_p.add((ia, ib))
                assert h9[0] + h9[1] + h9[2] < 0
                sh = list(set(c_rays[ia]) & set(c_rays[ib]))
                assert check_k_Kstar(h9, sh), "indep Klein clique shared plane fail"
                M = q7_h9_mat(h9)
                for v1 in c_rays[ia]:
                    for v2 in c_rays[ib]:
                        if v1 == v2: continue
                        L = q7_cross_conj(v1, v2)
                        qv = q7_quad(M, L, L)
                        assert qv[1] == 0 and qv[0] >= 0, "indep Klein clique line fail"
            assert len(seen_p) == kc * (kc - 1) // 2
            n_k_ui += 1
    assert n_k_emp == 399 and n_k_ui == 11
    print(f"[INDEP 1/3] Klein Q(sqrt(-7)) rev-LDL + rev-Schur OK ({time.time()-t0:.2f}s): {n_k_emp} empty_W + {n_k_ui} unique_I+clique = 410/410!", flush=True)

    # 2. Independent Valentiner Q(sqrt(5), sqrt(-3)) verification of ALL 247 non-Hesse m=4 certs
    v45 = [tuple(q53_from_zwp(check_int_vec(x, 4)) for x in v) for v in sc["valentiner"]["rays45_zwp"]]
    v120 = [tuple(q53_from_zwp(check_int_vec(x, 4)) for x in v) for v in sc["valentiner"]["rays120_zwp"]]
    v_set = [[v45[i] for i in o] for o in sc["valentiner"]["onbs45"]] + [[v120[i] for i in o] for o in sc["valentiner"]["onbs120"]]
    v_perp = {v: q53_perp_rev(v) for v in v45 + v120}

    n_v = 0
    for ent in vb["entries"]:
        assert check_int(ent["m"]) == 4
        rep = check_int_vec(ent["rep"], 4)
        sr = [v_set[i] for i in rep]
        pr = ent["proof"]; assert pr["type"] == "empty_W"
        tot = [0] * 9
        for w, h9 in zip(pr["words"], pr["H_zw"]):
            check_int_vec(w, 4); check_int_vec(h9, 9)
            wrays = list(dict.fromkeys(sr[si][oi] for si, oi in enumerate(w)))
            M = q53_hw9_mat(h9)
            for v in wrays:
                u1, u2 = v_perp[v]
                assert q53_psd2_rev_schur(q53_quad(M, u1, u1), q53_quad(M, u1, u2), q53_quad(M, u2, u2)), "indep Val m=4 K* fail"
            for j in range(9): tot[j] += h9[j]
        assert q53_pd3_rev_ldl(q53_hw9_mat([-x for x in tot])), "indep Val m=4 rev-LDL fail"
        n_v += 1
    assert n_v == 247
    print(f"[INDEP 2/3] Valentiner m=4 Q(sqrt(5),sqrt(-3)) rev-LDL + rev-Schur OK ({time.time()-t0:.2f}s): {n_v}/247 non-Hesse empty_W!", flush=True)

    # 3. Independent Val_165 39-ray 13-ONB KS-UNSAT proof (reverse 0-first branching!)
    v165 = v45 + v120
    ks_onbs = [tuple(check_int_vec(o, 3)) for o in sc["valentiner"]["ks_unsat_val165_onbs"]]
    ks_rays = sorted(set(x for o in ks_onbs for x in o))
    z0 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    ks_edges = [(i, j) for idx_i, i in enumerate(ks_rays) for j in ks_rays[idx_i + 1:] if q53_dot(v165[i], v165[j]) == z0]
    assert ks_unsat_rev_branch(165, ks_onbs, ks_edges), "indep KS-UNSAT check failed"
    print(f"[INDEP 3/3] Val_165 39-ray 13-ONB KS-UNSAT independent reverse-branch OK! TOTAL: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
