#!/usr/bin/env python3
"""PC-1816 Round 8 (`round8/synth_cont/`) untrusted shared numerical utilities for
continuous and alternating synthesis of two-qutrit zero-error games outside discrete libraries.

Includes:
  - Exact float64 constructors (from algebraic coordinates) for the four record games:
      (a) Cabello 5x9 = 45 (projective-both-sides, 0/243 uncovered)
      (b) Fourier 7x7 = 49 (F7: 7 ONBs vs 1 four-outcome + 6 three-outcome Bob POVMs, 0/2,187)
      (c) Real analogue 5x11 = 55 (`followup/real-analogue-game.json`: 9 ONBs + 2 eight-outcome, 0/243)
      (d) Titov 4x12 = 48 (4 Hesse MUBs vs 12 four-outcome Hesse POVMs, 0/81)
  - Exact general-POVM column-generation wrapper `eval_lp_general_povm` calling
    `run_cg_rigorous` (strictly zeroing `mu <= mu_cut` BEFORE forming `msum = float(mu.sum())`!).
  - Smooth differentiable zero-pattern loss `game_zero_loss_and_grad` over Stinespring /
    unitary / Cholesky-state parameters with ANALYTIC gradients verified against central FD.
  - Smooth differentiable coplanarity-attraction objective `coplanarity_loss_and_grad`
    over SU(3) Lie-algebra tangent vectors (for projective bases) and rank-1 POVM Cholesky
    factors (Stinespring-style `V_x^dag V_x = I_3`, rows are unnormalized weighted rank-1 rays!).
  - Strict zero-slack metrics (`w_min`, `ov_max`, `max_comp_err`, `max_orth_err`, `uncovered`).

Strictly UNTRUSTED offline synthesis helper — never imported by `verify_synth_r8.py`.
"""
import itertools
import json
import math
import os
import sys
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np
from scipy.linalg import expm, polar

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
R4_LIB = str(ROOT / "round4" / "lib8to11")
R5_LIB = str(ROOT / "round5" / "lib8to11")
SEARCH_DIR = str(ROOT / "search")
for _p in (R5_LIB, R4_LIB, SEARCH_DIR):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as EC  # noqa: E402

MU_CUT_DEFAULT = 1e-9

# Hermitian Gell-Mann basis for su(3) (8 traceless + I/sqrt(3) for 3x3 Hermitian matrices)
_GM = [
    np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], complex) / math.sqrt(2.0),
    np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], complex) / math.sqrt(2.0),
    np.array([[1, 0, 0], [0, -1, 0], [0, 0, 0]], complex) / math.sqrt(2.0),
    np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], complex) / math.sqrt(2.0),
    np.array([[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], complex) / math.sqrt(2.0),
    np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], complex) / math.sqrt(2.0),
    np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]], complex) / math.sqrt(2.0),
    np.array([[1, 0, 0], [0, 1, 0], [0, 0, -2]], complex) / math.sqrt(6.0),
]
_SO3_GEN = [
    np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]], float),
    np.array([[0, 0, -1], [0, 0, 0], [1, 0, 0]], float),
    np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]], float),
]


def unit_vec(v):
    v = np.asarray(v, dtype=complex).reshape(3)
    n = float(np.linalg.norm(v))
    if n < 1e-15:
        raise ValueError("near-zero vector")
    return v / n


def same_ray(u, v, tol=1e-7):
    return abs(np.vdot(u, v)) >= 1.0 - tol


def povm_from_isometry(W):
    """Convert an (o x 3) isometry W (W^dag W = I_3) into rank-1 POVM effects:
    rows r_a = W[a, :] satisfy sum_a |r_a><r_a| = W^T conj(W) = I_3 (using E_a = W[a].conj()^T W[a]).
    Here we store E_a = w_a |u_a><u_a| = outer(r_a, r_a.conj()), so W^T W.conj() = I_3,
    equivalently W.conj()^T W = I_3 (standard column-isometry W^dag W = I_3 on rows conjugated)."""
    # Use r_a = W[a].conj(), then sum_a outer(r_a, r_a.conj()) = sum_a outer(W[a].conj(), W[a]) = (W^dag W)^T = I_3!
    # Or simply pass X (3 x o) with X X^dag = I_3 so columns are r_a and sum_a |r_a><r_a| = X X^dag = I_3.
    o = W.shape[0]
    weights = np.sum(np.abs(W) ** 2, axis=1).real
    vecs = np.zeros((o, 3), dtype=complex)
    for a in range(o):
        n = math.sqrt(max(float(weights[a]), 1e-30))
        vecs[a] = W[a] / n
    return weights, vecs


def project_isometry_rows(A):
    """Project (o x 3) matrix A (o >= 3) onto exact sum_a outer(A[a], A[a].conj()) = I_3
    via polar decomposition: A^T A^* = I_3 <=> (A^T) (A^T)^dag = I_3."""
    # Let X = A.T (3 x o). Compute X = U P with U (3 x 3) ... use SVD directly (stable even near rank drop)
    U, s, Vh = np.linalg.svd(A, full_matrices=False)  # A = U @ diag(s) @ Vh, U:(o,3), Vh:(3,3)
    # Wait: sum_a outer(row_a, row_a^*) = A.T @ A.conj() = (A.dag @ A).T.
    # For Q = U @ Vh: Q.dag @ Q = Vh.dag @ (U.dag @ U) @ Vh = I_3 => Q.T @ Q.conj() = I_3!
    return U @ Vh


def project_isometry_rows_real(A):
    U, _, Vt = np.linalg.svd(A.real, full_matrices=False)
    return U @ Vt


def povm_completeness_err(rows_list):
    """Max Frobenius norm ||sum_a |r_a><r_a| - I_3||_F across a list of (o_x x 3) row arrays."""
    mx = 0.0
    I3 = np.eye(3, dtype=complex)
    for A in rows_list:
        S = A.T @ A.conj()
        e = float(np.linalg.norm(S - I3, "fro"))
        if e > mx:
            mx = e
    return mx


def povm_strict_stats(rows_list):
    """Compute zero-slack `w_min` (min weight ||r_a||^2) and `ov_max` (max |<u_a, u_b>| within same POVM)."""
    w_min = float("inf")
    ov_max = 0.0
    for A in rows_list:
        ws = np.sum(np.abs(A) ** 2, axis=1).real
        w_min = min(w_min, float(np.min(ws)))
        norms = np.sqrt(np.maximum(ws, 1e-30))
        U = A / norms[:, None]
        G = np.abs(U @ U.conj().T)
        np.fill_diagonal(G, 0.0)
        if G.size > 1:
            ov_max = max(ov_max, float(np.max(G)))
    return w_min, ov_max


def state_from_params(theta, real_only=False):
    """Parameterize strictly positive trace-1 Hermitian G = H^2 / Tr(H^2) (and S = G^{1/2})."""
    if real_only:
        # 6 real params -> symmetric matrix L -> G = expm(L) / Tr(expm(L))
        t = np.asarray(theta, dtype=float)
        L = np.array([[t[0], t[3], t[4]], [t[3], t[1], t[5]], [t[4], t[5], t[2]]], dtype=float)
        L -= (np.trace(L) / 3.0) * np.eye(3)
        S2 = expm(L)
        G = S2 / np.trace(S2)
        S = expm(0.5 * L)
        S /= math.sqrt(float(np.trace(S @ S)))
        return G.astype(complex), S.astype(complex)
    t = np.asarray(theta, dtype=float)
    L = sum(t[i] * _GM[i] for i in range(8))
    vals, vecs = np.linalg.eigh(L)
    vals = vals - np.max(vals)
    e = np.exp(vals)
    e /= np.sum(e)
    G = (vecs * e[None, :]) @ vecs.conj().T
    S = (vecs * np.sqrt(e)[None, :]) @ vecs.conj().T
    return G, S


def unitary_step(U, xi, real_only=False):
    if real_only:
        K = xi[0] * _SO3_GEN[0] + xi[1] * _SO3_GEN[1] + xi[2] * _SO3_GEN[2]
        return (expm(K) @ U.real).astype(complex)
    H = sum(xi[i] * _GM[i] for i in range(8))
    return expm(1j * H) @ U


def check_game_exact_float(alice_rows, bob_rows, S_mat=None, zero_tol=1e-8):
    """Evaluate a complete two-qutrit strategy (A, B, |Psi>=(I x S)|Phi_3>) exhaustively
    against ALL classical deterministic Alice words w in prod_x {0..o_x-1}.
    Returns dict with uncovered count, max_zero_amp, min_nonzero_amp, comp errors, w_min, ov_max."""
    if S_mat is None:
        S_mat = np.eye(3, dtype=complex) / math.sqrt(3.0)
    # Normalize S so Tr(S S^dag) = 1
    tr = float(np.real(np.trace(S_mat @ S_mat.conj().T)))
    S = S_mat / math.sqrt(max(tr, 1e-30))
    m = len(alice_rows)
    n = len(bob_rows)
    o_a = [A.shape[0] for A in alice_rows]
    # Zero probability iff |r_{x,a}^T S r_{y,b}| == 0 (for <Phi_3|(I x S)|(a x b)> = a^T S b,
    # using standard steered convention a^dag S b^* = 0; since rows r_{y,b} can be conjugated freely,
    # we use standard convention M[x,y][a,b] = <u_{x,a} | S | v_{y,b}^*> = u^dag S v^*).
    Z_masks = []  # Z_masks[x][a] -> tuple of n int bitmasks (bit b set if M[x,y][a,b] == 0)
    max_z = 0.0
    min_nz = float("inf")
    bob_full = [(1 << B.shape[0]) - 1 for B in bob_rows]
    # Use unit vectors for amplitude threshold so small weights do not create fake zeros!
    alice_u = [A / np.sqrt(np.maximum(np.sum(np.abs(A) ** 2, axis=1).real, 1e-30))[:, None] for A in alice_rows]
    bob_u = [B / np.sqrt(np.maximum(np.sum(np.abs(B) ** 2, axis=1).real, 1e-30))[:, None] for B in bob_rows]
    s_scale = float(np.linalg.norm(S, 2))
    for x in range(m):
        row_m = []
        for a in range(o_a[x]):
            u = alice_u[x][a]
            uS = u.conj() @ S
            ym = []
            for y in range(n):
                amps = np.abs(uS @ bob_u[y].conj().T) / max(s_scale, 1e-30)
                bm = 0
                for b, av in enumerate(amps):
                    if av <= zero_tol:
                        bm |= 1 << b
                        if av > max_z:
                            max_z = float(av)
                    else:
                        if av < min_nz:
                            min_nz = float(av)
                ym.append(bm)
            row_m.append(ym)
        Z_masks.append(row_m)

    # Exhaustive word coverage check (bitmask DFS across Alice settings)
    total_words = 1
    for oa in o_a:
        total_words *= oa
    uncovered = 0
    if total_words <= 500_000:
        cur = [tuple([0] * n)]
        for x in range(m):
            nxt = []
            zmx = Z_masks[x]
            for st in cur:
                for a in range(o_a[x]):
                    zxa = zmx[a]
                    if x == m - 1:
                        if not any((st[y] | zxa[y]) == bob_full[y] for y in range(n)):
                            uncovered += 1
                    else:
                        ns = tuple(st[y] | zxa[y] for y in range(n))
                        if not any(ns[y] == bob_full[y] for y in range(n)):
                            nxt.append(ns)
            cur = nxt
    else:
        raise ValueError(f"too many words ({total_words}) for direct check")

    wa_min, ova_max = povm_strict_stats(alice_rows)
    wb_min, ovb_max = povm_strict_stats(bob_rows)
    return {
        "m": m,
        "n": n,
        "product": m * n,
        "alice_outcomes": o_a,
        "bob_outcomes": [B.shape[0] for B in bob_rows],
        "total_words": total_words,
        "uncovered": uncovered,
        "max_zero_amp": max_z,
        "min_nonzero_amp": min_nz if min_nz < float("inf") else None,
        "alice_comp_err": povm_completeness_err(alice_rows),
        "bob_comp_err": povm_completeness_err(bob_rows),
        "alice_w_min": wa_min,
        "alice_ov_max": ova_max,
        "bob_w_min": wb_min,
        "bob_ov_max": ovb_max,
    }


def extract_zero_pattern(alice_rows, bob_rows, S_mat=None, zero_tol=1e-7):
    """Return list of (x, a, y, b) tuples where |u_{x,a}^dag S v_{y,b}^*| <= zero_tol."""
    if S_mat is None:
        S_mat = np.eye(3, dtype=complex) / math.sqrt(3.0)
    s_scale = float(np.linalg.norm(S_mat, 2))
    Z = []
    for x, A in enumerate(alice_rows):
        au = A / np.sqrt(np.maximum(np.sum(np.abs(A) ** 2, axis=1).real, 1e-30))[:, None]
        for y, B in enumerate(bob_rows):
            bu = B / np.sqrt(np.maximum(np.sum(np.abs(B) ** 2, axis=1).real, 1e-30))[:, None]
            M = np.abs((au.conj() @ S_mat @ bu.conj().T)) / max(s_scale, 1e-30)
            ia, ib = np.nonzero(M <= zero_tol)
            for a, b in zip(ia, ib):
                Z.append((x, int(a), y, int(b)))
    return Z


# ==================== Exact 4 Record Game Constructors ====================

def build_cabello_5x9():
    """Exact Cabello 5x9 = 45 projective game inside E57 (steered convention: u^dag v^* = 0,
    so we store bob rows already conjugated so <a | b^*> = a^dag b^* = 0)."""
    w = np.exp(2j * np.pi / 3.0)
    u6 = [1.0, -1.0, w, -w, w ** 2, -w ** 2]
    alph = [0.0] + u6
    rays = []
    for raw in itertools.product(alph, repeat=3):
        if raw == (0.0, 0.0, 0.0):
            continue
        v = unit_vec(raw)
        if not any(same_ray(v, r, 1e-9) for r in rays):
            rays.append(v)
    assert len(rays) == 57
    G = np.abs(np.array(rays) @ np.array(rays).conj().T) < 1e-9
    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if G[i, j]
        for k in range(j + 1, 57) if G[i, k] and G[j, k]
    ]
    assert len(bases) == 22
    std0 = [b for b in bases if all(sum(abs(c) > 1e-9 for c in rays[r]) == 1 for r in b)][0]
    full_b = [b for b in bases if all(all(abs(c) > 1e-9 for c in rays[r]) for r in b)]
    two_b = [b for b in bases if b != std0 and b not in full_b]
    assert len(full_b) == 12 and len(two_b) == 9
    alice_b = None
    for quad in itertools.combinations(full_b, 4):
        s_vs = set(std0)
        ok = True
        for b in quad:
            if s_vs & set(b):
                ok = False; break
            s_vs.update(b)
        if not ok:
            continue
        ab = (std0,) + quad
        if all(
            any(all(any(G[ab[x][wd[x]], r] for x in range(5)) for r in bb) for bb in two_b)
            for wd in itertools.product(range(3), repeat=5)
        ):
            alice_b = ab
            break
    assert alice_b is not None
    # Note: G[r_a, r_b] checks r_a^dag r_b == 0. For check_game_exact_float (r_a^dag r_b^* == 0),
    # pass bob_rows = conj(rays[b])!
    alice_rows = [np.array([rays[r] for r in b], dtype=complex) for b in alice_b]
    bob_rows = [np.array([rays[r].conj() for r in b], dtype=complex) for b in two_b]
    return alice_rows, bob_rows


def build_fourier_7x7():
    """Exact Fourier F7 7x7 = 49 game (7 ONBs vs 1 four-outcome trine+e2 + 6 three-outcome ONBs)."""
    w = np.exp(2j * np.pi / 3.0)
    zeta = np.exp(1j * np.pi / 3.0)
    F = np.array([[1, 1, 1], [1, w, w ** 2], [1, w ** 2, w]], dtype=complex) / math.sqrt(3.0)
    alice_rows = [np.eye(3, dtype=complex)]
    for b in range(6):
        D = np.diag([1.0, 1.0, zeta ** b])
        # Rows of (D @ F).T are the 3 orthonormal columns of D @ F
        alice_rows.append((D @ F).T.copy())
    # Bob witness (steered rays orthogonal to Alice under u^dag r_steered == 0; store r_steered.conj())
    bob_steered = []
    # Setting 0: e_2 (wt 1) + 3 trine rays (1, -w^k, 0)/sqrt(2) (wt 2/3 each)
    tr = [np.array([0, 0, 1.0], complex)]
    for k in range(3):
        tr.append(math.sqrt(2.0 / 3.0) * unit_vec([1.0, -(w ** k), 0.0]))
    bob_steered.append(np.array(tr, complex))
    # Settings 1..3: e_0 + (0, 1, +-zeta^c)/sqrt(2)
    for c in range(3):
        zc = zeta ** c
        bob_steered.append(np.array([
            [1.0, 0.0, 0.0],
            unit_vec([0.0, 1.0, zc]),
            unit_vec([0.0, 1.0, -zc]),
        ], complex))
    # Settings 4..6: e_1 + (1, 0, +-zeta^c)/sqrt(2)
    for c in range(3):
        zc = zeta ** c
        bob_steered.append(np.array([
            [0.0, 1.0, 0.0],
            unit_vec([1.0, 0.0, zc]),
            unit_vec([1.0, 0.0, -zc]),
        ], complex))
    bob_rows = [B.conj() for B in bob_steered]
    return alice_rows, bob_rows


def build_real_5x11():
    """Exact Real analogue 5x11 = 55 game from frozen `followup/real-analogue-game.json`."""
    d = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text(encoding="utf-8"))
    def parse_side(side):
        out = []
        for povm in side:
            rows = []
            for eff in povm:
                wn, wd = eff["weight"]
                v = np.array(eff["vector"], dtype=complex)
                rows.append(math.sqrt(wn / wd) * v)
            out.append(np.array(rows, dtype=complex))
        return out
    return parse_side(d["alice"]), parse_side(d["bob"])


def build_titov_4x12():
    """Exact Titov 4x12 = 48 game: 4 Hesse MUBs vs 12 four-outcome Hesse rank-1 POVMs."""
    w = np.exp(2j * np.pi / 3.0)
    alice_rows = [np.eye(3, dtype=complex)]
    for b in range(3):
        rows = [unit_vec([1.0, w ** j, w ** ((b - j) % 3)]) for j in range(3)]
        alice_rows.append(np.array(rows, dtype=complex))
    hlines = [r for A in alice_rows for r in A]
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [0.0j, 0.0j, 0.0j]
                vv[i] = 1.0
                vv[j] = -(w ** k)
                sic.append(unit_vec(vv))
    assert len(hlines) == 12 and len(sic) == 9
    bob_rows = []
    for ly in hlines:
        ps = [p for p in sic if abs(np.vdot(ly, p)) < 1e-9]
        assert len(ps) == 3
        rows = [ly] + [math.sqrt(2.0 / 3.0) * p for p in ps]
        bob_rows.append(np.array(rows, dtype=complex).conj())
    return alice_rows, bob_rows


# ==================== Rigorous General-POVM LP*(A, G) Evaluator ====================

def build_mc_from_povm_rows(alice_rows, ray_tol=1e-7, line_tol=1e-7, max_exact=4500):
    """Build exact `MinConfig` from arbitrary continuous complex rank-1 Alice POVM rows."""
    distinct = []
    sridx = []
    for A in alice_rows:
        ws = np.sum(np.abs(A) ** 2, axis=1).real
        s_idx = []
        for a in range(A.shape[0]):
            u = A[a] / math.sqrt(max(float(ws[a]), 1e-30))
            found = -1
            for di, r in enumerate(distinct):
                if abs(np.vdot(u, r)) >= 1.0 - ray_tol:
                    found = di
                    break
            if found == -1:
                found = len(distinct)
                distinct.append(u)
            s_idx.append(found)
        sridx.append(s_idx)

    # Deduplicate special lines using tolerance `line_tol` (detect near-coplanar triples cleanly!)
    nr = len(distinct)
    lines = []
    for i in range(nr):
        ri = distinct[i]
        for j in range(i + 1, nr):
            cp = np.cross(ri.conj(), distinct[j].conj())
            nrm = float(np.linalg.norm(cp))
            if nrm < 1e-9:
                continue
            lv = cp / nrm
            if not any(abs(np.vdot(lv, q)) >= 1.0 - line_tol for q in lines):
                lines.append(lv)
    l_inc = []
    for lv in lines:
        bm = 0
        for r, rv in enumerate(distinct):
            if abs(np.vdot(lv, rv)) <= math.sqrt(2.0 * line_tol) + 1e-9:
                bm |= 1 << r
        l_inc.append(bm)

    ms, tot = E.compute_minimal_rayset_masks(sridx, max_total=max_exact)
    comp = ms is not None
    if not comp:
        raise ValueError(f"minimal raysets exceeded {max_exact} ({tot})")
    MC = E.MinConfig(distinct, sridx, rset_masks=ms, is_complete=True, precomp_gens=(lines, l_inc))
    return MC, distinct, lines, l_inc


def eval_lp_general_povm(alice_rows, G=None, ray_tol=1e-8, line_tol=1e-8,
                         max_iter=120, time_cap=12.0, mu_cut=MU_CUT_DEFAULT, max_exact=8000):
    """Evaluate rigorous general-POVM fractional cover lower/upper bound `LP*(A, G)` via
    `e57_exact_core.run_cg_rigorous`, which applies `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)`
    strictly BEFORE summing `msum = float(mu.sum())`."""
    if G is None:
        G_mat = np.eye(3, dtype=complex) / 3.0
    else:
        G_mat = np.asarray(G, dtype=complex)
        G_mat = 0.5 * (G_mat + G_mat.conj().T)
        G_mat = G_mat / float(np.real(np.trace(G_mat)))
    MC, distinct, lines, l_inc = build_mc_from_povm_rows(
        alice_rows, ray_tol=ray_tol, line_tol=line_tol, max_exact=max_exact,
    )
    cone = E.FastCone(MC, G=(3.0 * G_mat).astype(complex), tol=1e-9)
    # Check G in W(MC) first!
    dead = 0
    for rm in MC.rset_masks:
        if not cone.in_K(rm):
            dead += 1
            if dead >= 1:
                break
    inc_hist = {}
    for bm in l_inc:
        d = bm.bit_count()
        inc_hist[d] = inc_hist.get(d, 0) + 1
    if dead > 0:
        return {
            "in_W": False, "n_rays": len(distinct), "n_lines": len(lines),
            "n_min_rsets": MC.nw, "comp": MC.is_complete, "inc_hist": inc_hist,
            "lp_val": None, "farley_lb": None, "mu_cut": mu_cut,
        }
    # Explicit mu_cut ordering check note: EC.run_cg_rigorous enforces mu_cut before msum
    res = EC.run_cg_rigorous(
        MC, cone, seed_proj=True, filter_seeds=True,
        max_iter=max_iter, seconds=time_cap, mu_cut=mu_cut,
    )
    return {
        "in_W": True,
        "n_rays": len(distinct),
        "n_lines": len(lines),
        "n_min_rsets": MC.nw,
        "comp": MC.is_complete,
        "inc_hist": inc_hist,
        "lp_val": float(res["lp_restricted"]) if res.get("lp_restricted") is not None else None,
        "farley_lb": float(res["best_lb"]) if res.get("best_lb") is not None else None,
        "cg_complete": bool(res.get("complete", False)),
        "status": str(res.get("status", "")),
        "iters": int(res.get("iters", 0)),
        "n_seeds_feasible": int(res.get("n_seeds_feasible", 0)),
        "mu_cut": mu_cut,
    }


def mu_cut_source_order_ok():
    """Verify `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly precedes `msum = float(mu.sum())`
    in `e57_exact_core.run_cg_rigorous` (preventing Farley dual-truncation bug)."""
    src = Path(EC.__file__).read_text(encoding="utf-8")
    i0 = src.index("def run_cg_rigorous(")
    body = src[i0:i0 + 4000]
    p_cut = body.rfind("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)")
    p_sum = body.rfind("msum = float(mu.sum())")
    return 0 <= p_cut < p_sum


# ==================== Differentiable Objectives + Analytic Gradients ====================

def pack_real_vec(alice_rows, bob_rows, S_mat=None):
    parts = []
    for A in alice_rows:
        parts.append(A.real.ravel()); parts.append(A.imag.ravel())
    for B in bob_rows:
        parts.append(B.real.ravel()); parts.append(B.imag.ravel())
    if S_mat is not None:
        parts.append(S_mat.real.ravel()); parts.append(S_mat.imag.ravel())
    return np.concatenate(parts)


def zero_pattern_loss_and_grad(x_vec, a_sizes, b_sizes, Z_edges, lam_comp=2.0,
                               vary_state=False, fixed_S=None, lam_state=2.0, lam_wmin=0.0, w_floor=0.05,
                               lam_heron=0.0, g2_cap=0.45, lam_ov=0.0, ov_cap=0.78):
    """Smooth exact objective over unconstrained complex matrices A_x (o_x x 3), B_y (o_y x 3),
    and optional S (3 x 3) with exact ANALYTIC Euclidean gradient:
        L = sum_{(x,a,y,b) in Z} |a_{x,a}^dag S b_{y,b}^*|^2
          + lam_comp * (sum_x ||A_x^T A_x^* - I_3||_F^2 + sum_y ||B_y^T B_y^* - I_3||_F^2)
          + [lam_state * (||S||_F^2 - 1)^2 if vary_state]
          + [lam_heron * max(0, Tr((S S^dag)^2) - g2_cap)^2 if vary_state and lam_heron > 0]
          + [lam_wmin * sum max(0, w_floor - ||r||^2)^2 if lam_wmin > 0]
          + [lam_ov * sum_{o>3} sum_{a<b} max(0, c_{ab} - ov_cap^2)^2 if lam_ov > 0]."""
    pos = 0
    A_list = []
    for oa in a_sizes:
        n = oa * 3
        ar = x_vec[pos:pos + n].reshape(oa, 3); pos += n
        ai = x_vec[pos:pos + n].reshape(oa, 3); pos += n
        A_list.append(ar + 1j * ai)
    B_list = []
    for ob in b_sizes:
        n = ob * 3
        br = x_vec[pos:pos + n].reshape(ob, 3); pos += n
        bi = x_vec[pos:pos + n].reshape(ob, 3); pos += n
        B_list.append(br + 1j * bi)
    if vary_state:
        sr = x_vec[pos:pos + 9].reshape(3, 3); pos += 9
        si = x_vec[pos:pos + 9].reshape(3, 3); pos += 9
        S = sr + 1j * si
    else:
        S = (np.eye(3, dtype=complex) / math.sqrt(3.0)) if fixed_S is None else fixed_S

    gA = [np.zeros_like(A) for A in A_list]
    gB = [np.zeros_like(B) for B in B_list]
    gS = np.zeros((3, 3), dtype=complex)
    loss = 0.0

    # Zero-pattern fidelity term (grouped by (x, y) for vectorized speed!)
    for (x, y), (ia, ib) in Z_edges.items():
        Ax = A_list[x]
        By = B_list[y]
        M = Ax.conj() @ S @ By.conj().T  # (oa, ob)
        zv = M[ia, ib]
        loss += float(np.sum(zv.real ** 2 + zv.imag ** 2))
        E_mask = np.zeros_like(M)
        E_mask[ia, ib] = zv
        # d|z|^2 / d(conj(A)) = E_mask^* @ (S @ B^dag)^T = E_mask.conj() @ B.conj() @ S.T
        # Check: L = sum E_mask[a,b]^* * (A[a]^* S B[b]^* )
        #   dL/d(A^*) = E_mask.conj() @ (S @ B^*^T)^T = E_mask.conj() @ B.conj() @ S.T
        #   Euclidean grad wrt (Re A, Im A) is 2 * dL/d(A^*)!
        gA[x] += 2.0 * (E_mask.conj() @ By.conj() @ S.T)
        #   dL/d(B^*) = (A^* @ S)^T @ E_mask.conj() -> row b: sum_a E_mask[a,b]^* (A[a]^* S)
        gB[y] += 2.0 * (E_mask.conj().T @ Ax.conj() @ S)
        if vary_state:
            # L = sum E_mask[a,b]^* * conj(A[a,j]) S[j,k] conj(B[b,k])
            # dL/d(S^*) = sum E_mask[a,b] * A[a,j] B[b,k] = A^T @ E_mask @ B
            gS += 2.0 * (Ax.T @ E_mask @ By)

    # Completeness penalty: f(A) = ||C - I||_F^2 where C = A^T A^* (Hermitian: C^dag = C)
    # df = 2 Re Tr((C - I) dC) = 2 Re Tr(D (dA^T A^* + A^T dA^*))
    #    = 2 Re [ Tr(A^* D dA^T) + Tr(D A^T dA^*) ] = 2 Re [ Tr(D^T A^dag dA) + Tr(D A^T dA^*) ]
    #    = 4 Re Tr(D A^T dA^*) -> d/d(A^*) = 2 (A D^T) = 2 A D.conj(), Euclidean grad = 4 A D.conj()!
    I3 = np.eye(3, dtype=complex)
    if lam_comp > 0.0:
        for x, Ax in enumerate(A_list):
            D = Ax.T @ Ax.conj() - I3
            loss += lam_comp * float(np.sum(D.real ** 2 + D.imag ** 2))
            gA[x] += (4.0 * lam_comp) * (Ax @ D.conj())
        for y, By in enumerate(B_list):
            D = By.T @ By.conj() - I3
            loss += lam_comp * float(np.sum(D.real ** 2 + D.imag ** 2))
            gB[y] += (4.0 * lam_comp) * (By @ D.conj())

    if vary_state and lam_state > 0.0:
        sn2 = float(np.sum(S.real ** 2 + S.imag ** 2))
        diff = sn2 - 1.0
        loss += lam_state * (diff * diff)
        gS += (4.0 * lam_state * diff) * S

    if vary_state and lam_heron > 0.0:
        # Exact condition-(i) Heron barrier: Tr(G^2) < 1/2 <=> s_1 < s_2 + s_3 (forces rank-3 s_3 > 0!)
        GS = S @ S.conj().T
        tr_g2 = float(np.sum(GS.real ** 2 + GS.imag ** 2))
        if tr_g2 > g2_cap:
            hh = tr_g2 - g2_cap
            loss += lam_heron * (hh * hh)
            gS += (8.0 * lam_heron * hh) * (GS @ S)

    if lam_wmin > 0.0:
        for lst, glst in ((A_list, gA), (B_list, gB)):
            for idx_m, Mmat in enumerate(lst):
                ws = np.sum(Mmat.real ** 2 + Mmat.imag ** 2, axis=1)
                defic = np.maximum(0.0, w_floor - ws)
                if np.any(defic > 0.0):
                    loss += lam_wmin * float(np.sum(defic ** 2))
                    glst[idx_m] -= (4.0 * lam_wmin) * (defic[:, None] * Mmat)

    if lam_ov > 0.0:
        ov2 = ov_cap * ov_cap
        for lst, glst in ((A_list, gA), (B_list, gB)):
            for idx_m, Mmat in enumerate(lst):
                if Mmat.shape[0] <= 3:
                    continue
                nw = np.sum(Mmat.real ** 2 + Mmat.imag ** 2, axis=1) + 1e-12
                Gl = Mmat @ Mmat.conj().T
                g2l = Gl.real ** 2 + Gl.imag ** 2
                den = nw[:, None] * nw[None, :]
                cl = g2l / den
                np.fill_diagonal(cl, 0.0)
                hl = np.maximum(0.0, cl - ov2)
                if np.any(hl > 0.0):
                    loss += (0.5 * lam_ov) * float(np.sum(hl * hl))
                    Wov = (4.0 * lam_ov) * (hl / den) * Gl
                    dov = (4.0 * lam_ov) * np.sum(hl * cl, axis=1) / nw
                    glst[idx_m] += Wov @ Mmat - dov[:, None] * Mmat

    gparts = []
    for g in gA:
        gparts.append(g.real.ravel()); gparts.append(g.imag.ravel())
    for g in gB:
        gparts.append(g.real.ravel()); gparts.append(g.imag.ravel())
    if vary_state:
        gparts.append(gS.real.ravel()); gparts.append(gS.imag.ravel())
    return loss, np.concatenate(gparts)


def group_zero_edges(Z_list):
    grouped = {}
    for x, a, y, b in Z_list:
        grouped.setdefault((x, y), ([], []))
        grouped[(x, y)][0].append(a)
        grouped[(x, y)][1].append(b)
    return {k: (np.array(va, dtype=int), np.array(vb, dtype=int)) for k, (va, vb) in grouped.items()}


def coplanarity_loss_and_grad(x_vec, a_sizes, sigma=0.18, lam_comp=10.0, lam_wmin=4.0, w_floor=0.12,
                              lam_orth=0.0, lam_ov=0.0, ov_cap=0.78):
    """Differentiable coplanarity-attraction objective encouraging HIGH-INCIDENCE special lines
    (many triples (i, j, k) from distinct POVMs with det(u_i, u_j, u_k) == 0):
        L_cop = -sum_{i<j<k across distinct POVMs} exp(-|det(r_i, r_j, r_k)|^2 / (sigma^2))
              + lam_comp * sum_x ||A_x^T A_x^* - I_3||_F^2
              + lam_wmin * sum max(0, w_floor - ||r_i||^2)^2
              - lam_orth * sum_{i<j distinct} exp(-|<r_i, r_j>|^2 / sigma^2)
              + lam_ov * sum_x sum_{a<b in x} max(0, |<r_a,r_b>|^2/(||r_a||^2 ||r_b||^2) - ov_cap^2)^2.
    Exact analytic Euclidean gradient verified by finite differences."""
    pos = 0
    A_list = []
    for oa in a_sizes:
        n = oa * 3
        ar = x_vec[pos:pos + n].reshape(oa, 3); pos += n
        ai = x_vec[pos:pos + n].reshape(oa, 3); pos += n
        A_list.append(ar + 1j * ai)
    R = np.vstack(A_list)  # (N, 3)
    N = R.shape[0]
    povm_of = np.array([x for x, oa in enumerate(a_sizes) for _ in range(oa)], dtype=int)
    # Build cross-POVM triples once per shape (cached)
    key = tuple(a_sizes)
    tri = _TRIPLE_CACHE.get(key)
    if tri is None:
        ii, jj, kk = [], [], []
        for i in range(N):
            pi = povm_of[i]
            for j in range(i + 1, N):
                pj = povm_of[j]
                if pj == pi:
                    continue
                for k in range(j + 1, N):
                    pk = povm_of[k]
                    if pk != pi and pk != pj:
                        ii.append(i); jj.append(j); kk.append(k)
        tri = (np.array(ii, int), np.array(jj, int), np.array(kk, int))
        _TRIPLE_CACHE[key] = tri
    ti, tj, tk = tri
    Ri = R[ti]; Rj = R[tj]; Rk = R[tk]
    cjk = np.cross(Rj, Rk)  # cofactor row for Ri
    dets = np.sum(Ri * cjk, axis=1)  # det([Ri; Rj; Rk])
    d2 = dets.real ** 2 + dets.imag ** 2
    inv_s2 = 1.0 / (sigma * sigma)
    ex = np.exp(-d2 * inv_s2)
    loss = -float(np.sum(ex))
    # d(-exp(-|d|^2/s^2)) / d(d^*) = (1/s^2) * exp(-|d|^2/s^2) * d
    # Euclidean grad wrt R: 2 * dL/d(R^*) = (2/s^2) * ex * d * (d(d^*)/d(R^*)) = (2/s^2) * ex * d * cjk^*
    w_cof = (2.0 * inv_s2) * ex * dets
    gR = np.zeros_like(R)
    np.add.at(gR, ti, w_cof[:, None] * cjk.conj())
    cki = np.cross(Rk, Ri)
    np.add.at(gR, tj, w_cof[:, None] * cki.conj())
    cij = np.cross(Ri, Rj)
    np.add.at(gR, tk, w_cof[:, None] * cij.conj())

    if lam_orth > 0.0:
        G = R @ R.conj().T  # G[i,j] = sum_c R[i,c] conj(R[j,c])
        g2 = G.real ** 2 + G.imag ** 2
        mask = (povm_of[:, None] < povm_of[None, :]).astype(float)
        eo = np.exp(-g2 * inv_s2) * mask
        loss -= lam_orth * float(np.sum(eo))
        # f = -lam * exp(-|G_ij|^2/s^2), d|G_ij|^2/d(R_i^*) = G_ij * R_j, d/d(R_j^*) = G_ij^* * R_i
        W = (2.0 * lam_orth * inv_s2) * eo * G
        gR += W @ R + W.conj().T @ R

    I3 = np.eye(3, dtype=complex)
    off = 0
    for oa in a_sizes:
        Ax = R[off:off + oa]
        D = Ax.T @ Ax.conj() - I3
        loss += lam_comp * float(np.sum(D.real ** 2 + D.imag ** 2))
        gR[off:off + oa] += (4.0 * lam_comp) * (Ax @ D.conj())
        if lam_wmin > 0.0:
            ws = np.sum(Ax.real ** 2 + Ax.imag ** 2, axis=1)
            df = np.maximum(0.0, w_floor - ws)
            if np.any(df > 0.0):
                loss += lam_wmin * float(np.sum(df ** 2))
                gR[off:off + oa] -= (4.0 * lam_wmin) * (df[:, None] * Ax)
        if lam_ov > 0.0 and oa > 3:
            nw = np.sum(Ax.real ** 2 + Ax.imag ** 2, axis=1) + 1e-12
            G_loc = Ax @ Ax.conj().T
            g2_loc = G_loc.real ** 2 + G_loc.imag ** 2
            denom = nw[:, None] * nw[None, :]
            c_loc = g2_loc / denom
            np.fill_diagonal(c_loc, 0.0)
            h_loc = np.maximum(0.0, c_loc - (ov_cap * ov_cap))
            if np.any(h_loc > 0.0):
                loss += (0.5 * lam_ov) * float(np.sum(h_loc * h_loc))
                W_ov = (4.0 * lam_ov) * (h_loc / denom) * G_loc
                diag_ov = (4.0 * lam_ov) * np.sum(h_loc * c_loc, axis=1) / nw
                gR[off:off + oa] += W_ov @ Ax - diag_ov[:, None] * Ax
        off += oa

    gparts = []
    off = 0
    for oa in a_sizes:
        g = gR[off:off + oa]; off += oa
        gparts.append(g.real.ravel()); gparts.append(g.imag.ravel())
    return loss, np.concatenate(gparts)


_TRIPLE_CACHE = {}


def check_fd_gradient(fn_and_grad, x0, eps=1e-6, n_coords=24, seed=7):
    """Central finite-difference gradient check; returns (rel_err, max_abs_err)."""
    rng = np.random.default_rng(seed)
    f0, g0 = fn_and_grad(x0)
    idx = rng.choice(len(x0), size=min(n_coords, len(x0)), replace=False)
    fd = np.zeros(len(idx))
    an = g0[idx]
    for k, i in enumerate(idx):
        xp = x0.copy(); xp[i] += eps
        xm = x0.copy(); xm[i] -= eps
        fd[k] = (fn_and_grad(xp)[0] - fn_and_grad(xm)[0]) / (2.0 * eps)
    diff = np.linalg.norm(an - fd)
    denom = max(float(np.linalg.norm(an)), float(np.linalg.norm(fd)), 1e-12)
    return float(diff / denom), float(np.max(np.abs(an - fd))), float(f0)
