#!/usr/bin/env python3
"""Independent adversarial stress test of claim C6 (condition (i), s1 < s2 + s3).

Written from scratch; does NOT import the track's frames.py.

Conventions (re-derived independently):
  psi = sum_i s_i |ii>, s = Schmidt amplitudes, D = diag(s).
  p(a,b|x,y) = <psi| A_a (x) B_b |psi>          (computed directly with np.kron)
  Filtered operators F_a = D^1/2 conj(A_a) D^1/2 (Alice), G_b = D^1/2 B_b D^1/2 (Bob):
  sum_a F_a = sum_b G_b = D and p = tr(F_a G_b).
  Rank-one refinement of F: F = sum_k f_k f_k^dag, here with a RANDOM (overcomplete)
  unitary mixing -- the construction must work for every refinement.

Construction tested (README condition (i)): at every input pick the rank-one filtered
vector with the largest normalized squared overlap c = |f_1|^2/|f|^2 with e1; at the tie
s1 = s2 + s3, frames with every c = 1/2 ("tied") use the functional tie-break.
Every selection is checked END-TO-END with the Born rule (coarse labels).

Parts
  P1  strict regime s1 > s2+s3: random games (my own POVM families: general full-rank
      effects, projective, coarse-grained projective, identity-proportional effects,
      duplicated outcomes, zero effects), spectra incl. s3 = 0 and rank one.
  P2  strict regime with near-BALANCED frames (all overlaps ~ c* = s1/trD), adversarial
      cross-party pairing (Bob = Alice with transverse parts negated): selections sit
      at the floor 2c*-1; Born check end-to-end.
  P3  exact tie s1 = s2+s3: GENERIC tied frames (from an LP; no +- antipodal pairing, unlike
      the track's tied_frame) and the track-style +- frames; POVMs built from the
      frames for both parties; mixed with random (strict) inputs; s3 = 0 included.
      Tie-break variants: argmax f, smallest positive f, random positive f; random
      and near-degenerate functionals.  Negative controls: naive first-index rule,
      and deliberately choosing f<0 in one frame.
Writes results/indep_stress.json.
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
TOL_TIE = 1e-9


# ------------------------------------------------------------------ basics
def psi_of(s):
    v = np.zeros(9, dtype=complex)
    for i in range(3):
        v[4 * i] = s[i]
    return v


def born(s, A, B):
    p = psi_of(s)
    return float(np.real(np.vdot(p, np.kron(A, B) @ p)))


def haar_isometry(K, d, rng):
    Z = rng.normal(size=(K, d)) + 1j * rng.normal(size=(K, d))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def inv_sqrt_psd(S):
    w, V = np.linalg.eigh((S + S.conj().T) / 2)
    return (V / np.sqrt(w)) @ V.conj().T


def povm_general(n, rng):
    """S^-1/2 M_k S^-1/2 with M_k = X X^dag of random ranks 0..3."""
    while True:
        Ms = []
        for _ in range(n):
            r = int(rng.choice([0, 1, 1, 2, 3]))
            X = rng.normal(size=(3, r)) + 1j * rng.normal(size=(3, r))
            Ms.append(X @ X.conj().T if r > 0 else np.zeros((3, 3), complex))
        S = sum(Ms)
        if np.linalg.eigvalsh(S).min() > 1e-3:
            break
    T = inv_sqrt_psd(S)
    return [T @ M @ T for M in Ms]


def povm_projective(rng, coarse=False):
    U = haar_isometry(3, 3, rng)
    P = [np.outer(U[:, k], U[:, k].conj()) for k in range(3)]
    if coarse:
        P = [P[0] + P[1], P[2]]
    return P


def povm_with_identity(n, rng):
    t = rng.uniform(0.05, 0.6)
    rest = povm_general(max(n - 1, 2), rng)
    return [t * np.eye(3, dtype=complex)] + [(1 - t) * E for E in rest]


def povm_duplicated(n, rng):
    base = povm_general(max(n - 1, 2), rng)
    t = rng.uniform(0.1, 0.9)
    return [t * base[0], (1 - t) * base[0]] + base[1:]


def random_povm(rng):
    kind = int(rng.integers(0, 5))
    n = int(rng.integers(2, 10))
    if kind == 0:
        P = povm_general(n, rng)
    elif kind == 1:
        P = povm_projective(rng, coarse=bool(rng.integers(0, 2)))
    elif kind == 2:
        P = povm_with_identity(n, rng)
    elif kind == 3:
        P = povm_duplicated(n, rng)
    else:
        P = povm_general(n, rng) + [np.zeros((3, 3), complex)]   # a zero effect
    S = sum(P)
    assert np.allclose(S, np.eye(3), atol=1e-10)
    return P


def filtered_ops(P, s, party):
    Dh = np.diag(np.sqrt(s))
    return [Dh @ (E.conj() if party == 'A' else E) @ Dh for E in P]


def refine_random(F, rng, extra_max=2, tol=1e-12):
    """Random rank-one refinement F = sum f f^dag (overcomplete unitary mixing)."""
    w, V = np.linalg.eigh((F + F.conj().T) / 2)
    keep = w > tol * max(1.0, w.max())
    if not keep.any():
        return []
    W = V[:, keep] * np.sqrt(w[keep])          # 3 x r
    r = W.shape[1]
    K = r + int(rng.integers(0, extra_max + 1))
    Q = haar_isometry(K, r, rng)               # K x r, Q^dag Q = I
    Fv = W @ Q.conj().T                        # 3 x K, Fv Fv^dag = W W^dag = F
    out = [Fv[:, k] for k in range(K) if np.linalg.norm(Fv[:, k]) > 1e-12]
    return out


def frame_of(P, s, party, rng):
    """List of (label, filtered rank-one vector)."""
    fr = []
    for lab, F in enumerate(filtered_ops(P, s, party)):
        for f in refine_random(F, rng):
            fr.append((lab, f))
    return fr


def cvals(vecs):
    V = np.array(vecs)
    return np.abs(V[:, 0]) ** 2 / np.sum(np.abs(V) ** 2, axis=1)


def ninner(x, y):
    return abs(np.vdot(x, y)) / (np.linalg.norm(x) * np.linalg.norm(y))


# ------------------------------------------------------------------ construction
def construct(frames, rng, rule='argmax', fmode='random', tol=TOL_TIE):
    """frames: list of lists of (label, vec).  Returns selected indices, kinds."""
    sel, kinds, tied = [None] * len(frames), [None] * len(frames), []
    for x, fr in enumerate(frames):
        c = cvals([f for _, f in fr])
        if c.max() > 0.5 + tol:
            sel[x], kinds[x] = int(np.argmax(c)), 'strict'
        elif np.all(np.abs(c - 0.5) <= tol):
            tied.append(x)
            kinds[x] = 'tied'
        else:
            raise ValueError('frame %d: max c %.15f, not strict and not tied' % (x, c.max()))
    if tied:
        U = {x: np.array([f[1:] / f[0] for _, f in frames[x]]) for x in tied}
        allU = np.concatenate([U[x] for x in tied])
        R4 = np.concatenate([allU.real, allU.imag], axis=1)
        for _ in range(10000):
            if fmode == 'random':
                fv = rng.normal(size=4)
            else:   # near-degenerate: almost orthogonal (in R^4) to one transverse vector
                u0 = R4[int(rng.integers(len(R4)))]
                g = rng.normal(size=4)
                g -= (g @ u0) / (u0 @ u0) * u0
                fv = g + 1e-6 * rng.normal() * u0
            vals = R4 @ fv
            if np.min(np.abs(vals)) > 1e-12:
                break
        else:
            raise RuntimeError('no functional')
        for x in tied:
            vals = np.concatenate([U[x].real, U[x].imag], axis=1) @ fv
            pos = np.where(vals > 0)[0]
            if len(pos) == 0:
                raise RuntimeError('tied frame with no positive functional value')
            if rule == 'argmax':
                k = int(pos[np.argmax(vals[pos])])
            elif rule == 'minpos':
                k = int(pos[np.argmin(vals[pos])])
            else:
                k = int(rng.choice(pos))
            sel[x] = k
    return sel, kinds


def evaluate(s, PA, PB, FA, FB, selA, selB):
    """Born min over pairs (coarse labels) and min normalized cross inner (rank-one)."""
    pmin, imin = np.inf, np.inf
    for x, P in enumerate(PA):
        la, fa = FA[x][selA[x]]
        for y, Q in enumerate(PB):
            lb, fb = FB[y][selB[y]]
            pmin = min(pmin, born(s, P[la], Q[lb]))
            imin = min(imin, ninner(fa, fb))
    return pmin, imin


# ------------------------------------------------------------------ P1
def part1(rng, n_inst):
    worst = dict(n=0, failures=0, min_ratio_inner_over_floor=np.inf, min_born=np.inf,
                 min_sel_c_minus_cstar=np.inf, spectra_kinds={})
    fails = []
    for it in range(n_inst):
        kind = it % 8
        if kind == 6:                       # s3 = 0, s1 > s2
            s2 = rng.random(); s3 = 0.0
            delta = 10 ** rng.uniform(-6, 1)
            s = np.array([(1 + delta) * s2, s2, s3])
        elif kind == 7:                     # rank one / tiny s2,s3
            s = np.array([1.0, rng.random() * 1e-3, 0.0]) if it % 16 == 7 else np.array([1.0, 0.0, 0.0])
        else:
            s2, s3 = sorted(rng.random(2), reverse=True)
            if kind == 5:
                s3 = s2
            delta = [1e-6, 1e-4, 1e-2, 1.0, 10.0, 10 ** rng.uniform(-6, 1)][kind]
            s = np.array([(1 + delta) * (s2 + s3), s2, s3])
        s = s / np.linalg.norm(s)
        trD = s.sum()
        cstar = s[0] / trD
        floor = 2 * cstar - 1
        nX, nY = int(rng.integers(1, 8)), int(rng.integers(1, 13))
        PA = [random_povm(rng) for _ in range(nX)]
        PB = [random_povm(rng) for _ in range(nY)]
        FA = [frame_of(P, s, 'A', rng) for P in PA]
        FB = [frame_of(P, s, 'B', rng) for P in PB]
        try:
            sel, kinds = construct(FA + FB, rng)
            assert all(k == 'strict' for k in kinds)
        except Exception as e:  # noqa
            worst['failures'] += 1
            fails.append(dict(it=it, s=list(s), err=str(e)))
            continue
        selA, selB = sel[:nX], sel[nX:]
        cs = [cvals([f for _, f in fr])[k] for fr, k in zip(FA + FB, sel)]
        pmin, imin = evaluate(s, PA, PB, FA, FB, selA, selB)
        ok = (pmin > 0) and (imin >= floor - 1e-12) and (min(cs) >= cstar - 1e-12)
        if not ok:
            worst['failures'] += 1
            fails.append(dict(it=it, s=list(s), pmin=pmin, imin=imin, floor=floor))
        worst['n'] += 1
        worst['min_born'] = min(worst['min_born'], pmin)
        worst['min_ratio_inner_over_floor'] = min(worst['min_ratio_inner_over_floor'],
                                                  imin / floor if floor > 0 else np.inf)
        worst['min_sel_c_minus_cstar'] = min(worst['min_sel_c_minus_cstar'], min(cs) - cstar)
        kk = worst['spectra_kinds'].setdefault(str(kind), dict(n=0, min_ratio=np.inf, min_born=np.inf,
                                                                min_c_minus_cstar=np.inf))
        kk['n'] += 1
        kk['min_ratio'] = min(kk['min_ratio'], imin / floor if floor > 0 else np.inf)
        kk['min_born'] = min(kk['min_born'], pmin)
        kk['min_c_minus_cstar'] = min(kk['min_c_minus_cstar'], min(cs) - cstar)
    worst['kind_legend'] = {'0': 'delta=1e-6', '1': 'delta=1e-4', '2': 'delta=1e-2', '3': 'delta=1',
                            '4': 'delta=10', '5': 's2=s3, delta=1e-6..10', '6': 's3=0, s1=(1+delta)s2',
                            '7': 'rank one (1,0,0) or (1,<1e-3,0)'}
    worst['fail_examples'] = fails[:5]
    return worst


# ------------------------------------------------------------------ LP frames
def lp_frame(target2, s1, rng, n_cand=48, s3zero=False):
    """Unit transverse u_k in C^2 and weights w_k >= 0 with
    sum w = s1, sum w u = 0, sum w u u^dag = target2 (2x2 diag).  Vertex of a random LP
    -> generic, no antipodal pairing.  Returns (w, U) or None."""
    if s3zero:
        th = rng.uniform(0, 2 * np.pi, n_cand)
        U = np.stack([np.exp(1j * th), np.zeros(n_cand)], axis=1)
    else:
        Z = rng.normal(size=(n_cand, 2)) + 1j * rng.normal(size=(n_cand, 2))
        U = Z / np.linalg.norm(Z, axis=1, keepdims=True)
    rows, rhs = [], []
    rows.append(np.ones(n_cand)); rhs.append(s1)
    for j in range(2):
        rows.append(U[:, j].real); rhs.append(0.0)
        rows.append(U[:, j].imag); rhs.append(0.0)
    rows.append(np.abs(U[:, 0]) ** 2); rhs.append(target2[0])
    rows.append(np.abs(U[:, 1]) ** 2); rhs.append(target2[1])
    off = U[:, 0] * U[:, 1].conj()
    rows.append(off.real); rhs.append(0.0)
    rows.append(off.imag); rhs.append(0.0)
    Aeq, beq = np.array(rows), np.array(rhs)
    res = linprog(rng.random(n_cand), A_eq=Aeq, b_eq=beq,
                  bounds=[(0, None)] * n_cand, method='highs')
    if res.status != 0:
        return None
    w = res.x
    keep = w > 1e-10
    # polish on the support (vertex -> square-ish system) to ~1e-15 residual
    wk, *_ = np.linalg.lstsq(Aeq[:, keep], beq, rcond=None)
    if np.any(wk <= 0) or np.abs(Aeq[:, keep] @ wk - beq).max() > 1e-12:
        return None
    return wk, U[keep]


def tied_frame_generic(s, rng):
    """Vectors v = sqrt(w)(1,u)/sqrt2 * 2^0.5 ... with |v1|^2 = |v|^2/2 and sum v v^dag = D."""
    for _ in range(50):
        out = lp_frame(np.array([s[1], s[2]]), s[0], rng, s3zero=(s[2] == 0))
        if out is None:
            continue
        w, U = out
        # v = a (1, u) with |a|^2 = w  ->  |v1|^2 = w, |v|^2 = 2w
        ph = np.exp(1j * rng.uniform(0, 2 * np.pi, len(w)))
        V = (np.sqrt(w) * ph)[:, None] * np.concatenate([np.ones((len(w), 1)), U], axis=1)
        if np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-9):
            return V
    return None


def tied_frame_pm(s, rng):
    """Track-style +- paired tied frame (independent re-implementation)."""
    K = int(rng.integers(2, 6))
    Om = haar_isometry(K, 2, rng)
    Y = np.array([np.sqrt(s[1]), np.sqrt(s[2])])[None, :] * Om.conj()
    rows = []
    for y in Y:
        ny = np.linalg.norm(y)
        if ny < 1e-12:
            continue
        rows.append(np.concatenate([[ny], y]) / np.sqrt(2))
        rows.append(np.concatenate([[ny], -y]) / np.sqrt(2))
    V = np.array(rows, dtype=complex)
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-10)
    return V


def balanced_frame_generic(s, rng):
    """All vectors with normalized overlap exactly c* = s1/trD (needs s1 >= s2+s3)."""
    rho2 = (s[1] + s[2]) / s[0]
    out = None
    for _ in range(50):
        out = lp_frame(np.array([s[1], s[2]]) / rho2, s[0], rng, s3zero=(s[2] == 0))
        if out is not None:
            break
    if out is None:
        return None
    w, U = out
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, len(w)))
    V = (np.sqrt(w) * ph)[:, None] * np.concatenate([np.ones((len(w), 1)), np.sqrt(rho2) * U], axis=1)
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-9)
    return V


def perturb_frame(V, s, eps, rng):
    """Frame near V still resolving D exactly (s3 > 0): polar-project the isometry."""
    Dmh = 1 / np.sqrt(s)
    Q = (V * Dmh[None, :]).conj()                 # K x 3 isometry: rows conj(D^-1/2 v)
    Qp = Q + eps * (rng.normal(size=Q.shape) + 1j * rng.normal(size=Q.shape))
    Uu, _, Vh = np.linalg.svd(Qp, full_matrices=False)
    Qp = Uu @ Vh
    Vn = Qp.conj() * np.sqrt(s)[None, :]
    assert np.allclose(Vn.T @ Vn.conj(), np.diag(s), atol=1e-10)
    return Vn


def povm_from_frame(V, s, party):
    """Rank-one POVM whose filtered frame is V; completes with |3><3| if s3 = 0."""
    eff = []
    pos = s > 0
    for v in V:
        a = np.zeros(3, dtype=complex)
        a[pos] = v[pos] / np.sqrt(s[pos])
        alpha = a.conj() if party == 'A' else a
        eff.append(np.outer(alpha, alpha.conj()))
    if not pos.all():
        E = np.zeros((3, 3), complex)
        for i in np.where(~pos)[0]:
            E[i, i] = 1
        eff.append(E)
    assert np.allclose(sum(eff), np.eye(3), atol=1e-9), np.abs(sum(eff) - np.eye(3)).max()
    return eff


# ------------------------------------------------------------------ P2
def part2(rng, n_inst):
    """near-balanced strict frames with adversarial cross pairing; Born end-to-end."""
    res = dict(n=0, failures=0, min_ratio=np.inf, max_ratio_seen=0.0, min_born=np.inf,
               by_delta={})
    for it in range(n_inst):
        delta = [1e-4, 1e-3, 1e-2, 1e-1, 1.0][it % 5]
        s2, s3 = sorted(rng.random(2), reverse=True)
        s = np.array([(1 + delta) * (s2 + s3), s2, s3])
        s = s / np.linalg.norm(s)
        cstar = s[0] / s.sum()
        floor = 2 * cstar - 1
        nX, nY = int(rng.integers(1, 5)), int(rng.integers(1, 6))
        VA = [balanced_frame_generic(s, rng) for _ in range(nX)]
        if any(V is None for V in VA):
            continue
        VA = [perturb_frame(V, s, 10 ** rng.uniform(-9, -4), rng) for V in VA]
        # Bob: transverse parts negated (still resolves D), plus perturbation
        VB = []
        for y in range(nY):
            V0 = VA[y % nX].copy()
            V0[:, 1:] *= -1
            VB.append(perturb_frame(V0, s, 10 ** rng.uniform(-9, -4), rng))
        PA = [povm_from_frame(V, s, 'A') for V in VA]
        PB = [povm_from_frame(V, s, 'B') for V in VB]
        FA = [frame_of(P, s, 'A', rng) for P in PA]
        FB = [frame_of(P, s, 'B', rng) for P in PB]
        sel, kinds = construct(FA + FB, rng)
        pmin, imin = evaluate(s, PA, PB, FA, FB, sel[:nX], sel[nX:])
        ratio = imin / floor
        ok = pmin > 0 and imin >= floor - 1e-12
        res['n'] += 1
        res['failures'] += int(not ok)
        res['min_ratio'] = min(res['min_ratio'], ratio)
        res['min_born'] = min(res['min_born'], pmin)
        d = res['by_delta'].setdefault(str(delta), dict(n=0, min_ratio=np.inf, min_born=np.inf))
        d['n'] += 1
        d['min_ratio'] = min(d['min_ratio'], ratio)
        d['min_born'] = min(d['min_born'], pmin)
    return res


# ------------------------------------------------------------------ P3
def part3(rng, n_inst):
    res = dict(n=0, failures=0, naive_failures=0, wrongsign_failures=0, n_wrongsign=0,
               min_inner=np.inf, min_born=np.inf, by_rule={}, n_s3zero=0, n_generic=0, n_pm=0,
               n_mixed=0)
    for it in range(n_inst):
        if it % 7 == 0:
            s = np.array([1.0, 1.0, 0.0]); res['n_s3zero'] += 1
        elif it % 7 == 1:
            s = np.array([2.0, 1.0, 1.0])
        else:
            s2, s3 = sorted(rng.random(2), reverse=True)
            s = np.array([s2 + s3, s2, s3])
        s = s / np.linalg.norm(s)
        s[0] = s[1] + s[2]                          # exact tie (re-impose after scaling)
        s = s / np.sqrt(np.sum(s ** 2))
        generic = bool(it % 2)
        maker = tied_frame_generic if generic else tied_frame_pm
        res['n_generic' if generic else 'n_pm'] += 1
        nX, nY = int(rng.integers(1, 6)), int(rng.integers(1, 9))
        VA = []
        for _ in range(nX):
            V = maker(s, rng)
            if V is None:
                break
            VA.append(V)
        if len(VA) < nX:
            continue
        VB = []
        for y in range(nY):
            if y < nX and rng.random() < 0.7:      # adversarial: Bob = Alice with u -> -u
                V0 = VA[y].copy(); V0[:, 1:] *= -1
                VB.append(V0)
            else:
                V = maker(s, rng)
                if V is None:
                    V = VA[0].copy(); V[:, 1:] *= -1
                VB.append(V)
        PA = [povm_from_frame(V, s, 'A') for V in VA]
        PB = [povm_from_frame(V, s, 'B') for V in VB]
        mixed = (it % 3 == 0) and s[2] > 0
        if mixed:                                   # add random (generically strict) inputs
            res['n_mixed'] += 1
            PA += [random_povm(rng) for _ in range(int(rng.integers(1, 3)))]
            PB += [random_povm(rng) for _ in range(int(rng.integers(1, 3)))]
        # rank-one refinement: tied frames must NOT be re-mixed (a random unitary mixing
        # of a rank-one effect is trivial; for rank-one effects refine_random returns the
        # vector up to phase), random inputs get random refinements
        FA = [frame_of(P, s, 'A', rng) for P in PA]
        FB = [frame_of(P, s, 'B', rng) for P in PB]
        frames = FA + FB
        nXa = len(PA)
        # negative control 1: naive first-index argmax of rounded c
        nv = [int(np.argmax(np.round(cvals([f for _, f in fr]), 9))) for fr in frames]
        pn, _ = evaluate(s, PA, PB, FA, FB, nv[:nXa], nv[nXa:])
        res['naive_failures'] += int(pn < 1e-12)
        for rule in ('argmax', 'minpos', 'randpos'):
            for fmode in ('random', 'neardegenerate'):
                sel, kinds = construct(frames, rng, rule=rule, fmode=fmode)
                pmin, imin = evaluate(s, PA, PB, FA, FB, sel[:nXa], sel[nXa:])
                ok = pmin > 1e-15 and imin > 1e-12
                key = rule + '/' + fmode
                d = res['by_rule'].setdefault(key, dict(n=0, failures=0, min_inner=np.inf, min_born=np.inf))
                d['n'] += 1
                d['failures'] += int(not ok)
                d['min_inner'] = min(d['min_inner'], imin)
                d['min_born'] = min(d['min_born'], pmin)
                res['failures'] += int(not ok)
                res['min_inner'] = min(res['min_inner'], imin)
                res['min_born'] = min(res['min_born'], pmin)
        # negative control 2: violate the rule (pick f<0 in Bob's adversarial copy)
        sel, kinds = construct(frames, rng)
        tiedA = [x for x in range(nXa) if kinds[x] == 'tied']
        if tiedA and len(VB) and VB[0].shape == VA[0].shape and np.allclose(-VB[0][:, 1:], VA[0][:, 1:]) \
                and kinds[nXa] == 'tied' and kinds[0] == 'tied':
            # Bob input 0 is Alice input 0 with u -> -u: choose Bob's copy of Alice's selection
            fa = FA[0][sel[0]][1]
            ua = fa[1:] / fa[0]
            cand = [k for k, (_, f) in enumerate(FB[0]) if np.allclose(f[1:] / f[0], -ua, atol=1e-8)]
            if cand:
                sel2 = list(sel); sel2[nXa] = cand[0]
                pw, iw = evaluate(s, PA, PB, FA, FB, sel2[:nXa], sel2[nXa:])
                res['n_wrongsign'] += 1
                res['wrongsign_failures'] += int(pw < 1e-12)
        res['n'] += 1
    return res


def main():
    t0 = time.time()
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261206
    n1 = int(sys.argv[2]) if len(sys.argv) > 2 else 800
    rng = np.random.default_rng(seed)
    out = dict(seed=seed)
    path = os.path.join(HERE, 'results', 'indep_stress_%d.json' % seed)
    out['P1_strict_random_end_to_end'] = part1(rng, n1)
    print('P1', out['P1_strict_random_end_to_end'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['P2_near_balanced_adversarial_end_to_end'] = part2(rng, n1 // 2)
    print('P2', out['P2_near_balanced_adversarial_end_to_end'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['P3_tie_end_to_end'] = part3(rng, n1 // 2)
    print('P3', out['P3_tie_end_to_end'], flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
