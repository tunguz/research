#!/usr/bin/env python3
"""Independent numerical re-check of claim C6 (condition (i) stress tests).

Written from scratch (does not import the track's frames.py / test_triangle.py).
Differences from the track's protocol:
  * POVMs: Wishart effects of rank 1..3 (plus zero effects) normalised by S^{-1/2}
    (track: grouped rows of a Haar isometry, rank <= 2).
  * Rank-one refinement: columns of E^{1/2} U for a random unitary U
    (track: eigendecomposition) -> tests decomposition independence.
  * Selection rules tested: 'max' (argmax overlap with e1) and 'any' (uniformly
    random strict-majority vector, the README's literal rule); tie-break picks a
    uniformly random vector with positive functional value (track: argmax).
  * Near-floor family: perturbations W V of balanced isometries (all vectors at
    c = s1/trD exactly) built from sign orbits, with adversarial ordering.
  * Seeds: 20261206 + family index (track: 7).
State |psi> = sum_i s_i |ii>, D = diag(s), u_A = D^1/2 conj(alpha), u_B = D^1/2 beta.
Writes results/random_games.json.
"""
import json
import os
import sys
import time
import numpy as np
from scipy.linalg import expm, sqrtm

HERE = os.path.dirname(os.path.abspath(__file__))
E1 = np.array([1, 0, 0], dtype=complex)


def psi_vec(s):
    v = np.zeros(9, dtype=complex)
    for i in range(3):
        v[4 * i] = s[i]
    return v


def born(s, EA, EB):
    p = psi_vec(s)
    return float(np.real(p.conj() @ np.kron(EA, EB) @ p))


def haar_unitary(n, rng):
    Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def wishart_povm(rng, n_out, p_zero=0.08):
    Ms = []
    for _ in range(n_out):
        if rng.random() < p_zero:
            Ms.append(np.zeros((3, 3), dtype=complex))
            continue
        r = int(rng.choice([1, 1, 1, 2, 2, 3]))
        G = (rng.normal(size=(3, r)) + 1j * rng.normal(size=(3, r))) * np.exp(rng.normal())
        Ms.append(G @ G.conj().T)
    S = sum(Ms)
    ev = np.linalg.eigvalsh(S)
    if ev.max() <= 0 or ev.min() < 1e-6 * ev.max():
        G = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Ms.append(G @ G.conj().T)
        S = sum(Ms)
    w, U = np.linalg.eigh(S)
    Smh = U @ np.diag(w ** -0.5) @ U.conj().T
    E = [Smh @ M @ Smh for M in Ms]
    E = [(X + X.conj().T) / 2 for X in E]
    assert np.allclose(sum(E), np.eye(3), atol=1e-10)
    return E


def refine_random(E, rng):
    """rank-one pieces a_k (columns of E^{1/2} U), labelled by outcome."""
    out = []
    for lab, X in enumerate(E):
        w, V = np.linalg.eigh(X)
        w = np.clip(w, 0, None)
        if w.max() < 1e-14:
            continue
        R = V @ np.diag(np.sqrt(w)) @ V.conj().T
        C = R @ haar_unitary(3, rng)
        for k in range(3):
            if np.linalg.norm(C[:, k]) > 1e-12:
                out.append((lab, C[:, k].copy()))
    return out


def frame_of(E, s, party, rng):
    pieces = refine_random(E, rng)
    labs, U = [], []
    Dh = np.sqrt(s)
    for lab, a in pieces:
        u = Dh * (a.conj() if party == 'A' else a)
        if np.linalg.norm(u) > 1e-13:
            labs.append(lab)
            U.append(u)
    U = np.array(U)
    assert np.allclose(U.T @ U.conj(), np.diag(s), atol=1e-9), "frame does not resolve D"
    return labs, U


def axis_c(U):
    return np.abs(U[:, 0]) ** 2 / np.sum(np.abs(U) ** 2, axis=1)


def construct(frames, rng, rule='max', tol=1e-9):
    """Return selected indices and kinds; tie-break by a random real functional."""
    sel, kinds, tied = [], [], []
    for x, U in enumerate(frames):
        c = axis_c(U)
        if c.max() > 0.5 + tol:
            if rule == 'max':
                k = int(np.argmax(c))
            else:
                k = int(rng.choice(np.flatnonzero(c > 0.5 + tol)))
            sel.append(k)
            kinds.append('strict')
        elif c.max() >= 0.5 - tol:
            sel.append(None)
            kinds.append('tied')
            tied.append(x)
        else:
            raise RuntimeError('frame with max c < 1/2: construction does not apply')
    if tied:
        T = np.concatenate([frames[x][:, 1:] / frames[x][:, :1] for x in tied])
        for _ in range(10000):
            f = rng.normal(size=4)
            vals = T.real @ f[:2] + T.imag @ f[2:]
            if np.abs(vals).min() > 1e-9:
                break
        else:
            raise RuntimeError('no functional')
        for x in tied:
            Tx = frames[x][:, 1:] / frames[x][:, :1]
            vals = Tx.real @ f[:2] + Tx.imag @ f[2:]
            pos = np.flatnonzero(vals > 0)
            if len(pos) == 0:
                raise RuntimeError('tied frame without positive functional value')
            sel[x] = int(rng.choice(pos))
    return sel, kinds


def nip(u, v):
    return abs(np.vdot(u, v)) / (np.linalg.norm(u) * np.linalg.norm(v))


def lemma_bound(c, d):
    return np.sqrt(c * d) - np.sqrt(max(0.0, (1 - c) * (1 - d)))


def spectrum(rng, delta, kind):
    if kind == 's3=0':
        s2, s3 = 1.0, 0.0
    elif kind == 's2=s3':
        s2 = s3 = 1.0
    else:
        s2, s3 = sorted(rng.random(2) + 1e-3, reverse=True)
    s = np.array([(1 + delta) * (s2 + s3), s2, s3])
    return s / np.linalg.norm(s)


# ------------------------------------------------------------------ family 1
def family_random_strict(n_inst, seed):
    rng = np.random.default_rng(seed)
    deltas = [1e-8, 1e-6, 1e-4, 1e-2, 0.3, 2.0]
    kinds = ['generic', 'generic', 'generic', 's2=s3', 's3=0']
    W = dict(n=0, min_csel_minus_t=np.inf, min_cross_over_floor=np.inf,
             min_cross_any=np.inf, min_any_minus_lemma=np.inf, min_born_max=np.inf,
             min_born_any=np.inf, failures=0, per_delta={})
    for it in range(n_inst):
        delta = deltas[it % len(deltas)]
        kind = kinds[(it // len(deltas)) % len(kinds)]
        s = spectrum(rng, delta, kind)
        t = s[0] / s.sum()
        floor = 2 * t - 1
        nX, nY = int(rng.integers(1, 7)), int(rng.integers(1, 12))
        A = [wishart_povm(rng, int(rng.integers(2, 9))) for _ in range(nX)]
        B = [wishart_povm(rng, int(rng.integers(2, 9))) for _ in range(nY)]
        FA = [frame_of(E, s, 'A', rng) for E in A]
        FB = [frame_of(E, s, 'B', rng) for E in B]
        frames = [U for _, U in FA] + [U for _, U in FB]
        labs = [l for l, _ in FA] + [l for l, _ in FB]
        for rule in ('max', 'any'):
            sel, kd = construct(frames, rng, rule=rule)
            assert all(k == 'strict' for k in kd)
            cs = [axis_c(U)[k] for U, k in zip(frames, sel)]
            worst_cross, worst_born, worst_gap = np.inf, np.inf, np.inf
            for x in range(nX):
                for y in range(nY):
                    ua, ub = frames[x][sel[x]], frames[nX + y][sel[nX + y]]
                    v = nip(ua, ub)
                    worst_cross = min(worst_cross, v)
                    worst_gap = min(worst_gap, v - lemma_bound(cs[x], cs[nX + y]))
                    a = labs[x][sel[x]]
                    b = labs[nX + y][sel[nX + y]]
                    worst_born = min(worst_born, born(s, A[x][a], B[y][b]))
            if worst_born <= 0 or worst_cross <= 0:
                W['failures'] += 1
            if rule == 'max':
                W['min_csel_minus_t'] = min(W['min_csel_minus_t'], min(cs) - t)
                W['min_cross_over_floor'] = min(W['min_cross_over_floor'], worst_cross / floor)
                W['min_born_max'] = min(W['min_born_max'], worst_born)
                key = '%g' % delta
                pd = W['per_delta'].setdefault(key, dict(min_csel_minus_t=np.inf,
                                                         min_cross_over_floor=np.inf, n=0))
                pd['min_csel_minus_t'] = min(pd['min_csel_minus_t'], min(cs) - t)
                pd['min_cross_over_floor'] = min(pd['min_cross_over_floor'], worst_cross / floor)
                pd['n'] += 1
            else:
                W['min_cross_any'] = min(W['min_cross_any'], worst_cross)
                W['min_any_minus_lemma'] = min(W['min_any_minus_lemma'], worst_gap)
                W['min_born_any'] = min(W['min_born_any'], worst_born)
        W['n'] += 1
    return W


# ------------------------------------------------------------------ balanced frames
def balanced_isometry(s, rng, n_dirs=2):
    """Rank-one frame (rows u_k) with sum u u^dag = D and every |u_k1|^2/|u_k|^2 = t.

    Mixture of sign orbits {(sqrt t, e2 sqrt(1-t) n2, e3 sqrt(1-t) n3)}; weights chosen
    so that the lower block equals diag(s2, s3).  Needs s2 > 0.
    """
    t = s[0] / s.sum()
    while True:
        ns = []
        for _ in range(n_dirs):
            z = rng.normal(size=2) + 1j * rng.normal(size=2)
            ns.append(z / np.linalg.norm(z))
        r = s[1] / (s[1] + s[2])
        a = np.array([abs(n[0]) ** 2 for n in ns])
        if s[2] == 0:
            ns = [np.array([np.exp(1j * rng.uniform(0, 2 * np.pi)), 0])]
            a = np.array([1.0])
        lo, hi = np.flatnonzero(a < r), np.flatnonzero(a > r)
        if s[2] > 0 and (len(lo) == 0 or len(hi) == 0):
            continue
        break
    rows, wts = [], []
    if s[2] == 0:
        pairs = [(0, 1.0)]
    else:
        i, j = lo[0], hi[0]
        lam = (a[j] - r) / (a[j] - a[i])        # lam a_i + (1-lam) a_j = r
        pairs = [(i, lam), (j, 1 - lam)]
    total = s.sum()
    for idx, lam in pairs:
        n = ns[idx]
        for e2 in (1, -1):
            for e3 in (1, -1):
                v = np.array([np.sqrt(t), e2 * np.sqrt(1 - t) * n[0], e3 * np.sqrt(1 - t) * n[1]])
                rows.append(np.sqrt(total * lam / 4) * v)
    U = np.array(rows)
    assert np.allclose(U.T @ U.conj(), np.diag(s), atol=1e-12)
    assert np.allclose(axis_c(U), t, atol=1e-12)
    return U


def perturb_frame(U, s, eps, rng):
    """u_k -> D^1/2 (W V)_k with V_k = D^{-1/2} u_k (rows), W = expm(i eps H) unitary."""
    Dmh = 1 / np.sqrt(s)
    V = U * Dmh[None, :]
    K = V.shape[0]
    H = rng.normal(size=(K, K)) + 1j * rng.normal(size=(K, K))
    H = (H + H.conj().T) / 2
    V2 = expm(1j * eps * H) @ V
    U2 = V2 * np.sqrt(s)[None, :]
    assert np.allclose(U2.T @ U2.conj(), np.diag(s), atol=1e-10)
    return U2


def family_near_floor(n_inst, seed):
    rng = np.random.default_rng(seed)
    deltas = [1e-6, 1e-3, 0.05, 0.2, 1.0, 3.0]
    epss = [0.0, 1e-6, 1e-4, 1e-2, 1e-1]
    W = dict(n=0, min_cross_over_floor=np.inf, min_cross_over_floor_eps0=np.inf,
             max_cross_over_floor_eps0=0.0, min_csel_minus_t=np.inf, min_born_ratio=np.inf,
             failures=0)
    for it in range(n_inst):
        delta = deltas[it % len(deltas)]
        eps = epss[(it // len(deltas)) % len(epss)]
        s = spectrum(rng, delta, 'generic')
        t = s[0] / s.sum()
        floor = 2 * t - 1
        nX, nY = int(rng.integers(1, 6)), int(rng.integers(1, 9))
        base = balanced_isometry(s, rng)
        FA, FB = [], []
        for x in range(nX):
            U = base if eps == 0 else perturb_frame(base, s, eps, rng)
            FA.append(U)
        for y in range(nY):
            U = base.copy()
            # adversarial ordering: flip the sign of the transverse part of the first row
            # rows 0..3 are the sign orbit (+,+),(+,-),(-,+),(-,-): put (-,-) first so the
            # first-index argmax picks the transverse-negated partner of Alice's row 0
            U = U[[3, 0, 1, 2] + list(range(4, U.shape[0]))] if eps == 0 else perturb_frame(base, s, eps, rng)
            FB.append(U)
        frames = FA + FB
        # argmax with ties broken by first index (exact ties only when eps = 0)
        sel = [int(np.argmax(np.round(axis_c(U), 12))) for U in frames]
        cs = [axis_c(U)[k] for U, k in zip(frames, sel)]
        worst = np.inf
        worst_born_ratio = np.inf
        for x in range(nX):
            for y in range(nY):
                ua, ub = frames[x][sel[x]], frames[nX + y][sel[nX + y]]
                v = nip(ua, ub)
                worst = min(worst, v)
                # Born probability of the pair from POVM effects of the two rank-one outcomes
                alpha = (ua / np.sqrt(s)).conj()
                beta = ub / np.sqrt(s)
                pb = born(s, np.outer(alpha, alpha.conj()), np.outer(beta, beta.conj()))
                worst_born_ratio = min(worst_born_ratio,
                                       pb / (floor ** 2 * np.linalg.norm(ua) ** 2 * np.linalg.norm(ub) ** 2))
        if worst <= 0:
            W['failures'] += 1
        key = 'delta=%g,eps=%g' % (delta, eps)
        pd = W.setdefault('per_case', {}).setdefault(key, dict(min_cross_minus_floor=np.inf,
                                                               min_cross_over_floor=np.inf,
                                                               min_born_ratio=np.inf, n=0))
        pd['min_cross_minus_floor'] = min(pd['min_cross_minus_floor'], worst - floor)
        pd['min_cross_over_floor'] = min(pd['min_cross_over_floor'], worst / floor)
        pd['min_born_ratio'] = min(pd['min_born_ratio'], worst_born_ratio)
        pd['n'] += 1
        W['min_cross_minus_floor_abs'] = min(W.get('min_cross_minus_floor_abs', np.inf), worst - floor)
        W['min_cross_over_floor'] = min(W['min_cross_over_floor'], worst / floor)
        if eps == 0:
            W['min_cross_over_floor_eps0'] = min(W['min_cross_over_floor_eps0'], worst / floor)
            W['max_cross_over_floor_eps0'] = max(W['max_cross_over_floor_eps0'], worst / floor)
        W['min_csel_minus_t'] = min(W['min_csel_minus_t'], min(cs) - t)
        W['min_born_ratio'] = min(W['min_born_ratio'], worst_born_ratio)
        W['n'] += 1
    return W


# ------------------------------------------------------------------ tie families
def tied_orbit_frame(s, rng, n_dirs=2, phases=False):
    """Frame resolving D = diag(s2+s3, s2, s3) with every vector exactly tied (c = 1/2)."""
    U = balanced_isometry(s, rng, n_dirs)   # at s1 = s2+s3, t = 1/2 exactly
    if phases:
        U = U * np.exp(1j * rng.uniform(0, 2 * np.pi, size=(U.shape[0], 1)))
    return U


def family_tie(n_inst, seed, mixed=False):
    rng = np.random.default_rng(seed)
    W = dict(n=0, naive_failures=0, tiebreak_failures=0, min_inner_all=np.inf,
             min_inner_cross=np.inf, kinds_seen={})
    for it in range(n_inst):
        if it % 10 == 0:
            s2, s3 = 1.0, 0.0
        elif it % 10 == 1:
            s2 = s3 = 1.0
        else:
            s2, s3 = sorted(rng.random(2) + 1e-3, reverse=True)
        s = np.array([s2 + s3, s2, s3])
        s = s / np.linalg.norm(s)
        s[0] = s[1] + s[2]          # exact tie in floating point for the selection test
        m = int(rng.integers(2, 25))
        frames = []
        for x in range(m):
            if mixed and x % 2 == 1:
                E = wishart_povm(rng, int(rng.integers(3, 7)))
                frames.append(frame_of(E, s, 'B', rng)[1])
            else:
                U = tied_orbit_frame(s, rng, n_dirs=int(rng.integers(2, 4)), phases=True)
                if (x > 0 and x % 3 == 1 and not mixed) or (mixed and x >= 2 and x % 4 == 2):
                    # copy the previous frame with the transverse part of its first row negated
                    P = frames[x - (2 if mixed else 1)].copy()
                    ov = [nip(P[0], P[k]) if k > 0 else np.inf for k in range(P.shape[0])]
                    j = int(np.argmin(ov))          # the exactly orthogonal orbit partner
                    order = [j] + [k for k in range(P.shape[0]) if k != j]
                    U = P[order]
                frames.append(U)
        # naive rule: argmax c (first index on ties)
        nv = [int(np.argmax(np.round(axis_c(U), 12))) for U in frames]
        mn = min(nip(frames[i][nv[i]], frames[j][nv[j]])
                 for i in range(m) for j in range(i + 1, m))
        if mn < 1e-12:
            W['naive_failures'] += 1
        sel, kd = construct(frames, rng, rule='max')
        for k in kd:
            W['kinds_seen'][k] = W['kinds_seen'].get(k, 0) + 1
        mn_all = min(nip(frames[i][sel[i]], frames[j][sel[j]])
                     for i in range(m) for j in range(i + 1, m))
        # treat first half as Alice, second half as Bob
        half = m // 2
        mn_cross = min(nip(frames[i][sel[i]], frames[j][sel[j]])
                       for i in range(half) for j in range(half, m))
        if mn_all <= 1e-12:
            W['tiebreak_failures'] += 1
        W['min_inner_all'] = min(W['min_inner_all'], mn_all)
        W['min_inner_cross'] = min(W['min_inner_cross'], mn_cross)
        W['n'] += 1
    return W


def main():
    t0 = time.time()
    out = {}
    path = os.path.join(HERE, 'results', 'random_games.json')
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'strict'):
        out['F1_random_strict'] = family_random_strict(900, 20261206)
        print('F1', out['F1_random_strict'], flush=True)
        json.dump(out, open(path, 'w'), indent=1, default=float)
    if which in ('all', 'floor'):
        out['F2_near_floor'] = family_near_floor(600, 20261207)
        print('F2', out['F2_near_floor'], flush=True)
        json.dump(out, open(path, 'w'), indent=1, default=float)
    if which in ('all', 'tie'):
        out['F3_tie'] = family_tie(400, 20261208, mixed=False)
        print('F3', out['F3_tie'], flush=True)
        out['F4_tie_mixed'] = family_tie(300, 20261209, mixed=True)
        print('F4', out['F4_tie_mixed'], flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=float)
    print('done', out['seconds'], flush=True)


if __name__ == '__main__':
    main()
