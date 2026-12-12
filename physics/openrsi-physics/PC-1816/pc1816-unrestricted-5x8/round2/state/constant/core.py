#!/usr/bin/env python3
"""Track K (round 2): shared numerics for the sharpened state conditions.

Conventions (as in attack/state/inequalities, A1):
  D = diag(s1, s2, s3), s1 >= s2 >= s3 >= 0 (Schmidt amplitudes), S = s1+s2,
  Delta = s1-s2, T = s1+s2+s3.  A filtered frame of one input is a list of rows v_i in
  C^3 with sum_i v_i v_i^dag = D.  Write v_i = (w_i, gamma_i), p_i = |w_i|^2,
  q_i = |gamma_i|^2, h_i = Bloch vector of w_i.  For n on the Bloch sphere put
  e(n) = (c(n), 0) with c(n) the qubit ray of Bloch vector n.  Then
      |e(n)^dag v_i|^2 = (p_i + n.(p_i h_i))/2,   r_i(n) = |e^dag v_i|^2 / |v_i|^2.
  Bad set of a frame for a threshold function theta: {n : r_i(n) <= theta(n) for all i}.

Threshold rules and the bounds proven in the track-K proof (results.json "proof"):
  'symH' : theta = 1/2, uniform measure on the north hemisphere H      bound s3/s1
  'symF' : theta = 1/2, uniform measure on the whole sphere            bound (s3+Delta)/(2 s1)
  'asymH': theta = 1 - S/(2T), hemisphere                              bound 2 s3/s1
  'asymF': theta = 1 - s2/T, whole sphere                              bound (s1-s2+s3)/s1
  'pdF'  : theta(n) = 1 - (S+Delta n_z)/(2T), whole sphere            bound 2(s3+Delta)/Q
  'pdH'  : same theta, hemisphere                                      bound 4 s3/Q
           with Q = S + 2 Delta - Delta (s3-Delta)/T  (Q > 0 always).
"""
import numpy as np

RULES = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')


def spec(s):
    s = np.asarray(s, dtype=float)
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    return s1, s2, s3, S, Dl, T


def bound(rule, s):
    s1, s2, s3, S, Dl, T = spec(s)
    Q = S + 2 * Dl - Dl * (s3 - Dl) / T
    return {'symH': s3 / s1,
            'symF': (s3 + Dl) / (2 * s1),
            'asymH': 2 * s3 / s1,
            'asymF': (s1 - s2 + s3) / s1,
            'pdF': 2 * (s3 + Dl) / Q,
            'pdH': 4 * s3 / Q}[rule]


def is_hemi(rule):
    return rule.endswith('H')


def theta(rule, s, nz):
    s1, s2, s3, S, Dl, T = spec(s)
    if rule in ('symH', 'symF'):
        return np.full_like(nz, 0.5)
    if rule == 'asymH':
        return np.full_like(nz, 1 - S / (2 * T))
    if rule == 'asymF':
        return np.full_like(nz, 1 - s2 / T)
    if rule in ('pdF', 'pdH'):
        return 1 - (S + Dl * nz) / (2 * T)
    raise ValueError(rule)


# ------------------------------------------------------------------ grids
def sphere_grid(N, hemi, rotate=0.0):
    """Equal-area Fibonacci points: z uniform (Archimedes) on [0,1] (hemi) or [-1,1]."""
    k = np.arange(N)
    if hemi:
        z = (k + 0.5) / N
    else:
        z = -1 + (2 * k + 1) / N
    ph = rotate + np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(np.clip(1 - z ** 2, 0, None))
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


# ------------------------------------------------------------------ frames
def bloch_data(V):
    w1, w2 = V[:, 0], V[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    ph = np.stack([2 * np.real(w1 * np.conj(w2)), 2 * np.imag(np.conj(w1) * w2),
                   np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(V[:, 2]) ** 2
    return p, ph, q


def qubit_ray(n):
    th = np.arccos(np.clip(n[2], -1, 1))
    phi = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * phi) * np.sin(th / 2)])


def overlaps(V, grid):
    """r_i(n) for all grid points (rows) and frame rows (columns)."""
    p, ph, q = bloch_data(V)
    keep = (p + q) > 1e-300
    p, ph, q = p[keep], ph[keep], q[keep]
    return (p[None, :] + grid @ ph.T) / (2 * (p + q)[None, :])


def margin(V, grid, rule, s):
    """max_i r_i(n) - theta(n);  n is bad iff margin <= 0."""
    return overlaps(V, grid).max(axis=1) - theta(rule, s, grid[:, 2])


def bad_measure(V, grid, rule, s):
    return float(np.mean(margin(V, grid, rule, s) <= 0))


def structured_frame(x, K, s):
    """Complete family for the bad-set problem (cf. A1 test_hemisphere.py):
    K x 2 isometry Q -> w_i = (sqrt(s1) conj Q_i1, sqrt(s2) conj Q_i2), q = s3*softmax(t),
    each outcome doubled as (w_i, +-sqrt(q_i)) / sqrt 2 so that the frame resolves D exactly."""
    s = np.asarray(s, dtype=float)
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Qm, _ = np.linalg.qr(Z)
    W = np.array([np.sqrt(s[0]), np.sqrt(s[1])])[None, :] * Qm.conj()
    t = x[4 * K:5 * K]
    e = np.exp(t - t.max())
    q = s[2] * e / e.sum()
    rows = []
    for w, qi in zip(W, q):
        rows.append(np.concatenate([w, [np.sqrt(qi)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(qi)]]) / np.sqrt(2))
    return np.array(rows)


def frame_from_data(items, s):
    """items: list of (p, h(unit 3-vector), q).  Build a frame resolving D (doubling trick).
    Requires sum p h = (s1-s2) z, sum p = s1+s2, sum q = s3 (checked)."""
    rows = []
    for p, h, q in items:
        h = np.asarray(h, dtype=float)
        c = qubit_ray(h)
        w = np.sqrt(p) * c
        rows.append(np.concatenate([w, [np.sqrt(q)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(q)]]) / np.sqrt(2))
    V = np.array(rows)
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-12), V.T @ V.conj()
    return V


def resolves(V, s, tol=1e-10):
    return np.allclose(V.T @ V.conj(), np.diag(s), atol=tol)


def random_isometry(K, d, rng):
    Z = rng.normal(size=(K, d)) + 1j * rng.normal(size=(K, d))
    Qm, R = np.linalg.qr(Z)
    return (Qm * (np.diag(R) / np.abs(np.diag(R))))[:, :d]


def random_povm(n_out, rng, max_rank=2):
    ranks = [int(rng.integers(1, max_rank + 1)) for _ in range(n_out)]
    if sum(ranks) < 3:
        ranks[0] += 3 - sum(ranks)
    W = random_isometry(sum(ranks), 3, rng)
    eff, row = [], 0
    for r in ranks:
        E = np.zeros((3, 3), dtype=complex)
        for _ in range(r):
            a = W[row, :].conj()
            E += np.outer(a, a.conj())
            row += 1
        eff.append(E)
    return eff


def filtered_frame(effects, s, party):
    """Rank-one refinement + filtering (A1 frames.py convention): u = D^1/2 conj(a) (Alice),
    u = D^1/2 a (Bob).  Returns (coarse labels, rows)."""
    Dh = np.sqrt(np.asarray(s, dtype=float))
    labs, vecs = [], []
    for lab, E in enumerate(effects):
        w, U = np.linalg.eigh((E + E.conj().T) / 2)
        for k in range(3):
            if w[k] > 1e-12:
                a = np.sqrt(w[k]) * U[:, k]
                u = Dh * (a.conj() if party == 'A' else a)
                if np.linalg.norm(u) > 1e-13:
                    labs.append(lab)
                    vecs.append(u)
    return labs, np.array(vecs)


def povm_from_frame(V, s, party):
    Dmh = 1 / np.sqrt(np.asarray(s, dtype=float))
    out = []
    for u in V:
        a = Dmh * u
        alpha = a.conj() if party == 'A' else a
        out.append(np.outer(alpha, alpha.conj()))
    return out


def born(s, EA, EB):
    psi = np.zeros(9, dtype=complex)
    for i in range(3):
        psi[4 * i] = s[i]
    return float(np.real(psi.conj() @ np.kron(EA, EB) @ psi))


# ------------------------------------------------------------------ exact meridian integration
def exact_measure(V, rule, s, Nphi=20000):
    """Bad-set measure by exact integration along meridians (Archimedes: dA = dz dphi),
    midpoint rule in the azimuth phi only.  On the meridian n = (sin psi cos phi, sin psi sin phi,
    cos psi) each condition r_i(n) <= theta(n) reads A_i + B_i sin psi + C_i cos psi <= 0
    (theta is affine in n_z for every rule), so its sublevel set is found from closed-form roots.
    Returns the normalized measure (hemisphere or sphere, as the rule requires)."""
    hemi = is_hemi(rule)
    s1, s2, s3, S, Dl, T = spec(s)
    if rule in ('symH', 'symF'):
        th0, th1 = 0.5, 0.0
    elif rule == 'asymH':
        th0, th1 = 1 - S / (2 * T), 0.0
    elif rule == 'asymF':
        th0, th1 = 1 - s2 / T, 0.0
    else:
        th0, th1 = 1 - S / (2 * T), Dl / (2 * T)      # theta = th0 - th1 n_z
    p, ph, q = bloch_data(V)
    keep = p > 1e-300
    p, ph, q = p[keep], ph[keep], q[keep]
    psi_max = np.pi / 2 if hemi else np.pi
    total = 0.0
    phis = (np.arange(Nphi) + 0.5) * 2 * np.pi / Nphi
    # condition: p + n.ph - 2 theta (p+q) <= 0, theta = th0 - th1 cos psi
    A0 = p - 2 * th0 * (p + q)
    Cc = ph[:, 2] + 2 * th1 * (p + q)
    for phi in phis:
        Bc = ph[:, 0] * np.cos(phi) + ph[:, 1] * np.sin(phi)
        R = np.hypot(Bc, Cc)
        br = [0.0, psi_max]
        ok = R > 1e-300
        # roots of R sin(psi + d) = -A0 with d = atan2(Cc, Bc)
        d = np.arctan2(Cc[ok], Bc[ok])
        x = np.clip(-A0[ok] / R[ok], -1, 1)
        base = np.arcsin(x)
        for r1 in (base - d, np.pi - base - d):
            for sh in (-2 * np.pi, 0.0, 2 * np.pi):
                rr = r1 + sh
                br.extend(rr[(rr > 0) & (rr < psi_max)].tolist())
        br = np.unique(np.array(br))
        mid = (br[:-1] + br[1:]) / 2
        f = A0[None, :] + np.outer(np.sin(mid), Bc) + np.outer(np.cos(mid), Cc)
        bad = np.all(f <= 0, axis=1)
        total += np.sum((np.cos(br[:-1]) - np.cos(br[1:]))[bad])
    area = total * 2 * np.pi / Nphi
    return area / (2 * np.pi if hemi else 4 * np.pi)


# ------------------------------------------------------------------ admissible region (for other tracks)
def admissible(g, k, m=None):
    """Necessary conditions for a pseudo-telepathy game, from the eigenvalues g of G (any normalization;
    g_i = s_i^2).  k = number of inputs of either party (use min(|X|,|Y|) for the strongest test),
    m = |X|+|Y| (optional; T1/T3 are implied by T5/T6 since 2k <= m).  Returns dict of booleans.
      (i)  s1 < s2 + s3                               [round one, A1]
      T5   s1 (2 s1 + s3) < k (s1 - s2 + s3) T          [track K, strongest]
      T6   s1 (2 s1 + s3) < 2k s3 T                     [track K]
    with s = sqrt(sorted g, descending), T = s1 + s2 + s3."""
    s = np.sqrt(np.sort(np.clip(np.asarray(g, dtype=float), 0, None))[::-1])
    s1, s2, s3 = s
    T = s1 + s2 + s3
    out = {'i': bool(s1 < s2 + s3),
           'T5': bool(s1 * (2 * s1 + s3) < k * (s1 - s2 + s3) * T),
           'T6': bool(s1 * (2 * s1 + s3) < 2 * k * s3 * T)}
    if m is not None:
        out['T1'] = bool(s1 < m * s3)
        out['T3'] = bool(2 * s1 < m * (s1 - s2 + s3))
    out['all'] = all(out.values())
    return out
