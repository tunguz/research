#!/usr/bin/env python3
"""Shared tools for testing the two Schmidt-spectrum conditions of followup/README.md.

Conventions (re-derived in REPORT.md):
  state |psi> = sum_i s_i |ii>, s_1 >= s_2 >= s_3 >= 0 (amplitudes), D = diag(s).
  Alice rank-one effect alpha alpha^dag, Bob rank-one effect beta beta^dag.
  <alpha (x) beta | psi> = sum_i s_i conj(alpha_i) conj(beta_i), so
  p = |sum_i s_i alpha_i beta_i|^2 = |u_B^dag u_A|^2 with
      u_A = D^{1/2} conj(alpha),  u_B = D^{1/2} beta.
  Each filtered frame resolves D:  sum u u^dag = D (for both parties).

A "game instance" here is: state s, Alice POVMs (list of lists of PSD 3x3
matrices), Bob POVMs.  Rank-one refinement keeps the coarse outcome label.
"""
import numpy as np

EPS_ZERO = 1e-13


# ---------------------------------------------------------------- states / POVMs
def normalize_s(s):
    s = np.sort(np.asarray(s, dtype=float))[::-1]
    return s / np.linalg.norm(s)


def psi_vector(s):
    """|psi> = sum_i s_i |i>|i> as a 9-vector (index 3*i + j)."""
    v = np.zeros(9, dtype=complex)
    for i in range(3):
        v[3 * i + i] = s[i]
    return v


def random_isometry(K, d, rng):
    """K x d matrix W with W^dag W = I_d (Haar-like via QR)."""
    Z = rng.normal(size=(K, d)) + 1j * rng.normal(size=(K, d))
    Q, R = np.linalg.qr(Z)
    Q = Q * (np.diag(R) / np.abs(np.diag(R)))
    return Q[:, :d]


def random_povm(n_out, rng, max_rank=2, zero_prob=0.0):
    """Random POVM on C^3 with n_out elements; element ranks in 1..max_rank.

    Built from a random isometry C^3 -> C^K by grouping rows; an element may be
    forced to zero with probability zero_prob (zero effects are allowed in POVMs).
    """
    ranks = []
    for _ in range(n_out):
        if rng.random() < zero_prob:
            ranks.append(0)
        else:
            ranks.append(int(rng.integers(1, max_rank + 1)))
    if sum(ranks) < 3:  # need at least 3 rows for a C^3 isometry
        ranks[0] += 3 - sum(ranks)
    K = sum(ranks)
    W = random_isometry(K, 3, rng)
    effects, row = [], 0
    for r in ranks:
        E = np.zeros((3, 3), dtype=complex)
        for _ in range(r):
            a = W[row, :].conj().reshape(3, 1)  # column vector; sum a a^dag = W^dag W = I
            E += a @ a.conj().T
            row += 1
        effects.append(E)
    return effects


def random_basis_povm(rng):
    U = random_isometry(3, 3, rng)
    return [np.outer(U[:, k], U[:, k].conj()) for k in range(3)]


def povm_ok(effects, tol=1e-10):
    S = sum(effects)
    return np.allclose(S, np.eye(3), atol=tol) and all(
        np.linalg.eigvalsh((E + E.conj().T) / 2).min() > -tol for E in effects)


# ---------------------------------------------------------------- refinement & filtering
def refine(effects, tol=1e-12):
    """Rank-one refinement: list of (coarse_label, vector alpha) with sum alpha alpha^dag = sum effects."""
    out = []
    for lab, E in enumerate(effects):
        w, V = np.linalg.eigh((E + E.conj().T) / 2)
        for k in range(3):
            if w[k] > tol:
                out.append((lab, np.sqrt(w[k]) * V[:, k]))
    return out


def filtered_frame(effects, s, party):
    """Filtered frame (labels, vectors u) for one input.  party in {'A','B'}."""
    Dh = np.sqrt(np.asarray(s, dtype=float))
    labs, vecs = [], []
    for lab, a in refine(effects):
        u = Dh * (a.conj() if party == 'A' else a)
        if np.linalg.norm(u) > EPS_ZERO:  # drop zero filtered vectors
            labs.append(lab)
            vecs.append(u)
    return labs, np.array(vecs)


def quantum_prob(s, EA, EB):
    psi = psi_vector(s)
    return float(np.real(psi.conj() @ np.kron(EA, EB) @ psi))


# ---------------------------------------------------------------- constructions
def overlaps_axis(vecs, e):
    """normalized squared overlaps |e^dag v|^2 / |v|^2 for rows v of vecs."""
    num = np.abs(vecs @ e.conj()) ** 2
    return num / np.sum(np.abs(vecs) ** 2, axis=1)


def select_triangle(frames, tie_tol=1e-9, rng=None):
    """Construction of README (i) incl. tie-breaking.

    frames: list of arrays (rows = filtered vectors) for ALL inputs (both parties).
    Returns list of selected row indices, plus diagnostics.  Raises if some frame
    has max overlap < 1/2 - tie_tol (then s1 > s2 + s3 fails and the construction
    does not apply).
    """
    if rng is None:
        rng = np.random.default_rng(0)
    e1 = np.array([1, 0, 0], dtype=complex)
    sel, kinds, tied = [None] * len(frames), [None] * len(frames), []
    for x, V in enumerate(frames):
        c = overlaps_axis(V, e1)
        k = int(np.argmax(c))
        if c[k] > 0.5 + tie_tol:
            sel[x], kinds[x] = k, 'strict'
        elif c[k] >= 0.5 - tie_tol:
            tied.append(x)
            kinds[x] = 'tied'
        else:
            raise ValueError("frame %d has max overlap %.12f < 1/2" % (x, c[k]))
    if tied:
        # transverse vectors u = (v2, v3)/v1 for all vectors of tied frames
        T = []
        for x in tied:
            V = frames[x]
            T.append(V[:, 1:] / V[:, :1])
        allT = np.concatenate(T, axis=0)
        # real linear functional on C^2 = R^4, nonzero on every transverse vector
        for _ in range(1000):
            f = rng.normal(size=4)
            vals = allT.real @ f[:2] + allT.imag @ f[2:]
            if np.min(np.abs(vals)) > 1e-9:
                break
        else:
            raise RuntimeError("no functional found")
        for x, Tx in zip(tied, T):
            vals = Tx.real @ f[:2] + Tx.imag @ f[2:]
            # among positive values pick the largest (any positive one works)
            k = int(np.argmax(vals))
            if vals[k] <= 0:
                raise RuntimeError("tied frame without positive functional value (mean-zero violated?)")
            sel[x] = k
    return sel, kinds


def naive_tied_selection(frames):
    """Pick argmax overlap with e1 (first index on ties): what fails without the tie-break."""
    e1 = np.array([1, 0, 0], dtype=complex)
    return [int(np.argmax(np.round(overlaps_axis(V, e1), 12))) for V in frames]


def qubit_ray(n):
    """unit c in C^2 with Bloch vector n (n_z >= 0 allowed anywhere)."""
    n = np.asarray(n, dtype=float)
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def hemisphere_grid(N, rotate=0.0):
    """N equal-area points on the closed northern hemisphere (Fibonacci in z, uniform weights).

    By Archimedes, n_z is uniform on [0,1] for the uniform hemisphere measure, so
    z_k = (k+1/2)/N with golden-angle azimuths is a quasi-uniform equal-weight rule.
    """
    k = np.arange(N)
    z = (k + 0.5) / N
    ga = np.pi * (3 - np.sqrt(5))
    ph = rotate + ga * k
    r = np.sqrt(1 - z ** 2)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def bloch_data(V):
    """p_i, p_i h_i (Bloch, unnormalized), q_i for rows of V (filtered frame)."""
    w1, w2 = V[:, 0], V[:, 1]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    ph = np.stack([2 * np.real(w1 * np.conj(w2)), 2 * np.imag(np.conj(w1) * w2),
                   np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(V[:, 2]) ** 2
    return p, ph, q


def good_matrix(V, grid):
    """margin[g] = max_i (p_i n.h_i - q_i) over outcomes; n bad iff margin <= 0.

    p_i n.h_i > q_i  <=>  outcome i has normalized squared overlap > 1/2 with (c(n),0).
    """
    p, ph, q = bloch_data(V)
    M = grid @ ph.T - q[None, :]
    return M.max(axis=1)


def bad_measure(V, grid):
    return float(np.mean(good_matrix(V, grid) <= 0))


def select_hemisphere(frames, grid):
    """Construction of README (ii): a common qubit ray n good for every frame.

    Returns (selection, n, margin) or (None, None, best_margin) if no grid point works.
    Selection picks, for each frame, the outcome with the largest overlap with (c(n),0).
    """
    margins = np.stack([good_matrix(V, grid) for V in frames], axis=1)  # G x m
    worst = margins.min(axis=1)
    g = int(np.argmax(worst))
    if worst[g] <= 0:
        return None, None, float(worst[g])
    n = grid[g]
    e = np.concatenate([qubit_ray(n), [0]])
    sel = [int(np.argmax(overlaps_axis(V, e))) for V in frames]
    return sel, n, float(worst[g])


def cross_inner_min(framesA, framesB, selA, selB):
    """min over Alice/Bob input pairs of normalized |u_B^dag u_A|."""
    best = np.inf
    for VA, ka in zip(framesA, selA):
        ua = VA[ka] / np.linalg.norm(VA[ka])
        for VB, kb in zip(framesB, selB):
            ub = VB[kb] / np.linalg.norm(VB[kb])
            best = min(best, abs(np.vdot(ub, ua)))
    return best


def all_inner_min(frames, sel):
    best = np.inf
    U = [V[k] / np.linalg.norm(V[k]) for V, k in zip(frames, sel)]
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            best = min(best, abs(np.vdot(U[i], U[j])))
    return best
