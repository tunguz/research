#!/usr/bin/env python3
"""Independent re-implementation (verifier F1-3) of the seven-basis Fourier
configuration: standard basis + diag(1,1,zeta^b) F, b = 0..5, with steered
rays a = conj(u).  Own word enumeration, own symmetry enumeration and an own
single-word cone oracle (Clarabel called directly, shift-to-interior measure,
own orthonormal bases of a-perp).  Nothing is imported from the track.

Word cone of a word w (one ray a_x per Alice setting):
    K(w) = sum_x PSD(a_x^perp).
Oracle quantities (Tr-free, works for any Hermitian G):
    nu_w(G)  = min { t : G + t E_w in K(w) },  E_w = (7 I - sum_x a_x a_x^*)/14
               (E_w is an interior point of K(w)); G in K(w) iff nu_w(G) <= 0.
    ray_w(G0, D) = max { t : G0 + t D in K(w) }.
"""
import itertools
import os

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import clarabel
from scipy import sparse

W3 = np.exp(2j * np.pi / 3)
Z6 = np.exp(1j * np.pi / 3)


def build_bases():
    """List of 7 bases, each a list of 3 steered rays (unit vectors a = conj(u))."""
    bases = [[np.eye(3, dtype=complex)[i] for i in range(3)]]
    F = np.array([[W3 ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    for b in range(6):
        M = np.diag([1, 1, Z6 ** b]) @ F
        bases.append([np.conj(M[:, k]) for k in range(3)])
    return bases


BASES = build_bases()
M_ALICE = 7
RAYS = [a for B in BASES for a in B]                 # 21 rays, index 3*x + o
WORDS = list(itertools.product(range(3), repeat=7))   # 2187 words
NW = len(WORDS)


def perp_basis(a):
    """Orthonormal 3x2 basis of a-perp (own construction via QR)."""
    a = a / np.linalg.norm(a)
    # pick the two standard vectors least aligned with a
    idx = np.argsort(np.abs(a))[:2]
    X = np.column_stack([a] + [np.eye(3, dtype=complex)[i] for i in idx])
    Q, _ = np.linalg.qr(X)
    V = Q[:, 1:3]
    assert np.allclose(V.conj().T @ a, 0, atol=1e-12)
    assert np.allclose(V.conj().T @ V, np.eye(2), atol=1e-12)
    return V


PERP = [perp_basis(a) for a in RAYS]

IU = [(0, 1), (0, 2), (1, 2)]


def hvec(M):
    M = np.asarray(M)
    v = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    v += [np.sqrt(2) * M[i, j].real for i, j in IU]
    v += [np.sqrt(2) * M[i, j].imag for i, j in IU]
    return np.array(v, dtype=float)


def hmat(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(IU):
        z = (v[3 + k] + 1j * v[6 + k]) / np.sqrt(2)
        M[i, j] = z
        M[j, i] = np.conj(z)
    return M


_B2 = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
       np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]
# 9x4 block per ray: hvec(V B_k V^*)
RAYBLK = [np.column_stack([hvec(V @ B @ V.conj().T) for B in _B2]) for V in PERP]


def word_rays(w):
    return [3 * x + o for x, o in enumerate(w)]


def E_of(w):
    return (7 * np.eye(3) - sum(np.outer(RAYS[r], RAYS[r].conj()) for r in word_rays(w))) / 14


_SOCA = -np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], float)


def _solve(Mfull, rhs, cvec, tol=1e-11):
    """min cvec.x s.t. Mfull x = rhs (9 rows), x = (t, q_1..q_7), q_x in 2x2-Herm-PSD (SOC4)."""
    n = Mfull.shape[1]
    A1 = Mfull
    rows = [A1]
    b = [rhs]
    cones = [clarabel.ZeroConeT(9)]
    for x in range(7):
        A = np.zeros((4, n))
        A[:, 1 + 4 * x: 5 + 4 * x] = _SOCA
        rows.append(A)
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    A = sparse.csc_matrix(np.vstack(rows))
    bb = np.concatenate(b)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = tol
    st.tol_gap_rel = tol
    st.tol_feas = tol
    st.max_iter = 300
    s = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), cvec, A, bb, cones, st)
    sol = s.solve()
    return sol


def nu(w, G, tol=1e-11):
    """nu_w(G) = min t s.t. G + t E_w in K(w).  Returns (value, status, Z) where Z is the
    dual certificate (Hermitian, Z in K(w)^*, <Z,E_w> = 1, nu = -<Z,G>)."""
    rs = word_rays(w)
    E = E_of(w)
    M = np.zeros((9, 29))
    M[:, 0] = -hvec(E)
    for x, r in enumerate(rs):
        M[:, 1 + 4 * x: 5 + 4 * x] = RAYBLK[r]
    c = np.zeros(29)
    c[0] = 1.0
    sol = _solve(M, hvec(G), c, tol)
    val = sol.x[0] if sol.x is not None and len(sol.x) else np.nan
    z = np.array(sol.z[:9])
    return float(val), str(sol.status), hmat(z)


def ray_exit(w, G0, D, tol=1e-11):
    """max t s.t. G0 + t D in K(w).  Returns (value, status)."""
    rs = word_rays(w)
    M = np.zeros((9, 29))
    M[:, 0] = -hvec(D)
    for x, r in enumerate(rs):
        M[:, 1 + 4 * x: 5 + 4 * x] = RAYBLK[r]
    c = np.zeros(29)
    c[0] = -1.0
    sol = _solve(M, hvec(G0), c, tol)
    val = sol.x[0] if sol.x is not None and len(sol.x) else np.nan
    return float(val), str(sol.status)


# ---------------------------------------------------------------- symmetries
def ray_index(v, tol=1e-9):
    for s, a in enumerate(RAYS):
        if abs(abs(np.vdot(a, v)) - 1) < tol:
            return s
    return None


def enumerate_symmetries(nroot=6):
    """All maps v -> U v or v -> U conj(v), U = Pm diag(1,p2,p3) with p in nroot-th roots,
    that permute the 21 rays and map bases to bases.  Returns distinct ray permutations."""
    roots = [np.exp(2j * np.pi * k / nroot) for k in range(nroot)]
    out = {}
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for p2 in range(nroot):
            for p3 in range(nroot):
                U = Pm @ np.diag([1, roots[p2], roots[p3]])
                for cj in (False, True):
                    img = []
                    for a in RAYS:
                        t = ray_index(U @ (np.conj(a) if cj else a))
                        if t is None:
                            break
                        img.append(t)
                    if len(img) != 21:
                        continue
                    # bases to bases
                    bmap = {}
                    ok = True
                    for s, t in enumerate(img):
                        if bmap.setdefault(s // 3, t // 3) != t // 3:
                            ok = False
                            break
                    if not ok or len(set(bmap.values())) != 7:
                        continue
                    key = tuple(img)
                    if key not in out:
                        out[key] = {'U': U, 'conj': cj, 'perm': P, 'ray_perm': img}
    return list(out.values())


def act_G(s, G):
    Gc = np.conj(G) if s['conj'] else G
    return s['U'] @ Gc @ s['U'].conj().T


def word_perm(s):
    img = s['ray_perm']
    widx = {w: i for i, w in enumerate(WORDS)}
    wp = np.empty(NW, dtype=np.int64)
    for i, w in enumerate(WORDS):
        w2 = [None] * 7
        for x, o in enumerate(w):
            t = img[3 * x + o]
            w2[t // 3] = t % 3
        wp[i] = widx[tuple(w2)]
    return wp


def orbit_reps(perms):
    """Orbit representatives of the words under a list of word permutations (a group)."""
    seen = np.zeros(NW, bool)
    reps = []
    sizes = []
    for i in range(NW):
        if seen[i]:
            continue
        orb = set(int(p[i]) for p in perms)
        orb.add(i)
        for j in orb:
            seen[j] = True
        reps.append(i)
        sizes.append(len(orb))
    return reps, sizes


def stabilizer(syms, G, tol=1e-9):
    return [s for s in syms if np.linalg.norm(act_G(s, G) - G) < tol]
