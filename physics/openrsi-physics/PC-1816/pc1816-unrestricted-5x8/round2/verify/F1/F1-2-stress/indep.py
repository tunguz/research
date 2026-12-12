#!/usr/bin/env python3
"""Independent re-implementation (verifier F1-2-stress) of the pairwise
incompatibility test used for the clique lower bounds of claim F1-2.

Configuration rebuilt from scratch: standard basis + diag(1,1,zeta^b) F,
b = 0..5 (zeta = e^{2 pi i/6}, F the 3x3 Fourier matrix), steered rays =
complex conjugates of the measurement vectors.  The kit's ray list is only
used to (a) check that it is the same configuration and (b) translate the
kit's word indices (product order over the kit's setting/outcome order).

Pair test (words w, w'):  generators hitting both words are
  lines  v = perp(a, a')   for a in w, a' in w' non-parallel,
  planes PSD(a^perp)       for a ray a shared by w and w'.
G is in the cone iff no Hermitian Z separates.  We solve the DUAL SDP
   min <Z, G>  s.t.  v^* Z v >= 0 (lines), U_a^* Z U_a >= 0 (planes), ||Z||_F <= 1
(optimum = -dist_F(G, cone)), then robustify the separator:
   delta = max(0, -min generator value),  Z' = Z + delta I,
   cert = <Z', G> = <Z, G> + delta Tr G.
cert < 0 with |cert| >> 1e-12 is a floating-point-robust incompatibility
certificate (Z' is dual-feasible up to rounding of ~1e-15 in each check).
"""
import itertools
import os
import sys
import numpy as np

W3 = np.exp(2j * np.pi / 3)
Z6 = np.exp(2j * np.pi / 6)


def my_bases():
    F = np.array([[W3 ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    return [np.eye(3, dtype=complex)] + [np.diag([1, 1, Z6 ** b]) @ F for b in range(6)]


def my_rays():
    return [[np.conj(B[:, k]) for k in range(3)] for B in my_bases()]


IU = [(0, 1), (0, 2), (1, 2)]


def hv(M):
    v = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    v += [np.sqrt(2) * M[i, j].real for i, j in IU]
    v += [np.sqrt(2) * M[i, j].imag for i, j in IU]
    return np.array(v, dtype=float)


def vh(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(IU):
        z = (v[3 + k] + 1j * v[6 + k]) / np.sqrt(2)
        M[i, j] = z
        M[j, i] = np.conj(z)
    return M


def same_ray(a, b, tol=1e-9):
    return abs(abs(np.vdot(a, b)) - 1) < tol


def perp(a, b):
    c = np.conj(np.cross(a, b))
    return c / np.linalg.norm(c)


def plane_basis(a):
    _, _, v = np.linalg.svd(a.conj()[None, :])
    U = np.array([v[1].conj(), v[2].conj()]).T
    assert np.allclose(U.conj().T @ a, 0, atol=1e-12)
    return U


class Indep:
    def __init__(self, kit_alice=None):
        """kit_alice: list of settings (lists of 3 steered rays) in the kit's
        order.  If given, map each kit slot to one of my rays (checks equality
        of configurations up to relabelling and phases)."""
        mine = my_rays()
        if kit_alice is None:
            self.rays = mine
        else:
            assert len(kit_alice) == 7
            used = set()
            self.rays = []
            for x, B in enumerate(kit_alice):
                hit = None
                for beta, MB in enumerate(mine):
                    if beta in used:
                        continue
                    ks = []
                    for a in B:
                        k = [k for k in range(3) if same_ray(np.asarray(a) / np.linalg.norm(a), MB[k], 1e-9)]
                        ks.append(k[0] if k else None)
                    if None not in ks and len(set(ks)) == 3:
                        hit = (beta, ks)
                        break
                assert hit is not None, 'kit setting %d is not one of my seven bases' % x
                used.add(hit[0])
                self.rays.append([mine[hit[0]][k] for k in hit[1]])
            self.kit_to_mine = None
        self.m = 7
        self.words = list(itertools.product(range(3), repeat=7))
        self._pb = {}

    def word_rays(self, i):
        w = self.words[i]
        return [self.rays[x][w[x]] for x in range(7)]

    def pair_gens(self, i, j):
        R1, R2 = self.word_rays(i), self.word_rays(j)
        lines, planes = [], []
        for a in R1:
            for b in R2:
                if same_ray(a, b):
                    if not any(same_ray(a, p) for p in planes):
                        planes.append(a)
                else:
                    v = perp(a, b)
                    if not any(same_ray(v, u) for u in lines):
                        lines.append(v)
        return lines, planes

    def gens_rows(self, lines, planes):
        Lrows = np.array([hv(np.outer(v, v.conj())) for v in lines]) if lines else np.zeros((0, 9))
        Pblocks = []
        for a in planes:
            U = plane_basis(a)
            u1, u2 = U[:, 0], U[:, 1]
            A = np.outer(u2, u1.conj())          # q = u1^* Z u2 = Tr(Z A)
            rows = [hv(np.outer(u1, u1.conj())), hv(np.outer(u2, u2.conj())),
                    hv((A + A.conj().T) / 2), hv((A - A.conj().T) / 2j)]
            Pblocks.append((U, np.array(rows)))
        return Lrows, Pblocks


def dual_sep(Lrows, Pblocks, G):
    """min <Z,G> s.t. dual-cone constraints, ||Z||_F <= 1.  Returns
    (status, value, cert, delta, z)."""
    import clarabel
    from scipy import sparse
    g = hv(G)
    A_list, b_list, cones = [], [], []
    if len(Lrows):
        A_list.append(-Lrows)
        b_list.append(np.zeros(len(Lrows)))
        cones.append(clarabel.NonnegativeConeT(len(Lrows)))
    for U, rows in Pblocks:
        p, r, re, im = rows
        S = np.array([p + r, p - r, 2 * re, 2 * im])
        A_list.append(-S)
        b_list.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    A4 = np.zeros((10, 9))
    A4[1:, :] = -np.eye(9)
    A_list.append(A4)
    b_list.append(np.concatenate([[1.0], np.zeros(9)]))
    cones.append(clarabel.SecondOrderConeT(10))
    A = sparse.csc_matrix(np.vstack(A_list))
    b = np.concatenate(b_list)
    P = sparse.csc_matrix((9, 9))
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-11
    st.tol_gap_rel = 1e-11
    st.tol_feas = 1e-11
    sol = clarabel.DefaultSolver(P, g, A, b, cones, st).solve()
    status = str(sol.status)
    z = np.array(sol.x)
    val = float(g @ z)
    Z = vh(z)
    mins = []
    if len(Lrows):
        mins.append(float((Lrows @ z).min()))
    for U, rows in Pblocks:
        M = U.conj().T @ Z @ U
        mins.append(float(np.linalg.eigvalsh((M + M.conj().T) / 2).min()))
    delta = max(0.0, -min(mins)) if mins else 0.0
    cert = val + delta * float(np.trace(G).real)
    return status, val, cert, delta, z


def load_kit_alice():
    L = os.environ.get('LANDSCAPE', '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape')
    sys.path.insert(0, L)
    import fl_common as FL
    alice = FL.load_alice()
    from evaluator import Config
    C = Config(alice)
    return C


def G_from_json(p):
    G = np.array([[complex(*z) for z in row] for row in p['G']])
    return G / np.trace(G).real
