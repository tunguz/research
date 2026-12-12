"""Independent re-implementation (C6 stress test) for the complete set of 4 MUBs in C^3.
Alice bases: std, F, diag(1,1,w)F, diag(1,1,w^2)F  (columns are the rays).
Word w = (w_0..w_3), one outcome per basis.  At state marginal G (steering picture)
w is excludable by one Bob POVM iff G in K_w = sum_x PSD(a_{x,w_x}^perp).
We use the rays themselves (a = phi); the conjugate convention gives the conjugate
configuration, which is again a complete MUB set, so W -> conj(W) only.
"""
import itertools
import numpy as np

W3 = np.exp(2j * np.pi / 3)
F = np.array([[1, 1, 1], [1, W3, W3 ** 2], [1, W3 ** 2, W3]], dtype=complex) / np.sqrt(3)
BASES = [np.eye(3, dtype=complex), F, np.diag([1, 1, W3]) @ F, np.diag([1, 1, W3 ** 2]) @ F]
RAYS = [[B[:, j] for j in range(3)] for B in BASES]
WORDS = list(itertools.product(range(3), repeat=4))


def plane_basis(a):
    a = a / np.linalg.norm(a)
    # orthonormal basis of a^perp
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    u, s, vh = np.linalg.svd(M)
    return u[:, :2]


PLANES = [[plane_basis(RAYS[x][i]) for i in range(3)] for x in range(4)]


def herm_basis():
    """orthonormal basis (Frobenius) of traceless Hermitian 3x3 (8 elements)."""
    Bs = []
    for i in range(3):
        for j in range(i + 1, 3):
            E = np.zeros((3, 3), complex); E[i, j] = E[j, i] = 1 / np.sqrt(2); Bs.append(E)
            E = np.zeros((3, 3), complex); E[i, j] = -1j / np.sqrt(2); E[j, i] = 1j / np.sqrt(2); Bs.append(E)
    Bs.append(np.diag([1, -1, 0]).astype(complex) / np.sqrt(2))
    Bs.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(6))
    return Bs


def check_mub():
    for x in range(4):
        B = BASES[x]
        assert np.allclose(B.conj().T @ B, np.eye(3))
        for y in range(x + 1, 4):
            ov = np.abs(BASES[x].conj().T @ BASES[y]) ** 2
            assert np.allclose(ov, 1 / 3), (x, y, ov)
    return True
