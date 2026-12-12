"""Second, sympy-free implementation for claim C6 (P4 core 1).

Part 1 (exact, Fractions): Gaussian-rational arithmetic implemented here.  At N random
  rational Hermitian matrices B (any, not only PD -- the identity is polynomial) it builds
  the vertex vectors by the cross-product construction, forms the two residuals
     Ra = V20^* V21              (relation (2,0) K-perp (2,1))
     Rb = V02^* adj(B) V22       (edge (0,2)-(2,2))
  and checks  Ra == (B^2)_02,  Rb == det(B) * r2(B)  with r2 the closed form, and the
  claimed identity  d1 a02 Re r0 + d1 b02 Im r0 + Re r2 == RHS  exactly.
Part 2 (floating point, numpy): explicit vectors in C^3 realizing all relations of core 1
  except the edge (0,2)-(2,2), for random PD B with (B^2)_02 = 0; checks that the last edge's
  product is nonzero, with real part > 0 equal to RHS/(norms) as the identity predicts.
"""
import random
from fractions import Fraction as F
import numpy as np


class G:  # Gaussian rational
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = F(r), F(i)

    def __add__(s, o):
        o = o if isinstance(o, G) else G(o)
        return G(s.r + o.r, s.i + o.i)

    __radd__ = __add__

    def __neg__(s):
        return G(-s.r, -s.i)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, G) else G(o)))

    def __rsub__(s, o):
        return G(o) - s

    def __mul__(s, o):
        o = o if isinstance(o, G) else G(o)
        return G(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

    __rmul__ = __mul__

    def conj(s):
        return G(s.r, -s.i)

    def __eq__(s, o):
        o = o if isinstance(o, G) else G(o)
        return s.r == o.r and s.i == o.i

    def __repr__(s):
        return f"({s.r}+{s.i}i)"


def mat_vec(M, v):
    return [sum((M[i][j] * v[j] for j in range(3)), G(0)) for i in range(3)]


def mat_mul(A, Bm):
    return [[sum((A[i][k] * Bm[k][j] for k in range(3)), G(0)) for j in range(3)] for i in range(3)]


def cross(x, y):
    return [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]


def conjv(v):
    return [z.conj() for z in v]


def herm(x, M, y):
    My = mat_vec(M, y)
    return sum((x[i].conj() * My[i] for i in range(3)), G(0))


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def adj3(M):
    def minor(i, j):
        rows = [r for r in range(3) if r != i]
        cols = [c for c in range(3) if c != j]
        return M[rows[0]][cols[0]] * M[rows[1]][cols[1]] - M[rows[0]][cols[1]] * M[rows[1]][cols[0]]
    # adj[j][i] = cofactor(i,j)
    return [[(G(1) if (i + j) % 2 == 0 else G(-1)) * minor(j, i) for j in range(3)] for i in range(3)]


def rnd(den=7, span=9):
    return F(random.randint(-span * den, span * den), random.randint(1, den))


def part1(N=300, seed=1):
    random.seed(seed)
    e = [[G(1), G(0), G(0)], [G(0), G(1), G(0)], [G(0), G(0), G(1)]]
    bad = 0
    for t in range(N):
        d0, d1, d2 = rnd(), rnd(), rnd()
        a01, b01, a02, b02, a12, b12 = [rnd() for _ in range(6)]
        B01, B02, B12 = G(a01, b01), G(a02, b02), G(a12, b12)
        B = [[G(d0), B01, B02], [B01.conj(), G(d1), B12], [B02.conj(), B12.conj(), G(d2)]]
        A = adj3(B)
        dB = det3(B)
        assert dB.i == 0
        # sanity: B adj(B) = det(B) I
        BA = mat_mul(B, A)
        assert all(BA[i][j] == (dB if i == j else G(0)) for i in range(3) for j in range(3))
        V = {}
        V[(3, 0)], V[(3, 1)], V[(3, 2)] = e
        V[(2, 0)] = conjv(cross(mat_vec(A, e[1]), mat_vec(A, e[2])))  # edges to 31, 32
        V[(2, 1)] = conjv(cross(mat_vec(A, e[0]), mat_vec(A, e[1])))  # edges to 30, 31
        V[(1, 2)] = conjv(cross(mat_vec(A, e[0]), mat_vec(A, e[2])))  # edges to 30, 32
        V[(2, 2)] = conjv(cross(V[(2, 0)], V[(2, 1)]))                # K-perp 20, 21
        V[(1, 1)] = conjv(cross(V[(1, 2)], mat_vec(A, V[(2, 1)])))    # K-perp 12, edge 21
        V[(1, 0)] = conjv(cross(V[(1, 1)], V[(1, 2)]))                # K-perp 11, 12
        V[(0, 2)] = conjv(cross(mat_vec(A, V[(1, 0)]), mat_vec(A, e[0])))  # edges 10, 30
        I3 = [[G(1), G(0), G(0)], [G(0), G(1), G(0)], [G(0), G(0), G(1)]]
        Ra = herm(V[(2, 0)], I3, V[(2, 1)])
        Rb = herm(V[(0, 2)], A, V[(2, 2)])
        BB = mat_mul(B, B)
        r0 = BB[0][2]
        n01 = B01 * B01.conj()
        n02 = B02 * B02.conj()
        n12 = B12 * B12.conj()
        r2 = ((G(d1) * G(d1) + n01) * (G(d0 * d2) - n02) + G(d1) * B01 * B12 * B02.conj()
              - G(d0 * d1) * n12)
        # predicted scalings from the raw (un-normalised) construction:
        #   V20 = det B * B e0, V21 = det B * B e2  -> Ra = det(B)^2 * r0
        #   Rb = -det(B)^8 * r2   (V12 = -det B * B e1, V22 = -det(B)^2 adj(B) e1, ...)
        okA = Ra == dB * dB * r0
        d8 = G(1)
        for _ in range(8):
            d8 = d8 * dB
        okB = Rb == -(d8 * r2)
        m01 = F(d0 * d1) - n01.r
        lhs = d1 * a02 * r0.r + d1 * b02 * r0.i + r2.r
        rhs = (d1 * dB.r + m01 * n02.r + d1 * d2 * (n01.r + n02.r) + d0 * d2 * n01.r)
        okI = lhs == rhs
        if not (okA and okB and okI):
            bad += 1
            print("MISMATCH at sample", t, okA, okB, okI)
    print(f"part1: {N} random rational Hermitian B, mismatches = {bad}")
    return bad == 0


def part2(N=200, seed=7):
    rng = np.random.default_rng(seed)
    worst_used = 0.0
    min_ratio, max_ratio = np.inf, -np.inf
    n_done = 0
    while n_done < N:
        d = rng.uniform(0.2, 3.0, 3)
        B01 = complex(*rng.normal(size=2)) * 0.5
        B12 = complex(*rng.normal(size=2)) * 0.5
        B02 = -B01 * B12 / (d[0] + d[2])          # forces (B^2)_02 = 0
        B = np.array([[d[0], B01, B02], [np.conj(B01), d[1], B12], [np.conj(B02), np.conj(B12), d[2]]])
        w_, U = np.linalg.eigh(B)
        if w_.min() <= 1e-3:
            continue
        n_done += 1
        Binv = np.linalg.inv(B)
        adjB = np.linalg.det(B).real * Binv
        Bm12 = U @ np.diag(w_ ** -0.5) @ U.conj().T  # B^{-1/2}; actual vectors s = B^{-1/2} v
        e = np.eye(3)
        V = {(3, j): e[:, j].astype(complex) for j in range(3)}
        V[(2, 0)] = B @ e[:, 0]
        V[(2, 1)] = B @ e[:, 2]
        V[(2, 2)] = adjB @ e[:, 1]
        V[(1, 2)] = B @ e[:, 1]
        V[(1, 1)] = np.array([d[1], -np.conj(B01), 0])
        V[(1, 0)] = np.conj(np.cross(V[(1, 1)], V[(1, 2)]))
        w = np.cross(V[(1, 0)], e[:, 0])
        V[(0, 2)] = B @ np.conj(w)
        # complete setting 0 K-orthonormally (K-product = standard product of coordinates)
        q = V[(0, 2)] / np.linalg.norm(V[(0, 2)])
        M = np.column_stack([q, rng.normal(size=3) + 1j * rng.normal(size=3),
                             rng.normal(size=3) + 1j * rng.normal(size=3)])
        Q, _ = np.linalg.qr(M)
        V[(0, 0)], V[(0, 1)] = Q[:, 1], Q[:, 2]
        S = {k: Bm12 @ (v / np.linalg.norm(v)) for k, v in V.items()}  # actual steered vectors
        K = B
        # K-orthonormality inside every setting
        for x in range(4):
            Gm = np.array([[S[(x, a)].conj() @ K @ S[(x, b)] for b in range(3)] for a in range(3)])
            assert np.abs(Gm - np.eye(3)).max() < 1e-9, (x, Gm)
        used = [((0, 2), (1, 0)), ((0, 2), (3, 0)), ((1, 1), (2, 1)), ((1, 2), (3, 0)), ((1, 2), (3, 2)),
                ((2, 0), (3, 1)), ((2, 0), (3, 2)), ((2, 1), (3, 0)), ((2, 1), (3, 1))]
        for u, v in used:
            worst_used = max(worst_used, abs(S[u].conj() @ S[v]))
        last = S[(0, 2)].conj() @ S[(2, 2)]
        n01, n02 = abs(B01) ** 2, abs(B02) ** 2
        m01 = d[0] * d[1] - n01
        rhs = (d[1] * np.linalg.det(B).real + m01 * n02 + d[1] * d[2] * (n01 + n02) + d[0] * d[2] * n01)
        pred = rhs / (np.linalg.norm(V[(0, 2)]) * np.linalg.norm(V[(2, 2)]))
        ratio = last.real / pred
        min_ratio, max_ratio = min(min_ratio, ratio), max(max_ratio, ratio)
    print(f"part2: {N} PD B with (B^2)_02=0: max |used edge product| = {worst_used:.2e}; "
          f"Re(last edge product)/(RHS/norms) in [{min_ratio:.12f}, {max_ratio:.12f}]")
    return worst_used < 1e-9 and abs(min_ratio - 1) < 1e-8 and abs(max_ratio - 1) < 1e-8


if __name__ == "__main__":
    ok1 = part1()
    ok2 = part2()
    print("ALL PASSED" if (ok1 and ok2) else "SOME CHECK FAILED")
