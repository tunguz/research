#!/usr/bin/env python3
"""Verify the algebra in MUB_LOCAL_RIGIDITY.md. Standard-library Python."""
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run the verifier with assertions enabled.")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round2/phasecopy"))
import verify_certs as exact

K = exact.K
zero, one = K(0), K(1)
omega = exact.from_pq(0, 1)
roots = (one, omega, omega.conj())
dimension = range(3)
identity = [[K(int(i == j)) for j in dimension] for i in dimension]


def adjoint(A):
    return [[A[j][i].conj() for j in dimension] for i in dimension]


def flatten(A):
    return [entry for row in A for entry in row]


def col_product(A, v):
    return [sum((a * b for a, b in zip(row, v)), zero) for row in A]


def outer(v):
    return [[a * b.conj() * K(Fraction(1, 3)) for b in v] for a in v]


def diagonal(d):
    return [[d[i] if i == j else zero for j in dimension] for i in dimension]


def commutator(A, B):
    AB, BA = exact.mm(A, B), exact.mm(B, A)
    return [[AB[i][j] - BA[i][j] for j in dimension] for i in dimension]


# The rank calculation maps Q(sqrt(-3)) to F_p on the denominators used here.
prime = 1009
root = 374
assert all(prime % q for q in range(2, 32))
assert (root * root + root + 1) % prime == 0


def residue(q):
    return q.numerator * pow(q.denominator, -1, prime) % prime


def reduce_matrix(A):
    return tuple((residue(z.a) + (1 + 2 * root) * residue(z.b)) % prime
                 for z in flatten(A))


def multiply(A, B):
    return tuple(sum(A[3 * i + k] * B[3 * k + j] for k in dimension) % prime
                 for i in dimension for j in dimension)


def rank(rows):
    """Gaussian elimination over F_p. Each pivot certifies a nonzero minor."""
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in pivots:
                scale = pow(v[j], -1, prime)
                pivots[j] = [a * scale % prime for a in v]
                break
            factor = v[j]
            v = [(a - factor * b) % prime for a, b in zip(v, pivots[j])]
    return len(pivots)


def check():
    t = K(0, 1)
    H = [[K(2), K(-1) + t, K(-1) + K(3) * t],
         [K(-1) - t, K(2), K(-4) + K(2) * t],
         [K(-1) - K(3) * t, K(-4) - K(2) * t, K(-4)]]
    bases = [identity] + [[[one, roots[j], roots[(2 * j + c) % 3]]
                           for j in dimension] for c in dimension]
    word = [b[o] for b, o in zip(bases, (2, 0, 0, 1))]
    kernels = [[-omega, one, zero], [-one, zero, one],
               [zero, one + omega, one], [one, omega.conj(), one]]
    effects = [outer(v) for v in kernels]
    assert exact.hermitian(H) and exact.tr(H).zero()
    for a, v in zip(word, kernels):
        assert exact.hdot(a, v).zero()
        assert exact.psd_on_perp(H, a)
        # The compression has positive trace and kills v, hence has rank one.
        assert exact.hdot(a, col_product(H, a)).real() < 0
        assert exact.same_ray(col_product(H, v), a)
    for i in dimension:
        for j in dimension:
            assert sum((R[i][j] for R in effects), zero).eq(identity[i][j])
    assert rank([reduce_matrix(R) for R in effects]) == 4

    X = [[K(int(i == (j + 1) % 3)) for j in dimension] for i in dimension]
    Z = diagonal(roots)
    F = [[roots[i * j % 3] for j in dimension] for i in dimension]
    D = diagonal((one, one, omega))
    generators = []
    for U, norm, perm in [(X, 1, (0, 1, 2, 3)), (Z, 1, (0, 1, 2, 3)),
                          (F, 3, (1, 0, 3, 2)), (D, 1, (0, 2, 3, 1))]:
        # U/sqrt(norm) is unitary and sends each basis onto the indicated basis.
        Uinv = [[z * K(Fraction(1, norm)) for z in row] for row in adjoint(U)]
        assert all(a.eq(b) for a, b in zip(flatten(exact.mm(U, Uinv)), flatten(identity)))
        for x, basis in enumerate(bases):
            for a in basis:
                assert any(exact.same_ray(col_product(U, a), b) for b in bases[perm[x]])
        generators.append((reduce_matrix(U), reduce_matrix(Uinv), perm))

    initial = tuple(reduce_matrix(A) for A in [H] + [commutator(R, H) for R in effects])

    def orbit(gens):
        queue = deque([initial])
        seen = {initial}
        while queue:
            row = queue.popleft()
            for U, Uinv, perm in gens:
                moved = [multiply(multiply(U, A), Uinv) for A in row]
                ordered = [moved[0]] + [moved[1 + perm.index(x)] for x in range(4)]
                key = tuple(ordered)
                if key not in seen:
                    seen.add(key)
                    queue.append(key)
        return seen

    weyl = orbit(generators[:2])
    assert len(weyl) == 9 and rank([row[0] for row in weyl]) == 8
    clifford = orbit(generators)
    assert len(clifford) == 72 and rank([sum(row, ()) for row in clifford]) == 24
    print("Verified the four unique effects, Weyl rank 8, and tangent rank 24 modulo 1009.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
