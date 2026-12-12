#!/usr/bin/env python3
"""Exact state rigidity for the four Hesse qutrit MUBs. Run with python3.

Write w = exp(2 pi i/3). The Alice rays, in the steered convention, are the
coordinate axes and B_b = {(1, w^j, w^(b-j)) : j=0,1,2}, for b=0,1,2.
These are the four bases of round2/phasecopy/certs/pairsI_c001.json. Its
three seed columns are w^2 times the Fourier columns, in order j=0,2,1,
and its generator multiplies the third coordinate by w. The set of bases
is also preserved by complex conjugation.

Proof. For a perfect game without a perfect classical strategy, each Alice
word must be excluded by some Bob setting. That setting decomposes the same
trace-one marginal G into positive terms, each supported in the orthogonal
plane of a ray in the word. A Hermitian H positive on all four planes must
therefore satisfy tr(HG) >= 0. This necessity also holds for mixed states
and arbitrary Bob POVMs, by using the positive conditional operators.

Choose the word e_0, (1,1,1), (1,1,w), (1,1,w^2). Take H with diagonal
(-1,0,1), entries H_01=H_10=-1, and all other entries zero. On e_0's
perpendicular plane its form is |z_2|^2. On each other plane we have
|z_2|^2=|z_0+z_1|^2, so the form is |z_1|^2.

The cyclic shift X and Z=diag(1,w,w^2) preserve the bases as ray sets.
Conjugate H by X^i Z^j, for i,j=0,1,2. At fixed i, averaging over j
cancels the off-diagonal and gives G_(i+2,i+2) >= G_(i,i) modulo 3.
The cyclic inequalities imply that all three diagonal entries are equal.
The three inequalities at each i now have sum zero. Hence all are equalities,
forcing both real components of G_(i,i+1) to vanish. Thus G=I/3.

Titov's twelve explicit measurements below attain I/3. The separately
replayable pairsI_c001.json certifies a lower bound of 12 at I/3. Together
these give an optimum of 12 at arbitrary shared states for these fixed
bases. Sources for the upper and fixed-state lower bounds:
  https://github.com/DTitovAI/physics-commons-research/blob/71702b5bd55a/pc-1816/four-bases.md
  ../round2/phasecopy/verify_certs.py certs/pairsI_c001.json
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product


@dataclass(frozen=True)
class E:
    """An Eisenstein integer a + b*w with w^2 = -1-w."""

    a: int
    b: int = 0

    def __add__(self, other):
        return E(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return E(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return E(self.a * other.a - self.b * other.b,
                 self.a * other.b + self.b * other.a - self.b * other.b)

    def conj(self):
        return E(self.a - self.b, -self.b)


ZERO, ONE = E(0), E(1)
ROOTS = (ONE, E(0, 1), E(-1, -1))
D = range(3)
AXES = tuple(tuple(E(int(k == i)) for k in D) for i in D)
BASES = (AXES,) + tuple(tuple((ONE, ROOTS[j], ROOTS[(b-j) % 3]) for j in D)
                        for b in D)
H = tuple(tuple(E(n) for n in row) for row in ((-1, -1, 0), (-1, 0, 0), (0, 0, 1)))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(u, v):
    return sum((a.conj() * b for a, b in zip(u, v)), ZERO)


def transform(v, i, j):
    return tuple(ROOTS[(j*(k-i)) % 3] * v[(k-i) % 3] for k in D)


def same_ray(u, v):
    return all(u[a]*v[b] == u[b]*v[a] for a, b in combinations(D, 2))


def form(h, u, v):
    return sum((u[a].conj() * h[a][b] * v[b] for a, b in product(D, repeat=2)), ZERO)


def positive_on_plane(h, ray):
    pivot = next(i for i in D if ray[i] != ZERO)
    basis = []
    for i in D:
        if i == pivot:
            continue
        v = [ZERO] * 3
        v[i], v[pivot] = ray[pivot].conj(), ZERO - ray[i].conj()
        basis.append(v)
    u, v = basis
    p, q, r = form(h, u, u), form(h, v, v), form(h, u, v)
    determinant = p*q - r*r.conj()
    return all(t.b == 0 and t.a >= 0 for t in (p, q, determinant))


def rational_rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for i in sorted(basis):
            pivot = row[i]
            row = [x - pivot*y for x, y in zip(row, basis[i])]
        i = next((k for k, x in enumerate(row) if x), None)
        if i is not None:
            basis[i] = [x / row[i] for x in row]
    return len(basis)


def verify_orbit(h, shifts):
    require(all(h[a][b] == h[b][a].conj() for a,b in product(D, repeat=2)), "Hermiticity")
    require(sum((h[a][a] for a in D), ZERO) == ZERO, "trace")
    word = tuple(b[0] for b in BASES)
    orbit = []
    for i, j in shifts:
        rays = [transform(r, i, j) for r in word]
        hits = [[k for k, basis in enumerate(BASES) if any(same_ray(r, s) for s in basis)]
                for r in rays]
        require(all(len(hit) == 1 for hit in hits) and len({hit[0] for hit in hits}) == 4,
                "the orbit element must be a word")
        # X^i Z^j H Z^-j X^-i, in the original coordinate system.
        conj_h = [[ROOTS[(j*(a-b)) % 3] * h[(a-i) % 3][(b-i) % 3]
                   for b in D] for a in D]
        require(all(positive_on_plane(conj_h, r) for r in rays), "plane positivity")
        orbit.append([t for row in conj_h for entry in row for t in (entry.a, entry.b)])
    require(all(sum(col) == 0 for col in zip(*orbit)), "positive combination")
    require(rational_rank(orbit) == 8, "traceless Hermitian span")


def verify_attainment():
    # Titov's Hesse configuration. An incident SIC point has norm squared 2.
    points = []
    for i, j in combinations(D, 2):
        for phase in ROOTS:
            point = [ZERO] * 3
            point[i], point[j] = ONE, ZERO - phase
            points.append(point)
    settings = []
    for line in (v for basis in BASES for v in basis):
        incident = [p for p in points if dot(line, p) == ZERO]
        n = dot(line, line).a
        require(len(incident) == 3, "Hesse incidence")
        # Projector on line + 2/3 times three normalized point projectors = I.
        for i, j in product(D, repeat=2):
            total = E(3)*line[i]*line[j].conj() + E(n)*sum(
                (p[i]*p[j].conj() for p in incident), ZERO)
            require(total == E(3*n*int(i == j)), "POVM completeness")
        settings.append([line, *incident])
    counts = Counter(sum(all(any(dot(v, a) == ZERO for a in word) for v in setting)
                         for setting in settings) for word in product(*BASES))
    require(counts == {1: 72, 8: 9}, "coverage of all 81 words")


def main():
    shifts = list(product(D, repeat=2))
    verify_orbit(H, shifts)
    verify_attainment()
    bad_h = tuple(tuple(ZERO - t for t in row) for row in H)
    for h, copies, expected in [(bad_h, shifts, "plane positivity"),
                                (H, shifts[:-1], "positive combination")]:
        try:
            verify_orbit(h, copies)
        except ValueError as error:
            require(str(error) == expected, "unexpected negative-control rejection")
        else:
            raise ValueError("negative control accepted")
    print("Verified 9 traceless duals, 36 plane compressions, zero sum, and rank 8.")
    print("Verified 12 Hesse POVMs cover all 81 words at I/3. Thus W = {I/3}.")
    print("Both negative controls rejected.")


if __name__ == "__main__":
    main()
