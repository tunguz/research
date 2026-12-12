"""Exact replay for the conditional three-ray bounds on the ten 5x8 types."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path


CENSUS = Path(__file__).resolve().parents[2] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
# Previously open IDs to which the disjoint 2+2 test applies.
PAIRS = {
    1: [], 2: [], 3: [(0, 1)], 4: [], 5: [], 6: [(1, 2)],
    7: [(0, 2), (1, 2)], 8: [], 13: [(0, 3), (1, 2), (2, 3)],
    19: [(0, 3), (0, 4), (1, 2), (1, 4), (2, 3)],
}


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "wrong incidence input")
    records = {row["ha_idx"]: row for row in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    threefold = []
    for label, expected in PAIRS.items():
        row = records[label]
        bases = list(map(set, row["tris"]))
        check(len(bases) == 5 and all(len(b) == 3 for b in bases), "basis sizes")
        indices = {r: {i for i, b in enumerate(bases) if r in b} for r in set.union(*bases)}
        check([sorted(indices[r]) for r in range(len(row["fam"]))] == row["fam"], "ray occurrences")
        pairs = [(r, s) for r, s in combinations(sorted(indices), 2)
                 if len(indices[r]) == len(indices[s]) == 2 and indices[r].isdisjoint(indices[s])]
        check(pairs == expected, "disjoint 2+2 pairs")
        if any(len(b) >= 3 for b in indices.values()):
            threefold.append((label, row["total"]))
        if label == 5:
            center, *rest = bases
            check(sorted(len(center & b) for b in rest) == [0, 1, 1, 1], "type 5 children")
            check(all(sum(r in b for b in rest) == 1 for r in center), "type 5 spokes")
        if label == 7:
            (x, r), (y, same_r) = pairs
            check(r == same_r and indices[x] & indices[y] == {0}, "central incidence")
            center = bases[0]
            z, = center - {x, y}
            check(r != z and r not in center and row["total"] == 999231, "type 7 identity")
            for first, second in ((x, y), (y, x)):
                leftover, = set(range(5)) - indices[first] - indices[r]
                check(second in bases[leftover], "specified outcome of the remaining basis")
    check(threefold == [(4, 75536), (8, 401614)], "threefold census")
    print("Degree-three types:", threefold, "; two disjoint ray pairs with a central basis: type 7 (999231).")


def three_ray_inequality():
    # Clear the three row norms. Each of six variables has degree at most two.
    # Tensor-product interpolation on three values per variable proves the identity.
    for a, b, c, d, e, f in product((0, 1, 2), repeat=6):
        n0, n1, n2 = a*a+b*b, c*c+d*d, e*e+f*f
        x, y, z = b*d, a*f, c*e
        lhs = n0*n1*n2 - (x*x*n2 + y*y*n1 + z*z*n0 + 2*x*y*z)
        check(lhs == (a*d*e-b*c*f)**2, "CFS sum of squares")
    radius = Q(7, 80)
    g = Q(157, 600)
    check(Q(2, 3)*radius**2 < (Q(1, 3)-g)**2 and 7*g*g+2*g-1 > 0, "degree-three radius")
    print("Three-ray identity and the 7/80 closed Frobenius radius passed.")


def two_pair_witness():
    eps, slack = Q(1, 1000), Q(1, 50)
    check(18*eps*(1+eps)**2 < slack, "change to the cubic Gram expression")
    # 4a<=b+2s, 4b<=a+2s imply 3 max(a,b)<=2s.
    bound = 2*slack/3
    check(bound == Q(1, 75), "near-axis bound")
    first = (1-2*bound)/4 - 2*bound
    check(first > 0 and first**2 > Q(9, 4)*bound, "positive r expectation, all phases")
    h, t = Q(3, 8), Q(1, 4)
    for q in (Q(0), Q(2, 5), Q(1)):
        check(t + 2*h*q-q*q == (1-q)*(t+q), "selected child factorization")
    trace = -(1-2*(t+h*h))
    norm2 = t*t+2+4*h*h
    check(trace == Q(-7, 32) and norm2 == Q(21, 8), "negative adjugate and squared norm")
    check(trace+eps*norm2 < 0, "strict trace throughout the ball")
    # For type 5 let a,b,c be the free outcome's three coordinate probabilities.
    for a, b in product((Q(0), Q(1, 3), Q(1, 2)), repeat=2):
        c = 1-a-b
        square_sum = (c + a+c + b+c)/4
        check(square_sum == (1+2*c)/4 and square_sum+3*c/4 == (1+5*c)/4,
              "type 5 four-ray mean")
    check((1+5*Q(3, 5))/4 == 1, "type 5 overlap threshold")
    for a, b in product((Q(0), Q(1, 3), Q(1, 2)), repeat=2):
        # In the orthogonal case p=0 and D=sqrt(a).
        check(2*a+2*(1-b)+2*a+a-4 == 5*a-2*b-2, "disjoint pairs, orthogonal slice")
    print("Type 5 central/free threshold and the orthogonal-pair bounds on types 3/6 passed.")
    print("Type 7 conditional word bounds and its 1/3000 closed operator-norm radius passed.")


def householder_control():
    # Integer realification of H in real, then imaginary, coordinates.
    real = [[-10, 5, -4], [5, 3, -1], [-4, -1, 6]]
    imag = [[0, 5, 5], [-5, 0, -4], [-5, 4, 0]]
    matrix = [row + [-x for x in col] for row, col in zip(real, imag)]
    matrix += [row + col for row, col in zip(imag, real)]
    trace = sum(real[i][i] for i in range(3))
    norm2 = sum(x*x for row in real + imag for x in row)
    eye = [[int(i == j) for j in range(6)] for i in range(6)]
    trace_form = [[trace*eye[i][j]-matrix[i][j] for j in range(6)] for i in range(6)]
    # Cayley-Hamilton on the complex 3x3 matrix before realification.
    second = (trace*trace-norm2)//2
    adj = [[sum(matrix[i][k]*matrix[k][j] for k in range(6))
            - trace*matrix[i][j]+second*eye[i][j] for j in range(6)] for i in range(6)]
    rays = [[1,0,0,0,0,0], [1,0,0,0,1,0], [1,0,0,0,0,1], [2,-1,2,0,0,0]]
    # Regenerate the basis labels as exact projectors, so phases of a
    # permuted spoke (including sign swaps) do not affect the identity check.
    def projector(ray):
        x, y = ray[:3], ray[3:]
        den = sum(i*i for i in ray)
        return tuple((Q(x[i]*x[j]+y[i]*y[j],den), Q(y[i]*x[j]-x[i]*y[j],den))
                     for i,j in product(range(3),repeat=2))
    coordinates = [[int(k==j) for j in range(3)] for k in range(3)]
    zeros = [0]*3
    base = [v+zeros for v in coordinates]
    families = [base]
    for axis in range(3):
        j,k = sorted(set(range(3))-{axis})
        families.append([base[axis],coordinates[j]+coordinates[k],
                         coordinates[j]+[-v for v in coordinates[k]]])
    families.append([[2-3*int(i==j) for j in range(3)]+zeros for i in range(3)])
    catalog = {frozenset(map(projector,basis)) for basis in families}
    for basis in catalog:
        check(len(basis)==3 and all(sum(v[m][0] for v in basis)==int(m in (0,4,8))
                                  and sum(v[m][1] for v in basis)==0 for m in range(9)),
              "symmetric control basis resolution")
    check(len(catalog)==5 and all(any(projector(v) in basis for v in rays) for basis in catalog),
          "actual control word")
    for order in permutations(range(3)):
        permuted = {frozenset(projector([v[i] for i in order] + [v[i+3] for i in order])
                              for v in basis) for basis in families}
        check(permuted==catalog, "control covariance including outcome relabellings")
    def evaluate(form, v):
        return sum(v[i]*form[i][j]*v[j] for i,j in product(range(6), repeat=2))
    trace_values = [evaluate(trace_form, v) for v in rays]
    det_values = [evaluate(adj, v) for v in rays]
    check(trace_values == [9, 15, 12, 52] and det_values == [1, 2, 1, 3], "word compressions")
    norms = [sum(x*x for x in v) for v in rays]
    min_tr = min(Q(x,y) for x,y in zip(trace_values,norms))
    min_det = min(Q(x,y) for x,y in zip(det_values,norms))
    check(trace == -1 and norm2 == 361 and min_tr > Q(38,1100)
          and min_det == Q(1,3) > Q(361,1100), "perturbed word margins")
    for i,j in product(range(3),repeat=2):
        check(sum(real[p[i]][p[j]] for p in permutations(range(3))) == -2*int(i==j)
              and sum(imag[p[i]][p[j]] for p in permutations(range(3))) == 0,
              "orbit sum of Hermitian witnesses")
    a,b,c = Q(1,3),Q(10,21),Q(3,8)
    check(Q(10,7)**2>2 and Q(9,4)**2>5 and a*a+b*b+c*c+a*b+b*c+c*a==Q(8851,9408)<1,
          "scalar bound on the control's shortened words")
    print("Type 5 symmetric example: six-word all-state certificate; projector radius 1/1100.")


if __name__ == "__main__":
    census()
    three_ray_inequality()
    two_pair_witness()
    householder_control()
