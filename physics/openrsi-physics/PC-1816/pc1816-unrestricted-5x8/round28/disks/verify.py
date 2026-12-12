"""Replay the all-eigenbasis spectral rows using only the Python standard library."""
from fractions import Fraction as F
from itertools import product


# Each tuple stores (t lower bound, e upper bound, A upper bound, S lower bound).
ROWS = [
    ("3", "1/250", "43588/100000", "7874/10000"),
    ("61/20", "1/40", "44078/100000", "7819/10000"),
    ("31/10", "1/22", "44502/100000", "7771/10000"),
    ("13/4", "1/9", "45907/100000", "7605/10000"),
    ("7/2", "21/100", "47205/100000", "7445/10000"),
    ("15/4", "8/25", "48758/100000", "7242/10000"),
    ("4", "21/50", "49528/100000", "7137/10000"),
    ("5", "3/4", "48941/100000", "7217/10000"),
]


ANCHOR_BOUNDS = [
    ("28/25", "28/25"), ("1", "6/5"), ("9/10", "5/4"),
    ("3/4", "7/5"), ("2/3", "3/2"), ("1/2", "7/4"),
    ("3/8", "2"), ("1/5", "5/2"),
]


def check_anchor_bounds():
    for row in ANCHOR_BOUNDS:
        a, b = map(F, row)
        det = a*b
        q = det/4
        assert 0 < det < 2 and q*b < 1 and q*b*b < 1
        assert (1-q*b)*(1-q*b*b) > det*q


def check_row(data):
    t, e, a, s = map(F, data)
    assert 0 <= e <= t-1 and t >= 3
    assert 0 < a < F(1, 2) and F(1, 3) < s <= 1
    # Square only after checking that the left side is positive.
    left = (t-1)*a-e
    assert left > 0 and left**2 * (t+1) >= t*(1+e)
    assert s*s <= 1-2*a*a
    # Expand the two factors directly at t+z.  Their product must exceed
    # (t+z)(1+e) over z >= 0.
    left_factor = [(t-1)*s-1-e, s]
    right_factor = [(t*t-1)*s-1-e*(2+e), 2*t*s, s]
    assert left_factor[0] > 0 and right_factor[0] > 0
    coefficients = [0]*4
    for i, u in enumerate(left_factor):
        for j, v in enumerate(right_factor):
            coefficients[i+j] += u*v
    coefficients[0] -= t*(1+e)
    coefficients[1] -= 1+e
    assert all(c > 0 for c in coefficients)


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def check_kernel_example():
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    total = [[0]*3 for _ in range(3)]
    for k, n in enumerate(signs):
        # This integer matrix is eight times the effect.
        mat = [[3*int(i == j)-n[i]*n[j] for j in range(3)] for i in range(3)]
        assert trace(mat) == 6
        assert multiply(mat, mat) == [[3*x for x in row] for row in mat]
        for i in range(3):
            assert sum(mat[i][j]*n[j] for j in range(3)) == 0
            for j in range(3):
                total[i][j] += mat[i][j]
        assert all(sum(x*y for x, y in zip(n, m))**2 == 1 for m in signs[:k])
    assert total == [[8*int(i == j) for j in range(3)] for i in range(3)]
    assert all(signs[0][i]*signs[0][2]*signs[-1][i]*signs[-1][2] < 0
               for i in (0, 1))


def check_reflection():
    # Every term of the nominal cubic has degree <= 3 in t and <= 2 in p_w.
    # Diagonal rephasing and rotations within w-perp preserve J, so this
    # grid of real rational projectors suffices for the polynomial identity.
    jmat = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    for t, a in product(range(1, 5), range(3)):
        ray = [1, 0, a]
        norm = sum(z*z for z in ray)
        g = [[int(i == j) + F(t-1, norm)*ray[i]*ray[j] for j in range(3)]
             for i in range(3)]
        h = F(2*a*a, norm)-1
        gj = multiply(g, jmat)
        gj2 = multiply(gj, gj)
        sigma2 = (trace(gj)**2-trace(gj2))/2
        lhs = trace(multiply(g, gj2)) + sigma2*trace(g)
        assert lhs == (1-(t-1)*h)*(1-(t*t-1)*h)-t


if __name__ == "__main__":
    check_anchor_bounds()
    check_kernel_example()
    check_reflection()
    for row in ROWS:
        check_row(row)
    print(f"PASS all {len(ROWS)} spectral regions, every eigenbasis; reflection identity exact; {len(ANCHOR_BOUNDS)} anchor envelopes; rank-two POVM exact")
