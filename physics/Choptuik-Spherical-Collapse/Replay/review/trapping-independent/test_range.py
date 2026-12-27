"""Adversarial tests of range.hpp and the null equations, independent oracles.

Run with python3 -B -S test_range.py -v. Uses only the standard library and
the compiler. These are exact checks on test inputs, not a proof from samples.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import factorial, inf, nextafter
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
PAIR = struct.Struct('=dd')
PREC = 1 << 248


def pair(x):
    return x if isinstance(x, tuple) else (x, x)


def rational(x):
    return tuple(Q(a) for a in pair(x))


def bounds(*values):
    return min(values), max(values)


def mul(*args):
    # Enumerate corners, without sign dispatch or reciprocal arithmetic.
    result = (Q(1), Q(1))
    for x in args:
        result = bounds(*(a*b for a, b in product(result, pair(x))))
    return result


def add(*args):
    return tuple(sum(v) for v in zip(*(pair(x) for x in args)))


def div(x, y):
    return bounds(*(Q(a)/b for a, b in product(pair(x), pair(y))))


def square(x):
    a, b = pair(x)
    return bounds(a*a, b*b, 0) if a <= 0 <= b else bounds(a*a, b*b)


@lru_cache(None)
def positive(x):
    """Return a rational enclosure of exp(x) on [0,16].

    Apply 60 Taylor orders to x/16 with integer lower/upper Horner
    recurrences, then square four times. The omitted tail is bounded
    by 2/61! < 1/PREC. No mesh knot or libm value enters the oracle.
    """
    if x == 0:
        return Q(1), Q(1)
    if not 0 < x <= 16 or not 2*PREC < factorial(61):
        raise ArithmeticError('exponential oracle domain')
    u, d = x.numerator, 16*x.denominator
    low = high = PREC
    for k in range(60, 0, -1):
        low = PREC + low*u//(d*k)
        high = PREC - (-high*u//(d*k))
    high += 1
    for _ in range(4):
        low, high = low*low//PREC, -((-high*high)//PREC)
    return Q(low, PREC), Q(high, PREC)


def exp_point(x):
    lo, hi = positive(abs(x))
    return (lo, hi) if x >= 0 else (1/hi, 1/lo)


def exp_range(x):
    a, b = pair(x)
    return exp_point(a)[0], exp_point(b)[1]


def field(boxes):
    """Direct null equations, using the unsplit expression for B_v."""
    base, slope = boxes[:4], boxes[4:8]
    dt, dv, hor, flux, metric = boxes[8:]
    dt, dv = (0, dt[1]), (0, dv[1])
    y = [add(a, mul(dt, b)) for a, b in zip(base, slope)]
    S, J, V, q = y
    e = div(exp_range(q), 4)
    H = add(hor, mul(dv, e))
    dz = div(mul(H, V), S)
    Z = add(flux, mul(dv, dz))
    db = div(mul(2, add(e, div(mul(-1, H, J), S), mul(-2, Z, V))), S)
    B = add(metric, mul(dv, db))
    rhs = [mul(-2, H), mul(-1, e), div(mul(-1, J, Z), S), B]
    return y + rhs + [H, Z, B, e, dz, db]


def request(cmd, boxes):
    return cmd.encode('ascii') + b''.join(PAIR.pack(*pair(x)) for x in boxes)


class RangeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.probe = Path(tmp.name)/'probe'
        subprocess.run(['clang++', '-O3', '-std=c++20', '-ffp-model=strict',
                        '-ffp-contract=off', str(HERE/'range_probe.cpp'),
                        '-o', str(cls.probe)], check=True)

    def check_boxes(self, cmd, cases, width):
        payload = b''.join(request(cmd, x) for x in cases)
        result = subprocess.run([self.probe], input=payload, stdout=subprocess.PIPE, check=True)
        self.assertEqual(len(result.stdout), len(cases)*width*PAIR.size)
        rows = PAIR.iter_unpack(result.stdout)
        for boxes in cases:
            yield [rational(x) for x in boxes], [rational(next(rows)) for _ in range(width)]

    def contains(self, got, expected):
        self.assertEqual(len(got), len(expected))
        for i, ((a, b), (c, d)) in enumerate(zip(got, expected)):
            if not a <= c <= d <= b:
                self.fail(f'interval {i} does not enclose target: {(a,b)} vs {(c,d)}')

    def log_check(self, result, argument):
        # Strict monotonicity avoids reimplementing the logarithm's series.
        self.assertLessEqual(exp_point(result[0])[1], argument[0])
        self.assertGreaterEqual(exp_point(result[1])[0], argument[1])

    def test_signed_primitives(self):
        rng = Random(248)
        ends = [-1e70, -4, -2, -0.1, -5e-324, -0., 5e-324, 0.13, 3, 7.5, 1e70]
        boxes = [(a, b) for a in ends for b in ends if a <= b]
        widths = [0., 0.1, (0., 0.7), (0.1, 0.125), (1., 1.0000000000000002)]
        cases = [(x, y, rng.choice(widths)) for x, y in product(boxes, repeat=2)]
        for (x, y, p), got in self.check_boxes('A', cases, 13):
            self.contains(got, [add(x, y), add(x, mul(-1, y)), mul(-1, x),
                                mul(x, y), mul(x[0], y), mul(y, x[1]), square(x),
                                add(x, (-p[1], p[1])), bounds(*x, *y), mul(p, y),
                                mul(x, y), add(x, mul((0, p[1]), y)), add(x, mul(p, y))])
        valid = [(x, y) for x, y, _ in cases if y[1] <= -1e-90 or y[0] >= 1e-90]
        for (x, y), got in self.check_boxes('D', valid, 2):
            self.contains(got, [div(1, y), div(x, y)])
        ratios = [(a, b) for a in (-2**53, -1, 0, 57, 2**53)
                  for b in (1, 10, 193, 1000*1792, 2**53-1)]
        for (a, b), got in self.check_boxes('R', ratios, 1):
            self.contains(got, [div(a, b)])

    def test_exp_knots_and_both_sides(self):
        cases = []
        for i in range(-2560, 2561):
            x = i/256
            cases.append((x,))
            cases.append(((max(-10., nextafter(x, -inf)), min(10., nextafter(x, inf))),))
        for (x,), got in self.check_boxes('E', cases, 1):
            self.contains(got, [exp_range(x)])

    def test_log_by_exp_inverse(self):
        rng = Random(540)
        points = [2.**i for i in range(-20, 21)]
        points += [rng.uniform(1, 2)*2.**rng.randrange(-20, 20) for _ in range(400)]
        points += [nextafter(1., -inf), nextafter(1., inf)]
        for (x,), (got,) in self.check_boxes('L', [(p,) for p in points], 1):
            self.log_check(got, x)

    def test_seam_and_initial_metric(self):
        cases = [(z, p) for z in (0., (0., 0.057), (0.041, 0.042))
                 for p in ((-3., -1.), (-1., 2.), (1., 3.))]
        for (z, p), got in self.check_boxes('B', cases, 3):
            radius = add(Q(1, 10), mul(-1, z))
            self.contains(got, [radius, mul(radius, p), mul(-2, radius, square(p))])
        # Constant h_r=w means n_r=w/2. Integrate exp(x*t^2) by its
        # positive series, with remainder <= 2/61! for x <= 1.
        cases = [(w,) for w in (-7, -4, -1, 0, 1, 4, 7)]
        for ((w,), got) in self.check_boxes('C', cases, 66):
            self.contains([got[0]], [w])
            x = w[0]**2/400
            value = sum(x**i/((2*i+1)*factorial(i)) for i in range(61))
            mass = mul(exp_point(-x), (value, value + Q(2, factorial(61))))
            self.log_check(got[1], div(4, mass))
            if not x:
                self.contains(got[2:], [(0, 0)]*64)
        g = [(1.2, 1.4), 0., (0., 1.), (-2., -1.), (0.1, 0.2),
             (-1., 2.), (-3., 4.), 0.7, 0.7]
        for (corner, *grads), got in self.check_boxes('G', [g], 32):
            expected = []
            for i, f in enumerate(grads):
                a, b = Q(7+9*i, 70), min(1, Q(16+9*i, 70))
                end = add(corner, mul(b*b-a*a, square(f)))
                expected += [(a*a, b*b), (a, b), mul((a, b), f), (corner[0], end[1])]
                corner = end
            self.contains(got, expected)

    def test_annulus_wide_and_narrow(self):
        rng = Random(302)
        def box(a, b):
            return bounds(rng.uniform(a, b), rng.uniform(a, b))
        cases = []
        for i in range(720):
            area, q = box(0.001, 1.1), box(-7.8, 7.8)
            base = [area, box(-3, 3), box(-7, 7), q]
            slopes = [box(-10, 10) for _ in range(4)]
            left = [box(.01, 5.), box(-2., 3.), box(-150., 120.)]
            if i%2 == 0:
                base = [a for a, b in base]
                left = [(a, nextafter(a, inf)) for a, b in left]
            dt = (0.00001, 0.00005)
            dv = (0.0001, 0.0002) if i%3 else 0.
            cases.append(base + slopes + [dt, dv] + left)
        for x, got in self.check_boxes('F', cases, 14):
            self.contains(got, field(x))

    def test_full_time_and_radial_faces(self):
        cases = []
        for J, V, Z, width in product([0., (-0.5, 0.3), 0.2],
                                      [-1.4, (-0.7, 0.6), 1.3], [-1., 1.],
                                      [0., (2.**-14, 2.**-12)]):
            base = [(0.15, 0.8), J, V, (-1., 1.)]
            left = [(0.1, 1.1), Z, (-0.7, 0.9)]
            cases.append(base + [(-64., 64.)]*4 + [(2.**-17, 2.**-16), width] + left)
        for x, got in self.check_boxes('T', cases, 7):
            f = field(x)
            time = [add(a, mul(x[8], b)) for a, b in zip(x[:4], f[4:8])]
            radial = [add(a, mul(x[9], b)) for a, b in zip(x[10:], f[11:])]
            self.contains(got, time + radial)

    def test_failure_controls(self):
        for cmd, data in [('D', [1., (-1., 1.)]), ('E', [10.01]), ('L', [0.]),
                          ('B', [0.2, 1.]), ('F', [0.]*13)]:
            result = subprocess.run([self.probe], input=request(cmd, data), capture_output=True)
            self.assertEqual(result.returncode, 1)
        # Mutation controls ensure the comparisons actually detect the
        # sign errors and loss of zero displacement that matter here.
        x, y, p = (-2., -2.), (1., 3.), (0.125, 0.25)
        for (a, b, t), got in self.check_boxes('A', [(x, y, p)], 13):
            with self.assertRaises(AssertionError):
                self.contains([(a[0]*b[0], a[0]*b[1])], [mul(-2, b)])
            with self.assertRaises(AssertionError):
                self.contains([got[12]], [add(a, mul((0, t[1]), b))])
        point = [1., 0., 2., 0.] + [0.]*6 + [1., 1., 0.]
        for data, got in self.check_boxes('F', [point], 14):
            self.contains(got, field(data))
            with self.assertRaises(AssertionError):
                self.contains([got[-1]], [(Q(17, 2), Q(17, 2))])  # wrong scalar sign


if __name__ == '__main__':
    unittest.main()
