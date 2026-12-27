"""Arithmetic and deliberate-invalid-input controls for early.py."""
from fractions import Fraction
from itertools import product
from random import Random
from unittest.mock import patch
import unittest

import early as edge

I, S, DEN = edge.I, edge.S, edge.DEN


def row(terms):
    return b"),(".join(b"%d,%d" % terms.get(i, (0, 0)) for i in range(1350))


class Edge(unittest.TestCase):
    def test_interval_arithmetic(self):
        rng = Random(249)
        for _ in range(200):
            x = I(*sorted(rng.randrange(-S, 2*S) for _ in range(2)))
            y = I(*sorted(rng.randrange(1, 3*S) for _ in range(2)))
            for a, b in product((x.a, x.b), (y.a, y.b)):
                for v, expected in [(x+y, a+b), (x-y, a-b),
                                    (x*y, Fraction(a*b, S)), (x/y, Fraction(S*a, b))]:
                    self.assertLessEqual(v.a, expected)
                    self.assertGreaterEqual(v.b, expected)
                z = y.root()
                self.assertLessEqual(z.a*z.a, b*S)
                self.assertGreaterEqual(z.b*z.b, b*S)

    def test_denominator(self):
        with self.assertRaises(ArithmeticError):
            edge.ONE/I(0, S)

    def test_endpoint_derivative(self):
        # m = 3 has multiplicity 2. T'_2(-1)=-4 and T'_3(-1)=9.
        e, f, g = edge.collapse(row({0: (3, 1), 2: (1, 3), 3: (-1, -1)}), 3, 4)
        self.assertEqual((e, f, g), ((6, 10), (14, 18), (-52, -84)))

    def test_parity(self):
        for m, i in ((0, 4), (1, 2), (2, 1)):
            with self.assertRaises(ArithmeticError):
                edge.collapse(row({2: (1, 0)}), m, i)

    def test_constant_imaginary_part(self):
        with self.assertRaises(ArithmeticError):
            edge.collapse(row({2: (0, 1)}), 0, 2)

    def test_quadratic_surd_dft(self):
        # For an eighth root, real and imaginary coordinates lie in
        # (Z + Z*sqrt(2))/2. Direct coefficient sum in that ring.
        poly = [(DEN//(j+1), (-1)**j*DEN//(j+2)) for j in range(8)]
        c = [(2, 0), (0, 1), (0, 0), (0, -1), (-2, 0), (0, -1), (0, 0), (0, 1)]
        vals = edge.transform(poly, edge.roots(8))
        for k, interval in enumerate(vals):
            a, b = (sum(x*c[(j*k) % 8][h] - y*c[(j*k-2) % 8][h]
                        for j, (x, y) in enumerate(poly)) for h in range(2))
            # n <= n0 + n1*sqrt(2) iff n-n0 <= n1*sqrt(2).
            def leq(n, n0, n1):
                diff = n-n0
                if n1 >= 0:
                    return diff <= 0 or diff*diff <= 2*n1*n1
                return diff < 0 and diff*diff >= 2*n1*n1
            self.assertTrue(leq(2*DEN*interval.a, S*a, S*b))
            self.assertTrue(leq(-2*DEN*interval.b, -S*a, -S*b))
            self.assertLess(interval.b-interval.a, 100)

    def test_large_transform_quadrants(self):
        n = 8192
        poly = [(DEN//(1+m), -DEN//(2+m)) for m in range(450)]
        vals = edge.transform(poly, edge.roots(n))
        for j in range(4):
            expected = sum((x, -y, -x, y)[m*j % 4] for m, (x, y) in enumerate(poly))
            result = vals[n//4*j]
            self.assertLessEqual(result.a*DEN, expected*S)
            self.assertGreaterEqual(result.b*DEN, expected*S)
        self.assertLess(max(z.b-z.a for z in vals), 1 << 40)

    def test_knot_both_neighbors(self):
        k = I.frac(47, 100)
        self.assertEqual(edge.strips(k, I.frac(-20, 100), I.frac(-1, 10)), [0, 1])
        with self.assertRaisesRegex(ArithmeticError, "q floor"):
            edge.strips(k, I.frac(12, 100), edge.ZERO)
        with self.assertRaisesRegex(ArithmeticError, "Q cap"):
            edge.strips(k, I.frac(-20, 100), I.frac(18, 100))

    def test_unreached_strip(self):
        with self.assertRaisesRegex(ArithmeticError, "outside strip"):
            edge.strips(I.frac(53, 100), I.frac(1, 4), edge.ZERO)

    def test_metric_formula_mismatch(self):
        # H=G=nu=1 and zero derivatives force k=0 from the edge equation.
        polys = {name: [(0, 0)] for name in ("v", "vt", "vx", "cx", "ct")}
        polys.update(H=[(DEN, 0)], G=[(DEN, 0)], A=[(2*DEN, 0)])
        with self.assertRaisesRegex(ArithmeticError, "mass formula"):
            next(edge.cells(edge.ONE, polys, 8))

    def test_incorrect_hash(self):
        with patch.object(edge.TABLE.__class__, "read_bytes", return_value=b"bad"):
            with self.assertRaisesRegex(ArithmeticError, "archive"):
                edge.endpoints()


if __name__ == "__main__":
    unittest.main()
