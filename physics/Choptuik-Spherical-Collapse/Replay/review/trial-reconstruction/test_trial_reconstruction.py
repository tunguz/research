"""Exact controls for the new chart arithmetic, with no native interval library."""
from copy import deepcopy
from fractions import Fraction as F
import json
from math import comb, factorial
from random import Random
import unittest

from assembly import compose, pairing, sob
from calculus import (S, N, Model, scalar, interval, minus_log, exp_positive,
                      convolution, confirm, from_ratio)
from verify import HERE, limits, digest, charge, ERRORS


def clenshaw(a, x):
    t = 2*x-1
    u, v = 0, 0
    for c in reversed(a[1:]):
        u, v = c+2*t*u-v, u
    return (a[0]+t*u-v)*F(1,S)


X = Model([S//2, S//2])
GRID = [F(i,6) for i in range(7)]


class Arithmetic(unittest.TestCase):
    def encloses(self, p, x, true):
        self.assertLessEqual(abs(clenshaw(p.a, x)-true), F(p.e[0],S))

    def test_signed_product(self):
        rand = Random(215)
        for n in (1,2,3,4,9,31,77,240,1025):
            for m in (1,5,17):
                a = [rand.randrange(-S,S) for i in range(n)]
                b = [rand.randrange(-S,S) for i in range(m)]
                expect = [0]*(m+n-1)
                for i,x in enumerate(a):
                    for j,y in enumerate(b):
                        expect[i+j] += x*y
                        expect[abs(i-j)] += x*y
                expect[0] *= 2
                self.assertEqual(convolution(a,b), expect)
                expect[-1] += 1
                with self.assertRaises(ValueError):
                    confirm(a,b,expect)
        self.assertEqual((-2*Model([1,2],(7,1))).e, (14,2))

    def test_high_degree_cut(self):
        # T_N^2 = (1+T_{2N})/2. Check the discarded derivative costs at x=1.
        p = Model([0]*N+[S])
        q = p*p
        self.assertEqual(q.a,(S//2,))
        value = F(1,2)
        for k in range(4):
            self.assertLessEqual(value, F(q.e[k],S))
            value *= F(2*((2*N)**2-k*k), 2*k+1)

    def test_hardy_and_primitives(self):
        p = scalar(S)
        for i in range(11):
            for k in (0,1,2):
                q = p.hardy(k)
                for j in range(4):
                    for x in GRID:
                        # Integral of t^k (1-(1-x)t)^i differentiated j times.
                        exact = sum(comb(i,l)*(-1)**(l+j)*(1-x)**(l-j) *
                                    F(factorial(l),factorial(l-j)*(l+k+1))
                                    for l in range(j,i+1))
                        self.encloses(q,x,exact)
                    if j<3:
                        q=q.dx()
            for side in (0,1):
                q = p.primitive(side)
                for x in GRID:
                    self.encloses(q,x,(1-2*side)*(x**(i+1)-side)/(i+1))
                    self.encloses(q.dx(),x,(1-2*side)*x**i)
            p *= X

    def test_inverse(self):
        for p in (scalar(0), X, 1-2*X):
            with self.assertRaises(ValueError):
                p.inv()
        q = (2-X).inv()
        for j in range(4):
            for x in GRID:
                self.encloses(q,x,factorial(j)/(2-x)**(j+1))
            if j<3:
                q=q.dx()

    def test_exp_log(self):
        # Two different generating procedures for e^(1-x), including both endpoints.
        q = scalar(S).primitive(1).exp_integral(1)
        for x in GRID:
            ref = exp_positive(interval(1-x,1-x))
            for j in range(4):
                f = q
                for _ in range(j):
                    f = f.dx()
                self.assertLessEqual(abs(clenshaw(f.a,x)*S-(-1)**j*ref.a[0]),
                                     f.e[0]+ref.e[0])
        for x in (F(1),F(1,2),F(3,5),F(7,8)):
            f = minus_log(interval(x,x))
            if x==1:
                self.encloses(f,F(0),0)
            else:
                self.encloses(exp_positive(f), F(0), 1/x)
        with self.assertRaises(ValueError):
            (1+X).exp_integral(0)
        with self.assertRaises(ValueError):
            minus_log(scalar(-1))

    def test_composition(self):
        # Nonlinear argument with extrema at both endpoints and in the interior.
        y = 4*X*(1-X)
        p = from_ratio([(-1)**j*(j+4) for j in range(87)], 23)
        q, = compose(y,p)
        for x in GRID:
            t = 2*(4*x*(1-x))-1
            w, dw, last, prev = 1, 0, t, 1
            value, slope = 4, 0
            for j in range(1,87):
                w, dw, last, prev = 2*t*w-dw,w,2*t*last-prev,last
                c = (-1)**j*(j+4)
                value += c*prev
                slope += c*j*dw*8*(1-2*x)
            self.encloses(q,x,F(value,23))
            self.encloses(q.dx(),x,F(slope,23))

    def test_norm_and_legendre(self):
        p = scalar(S)
        for i in range(1,17):
            p *= X
            low, high = sob(p,p.dx())
            target = F(i*i,2*i-1)
            self.assertLessEqual(low*low,target*S*S)
            self.assertLessEqual(target*S*S,high*high)
            for j in (0,1,3,7,17):
                anchor = [0]*81
                anchor[j+1] = -7
                lo, hi = pairing(p,anchor)
                # Rodrigues formula after j integrations by parts.
                m = F(i*factorial(i-1)**2,factorial(i-1-j)*factorial(i+j)) if i>j else F(0)
                target = (2*j+1)*m*m*S*S
                self.assertLessEqual(lo,0)
                self.assertLessEqual(min(hi,0)**2,target)
                self.assertLessEqual(target,lo**2)


class Checks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.chart = json.loads((HERE/'chart.json').read_bytes())

    def test_receipt(self):
        report = json.loads((HERE/'certificate.json').read_bytes())
        for key in ('evidence_sha256','source_sha256'):
            for path, pin in report[key].items():
                self.assertEqual(digest(HERE/path),pin)
        self.assertEqual(report['conditional_on_transport'], limits(self.chart))

    def test_negative_controls(self):
        for k in ('V','M','Uy','Ly'):
            bad = deepcopy(self.chart)
            bad['launch'][k] *= 2
            with self.assertRaises(ValueError):
                limits(bad)
        for k in ('V','U','Vy','Uy','V_combined'):
            bad = deepcopy(self.chart)
            bad['gains'][k] *= 2
            with self.assertRaises(ValueError):
                limits(bad)
        for k in ('ell_D','nominal','norm_D','flipped_lower'):
            bad = deepcopy(self.chart)
            bad[k][0] = 0
            with self.assertRaises(ValueError):
                limits(bad)
        bad = deepcopy(self.chart)
        bad['scalars']['500tau-257'][0] = -S
        with self.assertRaises(ValueError):
            limits(bad)
        with self.assertRaises(ValueError):
            charge(self.chart,{k:F(v)*16384 for k,v in ERRORS.items()},True)


if __name__ == '__main__':
    unittest.main()
