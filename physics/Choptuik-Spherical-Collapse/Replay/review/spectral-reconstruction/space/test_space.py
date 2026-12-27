"""Checks independent of RT values. Exact recurrences and synthetic source."""
from fractions import Fraction as F
from math import isqrt
from unittest import TestCase
from unittest.mock import patch

from flint import arb, ctx

from calculus import S, ONE, X, Model, end
from optical import U, UNIT, Variation, basis, moments, to_dyadic, band_norm


class Algebra(TestCase):
    def test_signed_product_and_high_degree(self):
        a = Model([0]*150+[S],(1,2))
        b = a*a*(-7)
        self.assertEqual(b.a[0],-7*S//2)
        self.assertGreaterEqual(b.e[0],7*S//2)
        self.assertGreaterEqual(b.e[1],7*S*300**2)
        self.assertEqual((a*(-3)).e,(3,6))

    def test_zero_center(self):
        a = Model([0,0],(S,0))
        self.assertGreaterEqual((a*a).e[0],S)
        self.assertEqual((X-X).integral(1).a,[0,0,0])

    def test_reject(self):
        with self.assertRaises(ValueError):
            X.positive_inverse()
        with self.assertRaises(ValueError):
            X.restrict(1).dx().dx()
        with self.assertRaises(ValueError):
            ONE.average(-1)
        with patch('calculus.transform',return_value=[-S]):
            with self.assertRaises(ValueError):
                ONE.positive_inverse()

    def test_average(self):
        a=ONE
        for k in range(10):
            for p in range(3):
                v=a.average(p)*(k+p+1)
                b=a
                for j in range(4):
                    self.assertLessEqual(abs(end(v.a,0)-end(b.a,0)),v.e[0]+b.e[0])
                    if j<3:
                        v=v.dx()
                        b=b.dx()
            a=a*(ONE-X)

    def test_left_right(self):
        a = ONE
        for k in range(14):
            for side in [0,1]:
                b = a.integral(side)
                self.assertEqual(end(b.a,side),0)
                self.assertLessEqual(abs(F(S,k+1)-end(b.a,1-side)),b.e[0])
                self.assertLessEqual(abs(end(b.dx().a,1)-(1-2*side)*S),b.e[1])
            a = a*X

    def test_basis(self):
        # Shifted Legendre endpoint derivatives are known exactly at both ends.
        for j,f in enumerate(basis()[1:]):
            self.assertEqual(end(f.a,0),0)
            self.assertLessEqual(abs(end(f.a,1)-(j==0)*S),f.e[0])
            target=isqrt((2*j+1)*S*S)
            for side in (0,1):
                self.assertLessEqual(abs(end(f.dx().a,side)-target*(1 if side else (-1)**j)),f.e[1])

    def test_transform(self):
        # All 65,536 entries against the independent Legendre three-term recurrence.
        prev = [F(0)]*513
        row = [F(1,1-k*k) if k%2==0 else F(0) for k in range(512)]
        for j,a in enumerate(moments().tolist()):
            for v,m in zip(a,row):
                b = m*m*(2*j+1)*U*U
                floor = isqrt(b.numerator//b.denominator)
                self.assertLessEqual(abs(int(v)-(-floor if m<0 else floor)),2)
            prev,row = row,[((2*j+1)*(row[abs(k-1)]+row[k+1])-2*j*prev[k])/(2*j+2)
                            for k in range(len(row)-1)]

    def test_round_and_band(self):
        f,e=to_dyadic(-UNIT-1)
        self.assertEqual((f,e),(-1.,-1))
        cols = [[0]*80+[3*UNIT]+[0]*175,[0]*80+[-4*UNIT]+[0]*175]
        self.assertTrue(5*UNIT<=band_norm(cols,[0,0])<5*UNIT+32*S)

    def test_nontrivial_lapse(self):
        # E=J=n=c=f=1. g=exp(y^2), d=1/2, D=G(y^2-m).
        op=Variation(ONE,ONE,ONE,ONE)
        out=op(ONE)
        with ctx.workprec(330):
            total,term=arb(1),arb(1)
            for k in range(1,101):
                term/=k
                total+=term/(2*k+1)
            total+=arb(0,term/100)
            top=arb(1).exp()/total
            m=(top-1)/2
            target=3*top*(1-m)+3*top-3*(top-1)/2
            slope=-8*(1-m)/(3*total)
            for poly,side,truth in [(op.lapse,0,total),(out,0,target),(out.dx(),1,slope)]:
                self.assertTrue(arb(end(poly.a,side),poly.e[0]).contains(truth*S))
                self.assertLess(poly.e[0],S//10**40)
