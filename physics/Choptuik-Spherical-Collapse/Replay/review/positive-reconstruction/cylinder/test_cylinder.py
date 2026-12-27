"""Exact cross-checks and rejection tests. No saved output is required."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import contact
from dyadic import Box, D, exp, point as p, log, pi, root, segment
from end import Majorant, prove as end_proof
import identities
import inequalities as s
import verify


def contains(b,v):
    return b.lo<=F(v)*D<=b.hi


T=p('1.72272620111391067498575594')


class Scalar(unittest.TestCase):
    def test_signed(self):
        cases=[(-11,-3),(-11,3),(0,1),(3,13)]
        for a,b in cases:
            for c,d in cases:
                x,y=segment(F(a,7),F(b,7)),segment(F(c,13),F(d,13))
                for k in (a,b):
                    for j in (c,d):
                        self.assertTrue(contains(x*y,F(k*j,91)))
                        if c>0:
                            self.assertTrue(contains(x/y,F(13*k,7*j)))
        with self.assertRaises(ValueError):
            p(1)/segment(-2,1)
        with self.assertRaises(ValueError):
            p(.01)
        with self.assertRaises(ValueError):
            Box(3,2)

    def test_exp_log(self):
        for x in [F(1,10**41),F(1,16),F(1,3),F(1),F(2),F(40,9),F(112,77),F(2**111)]:
            self.assertTrue(contains(exp(log(p(x))),x))
            self.assertTrue(contains(root(p(x)*p(x)),x))
        for x in [F(-30),F(-3,2),F(),F(4),F(43)]:
            self.assertTrue(contains(log(exp(p(x))),x))
        with self.assertRaises(ValueError):
            log(segment(0,1))

    def test_pi_machin(self):
        def atan(n):
            return sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(64))
        # At n=5 the first omitted term exceeds the 224-bit spacing
        # for some short series, so include the error explicitly.
        center=16*atan(5)-4*atan(239)
        radius=F(20,129*5**129)
        self.assertTrue(contains(pi(),center-radius))
        self.assertTrue(contains(pi(),center+radius))

    def test_input_scaling(self):
        with TemporaryDirectory() as tmp:
            f=Path(tmp)/'rays'
            f.write_text('{"T":[123,0]}')
            with self.assertRaises(ValueError):
                verify.parameter(f)
            f.write_text('{"T":[123,1]}')
            with self.assertRaises(ValueError):
                s.physics(verify.parameter(f)[1])


class Contact(unittest.TestCase):
    def test_evaluation(self):
        for i in (0,1):
            for j in (0,1):
                row,den,degrees=contact.cleared(i,j)
                for z in (F(1,8),F(2,3),F(7,9),F(11,8)):
                    k,n,w,o=F(1,2),F(-1,6),F(4,29),F(-1,5)
                    f=z**10
                    q=z**4*n+F(2,3)*(z**4-f)*w+(1-z**4-F(2,3)*(z**4-f))*o
                    Q=f*w+(1-f)*F(7,20)
                    def d(h):
                        return 1+k+(F(h,4)-k)*z**(4+h)
                    K=(1+F(i,4))*(1+k)/d(i)-1
                    X=z**(4-j)*d(j)/(1+F(j,4))
                    def source(u,s,y):
                        return (2*u-1)*s+2*(1+u)*y**3-3*u*y
                    H=X*source(K,Q,q)-f*(source(k,w,n)+F(5,2)*(1-X)*(F(7,20)-w))
                    exact=d(i)*H/((1-z)*z**(4-j))
                    self.assertEqual(contact.Terms(row).evaluate((z,k,n,w,o)),den*exact)

    def test_basis(self):
        for m in (2,3,33,34):
            for a,b,n in ((0,1,2),(1,2,2),(-340,-124,1000),(-175,0,1000)):
                matrix,scale=contact.basis(m,a,b,n)
                for i,line in enumerate(matrix):
                    t=F(2,3)
                    got=sum(v*comb(m,j)*t**j*(1-t)**(m-j) for j,v in enumerate(line))
                    self.assertEqual(got,scale*((a+(b-a)*t)/n)**i)

    def test_margin(self):
        with self.assertRaisesRegex(ValueError,'contact sign'):
            contact.solve(F(1,10))


class Pricing(unittest.TestCase):
    def test_splits(self):
        for case in ('standard','refined','enhanced'):
            data=s.calculate(T,case)
            r=data['projection']
            u,w,v=[F(r[k].hi,D) for k in ('r','c','q')]
            # Independent positive determinant at the stated relaxed caps.
            sigma=F('.722') if case=='standard' else F('.423') if case=='refined' else F('.351')
            self.assertGreater(4*(1-u)*(sigma-v)-w*w,0)

    def test_rejections(self):
        for i,val in ((0,'.0025'),(2,'.02'),(6,'.005'),(8,'2.2'),(12,10000)):
            row=list(s.CASES['enhanced'])
            row[i]=val
            with patch.dict(s.CASES,enhanced=tuple(row)):
                with self.assertRaises(ValueError):
                    s.calculate(T,'enhanced')
        with patch.dict(s.LAUNCH,enhanced=s.LAUNCH['standard']):
            with self.assertRaises(ValueError):
                s.calculate(T,'enhanced')

    def test_end(self):
        data=end_proof()
        self.assertEqual(F(data['displacement']),F(695,25992))
        self.assertEqual(F(data['contraction']),F(189125,1111158))
        with self.assertRaises(ValueError):
            Majorant(2,1).inverse(F(0))

    def test_laurent(self):
        d=identities.derivative(x=1)
        x=identities.sym('x')
        self.assertFalse(d(1/x**3)+3/x**4)
        self.assertTrue(d(1/x**3)-3/x**4)
        with self.assertRaises(ValueError):
            1/(x+1)
        self.assertEqual(len(set(identities.prove())),61)


if __name__=='__main__':
    unittest.main()
