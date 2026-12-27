"""Exact controls for Laurent, range, travel and bootstrap code."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
import os

import laurent as l
import mesh
import verify as v
from comparison import Q, upper, comparison, exp_grid, partition, travel


def unpack(a):
    values={}
    for i,(x,y) in enumerate(zip(l.coefficients(a.real,a.degree),
                                  l.coefficients(a.imag,a.degree),strict=True)):
        if x or y:
            k,r=divmod(i-l.OFFSET*a.degree+l.STRIDE//2,l.STRIDE)
            values[r-l.STRIDE//2,k]=x,y
    return values


class Arithmetic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ctx=TemporaryDirectory()
        gmp=os.environ.get('POSITIVE_GMP_PREFIX')
        cls.exe=v.compile_helper(Path(cls.ctx.name),Path(gmp) if gmp else None)

    @classmethod
    def tearDownClass(cls):
        cls.ctx.cleanup()

    def test_product(self):
        rng=Random(42)
        for i in (1,2,64,127,256,384,4614,20357):
            for signs in [(-1,1),(1,-1),(-1,-1),(1,1)]:
                x,y=[a*rng.getrandbits(i) for a in signs]
                self.assertEqual(l.product(x,y,self.exe),x*y)

    def test_extreme_modes(self):
        a=[[0]*69 for _ in range(61)]
        a[60][68]=7
        a[0][0]=-5
        a[0][34]=-17
        s=l.lift(self.exe,a)
        fc=unpack(s)
        self.assertEqual(fc[60,34],(0,-28))
        self.assertEqual(fc[0,34],(-136,0))
        self.assertEqual(fc[0,0],(-80,0))
        b=s*s
        naive={}
        for (i,j),(p,q) in fc.items():
            for (u,k),(r,t) in fc.items():
                x,y=naive.get((i+u,j+k),(0,0))
                naive[i+u,j+k]=(x+p*r-q*t,y+p*t+q*r)
        self.assertEqual(unpack(b),{k:q for k,q in naive.items() if q!=(0,0)})
        self.assertEqual((s+3-b+2*b-3-s).norm(),b.norm())
        with self.assertRaises(ValueError):
            _=l.Series(self.exe,5,0,0,l.HALF)

    def test_derivatives(self):
        a=[[0]*69 for _ in range(61)]
        a[60][68]=17
        a[17][1]=-23
        b=l.radial(a)
        for i,c,n in [(60,68,17),(17,1,-23)]:
            self.assertEqual(sum(r[c] for r in b),-i*i*n)
            self.assertEqual(sum((-1)**j*r[c] for j,r in enumerate(b)),(-1)**i*i*i*n)
        s=unpack(l.lift(self.exe,a))
        d=unpack(l.lift(self.exe,a,temporal=True))
        self.assertEqual(d,{(j,k):(-k*q,k*p) for (j,k),(p,q) in s.items()})

    def test_matrix_range(self):
        f=[[0]*69 for _ in range(61)]
        f[2][68]=1<<61
        x=mesh.samples(16,False)
        y=mesh.samples(128,True)
        cells,fee=mesh.cells(f,64,x,y)
        # At radii with cos(2 theta)=+-1 both incident chords include the peak.
        for j in (0,7,8,15):
            self.assertGreaterEqual(cells[j],Q//8)
        f[2][68]=1<<72
        with self.assertRaisesRegex(ValueError,'overflow'):
            mesh.cells(f,64,x,y)

    def test_cosines(self):
        roots=mesh.roots(64)
        self.assertEqual(roots[32],(0,0))
        for i,(a,b) in enumerate(roots):
            lo,hi=roots[64-i]
            self.assertEqual((lo,hi),(-b,-a))
        x,y=roots[16]
        self.assertLessEqual(x*x*2,Q*Q)
        self.assertGreaterEqual(y*y*2,Q*Q)

    def test_exponential(self):
        for x in [0,1,Q//100,3*Q,8*Q,16*Q]:
            a,b=exp_grid(x)
            t=F(x,Q)
            # Direct rational positive series independent of scaling and squaring.
            lower=sum(t**j/factorial(j) for j in range(160))
            self.assertLessEqual(F(a,Q),lower)
            self.assertGreaterEqual(F(b,Q),lower+2*t**160/factorial(160))

    def test_frequency_and_travel(self):
        pi=v.scalar_pi()
        p=F('3.141592653589793238462643383279502884197169')
        self.assertLess(p,pi[0])
        self.assertLess(pi[1],p+F('1e-42'))
        with self.assertRaisesRegex(ValueError,'twelve'):
            travel([F('1.72')]*2,[F('.16')]*2,pi)

    def test_prefix_controls(self):
        points=partition(16384,'4.8e-6')
        self.assertEqual(points[0],F('4.8e-6')*Q)
        self.assertEqual(points[-1],8*Q)
        self.assertTrue(all(x<y for x,y in zip(points,points[1:])))
        with self.assertRaisesRegex(ValueError,'unpriced'):
            partition(16384,'4e-6')
        # A single excessive angular derivative in the first cell breaks the bootstrap.
        giant=[(1,1,1,10**5*Q)]*4
        with self.assertRaises(ValueError):
            comparison(giant,16384,1,1)
        with self.assertRaisesRegex(ValueError,'residual'):
            comparison(giant,16384,1,upper('6e-12'))

    def test_parity(self):
        f=[[0]*69 for _ in range(61)]
        a=[[],f,[r[:] for r in f],f,f]
        v.fields(a)
        a[2][0][36]=1
        with self.assertRaisesRegex(ValueError,'parity'):
            v.fields(a)


if __name__=='__main__':
    unittest.main()
