"""Local positive tests and fault injection, independent of saved outputs."""
import math
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import numpy as np

import panels as p
import rational_strip as s


class IntegerControl(unittest.TestCase):
    def test_mismatched_spatial_hash(self):
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            inputs = {}
            for name in ("spatial.npy", "spatial_tail.npy"):
                (folder/name).write_bytes(b"synthetic")
                inputs[name] = p.digest(folder/name)
            p.write(folder/"certificate.json", {"sha256":inputs})
            (folder/"spatial_tail.npy").write_bytes(b"mutated")
            with self.assertRaisesRegex(ArithmeticError,"spatial digest"):
                p.produce(folder,folder)

    def test_binary64_and_signed_truncation(self):
        x = np.array([0., -0., 3.25, -9.145, .375, -1.e-27, -5.e-324,
                      5.e-324, 2.**-1022, math.nextafter(2048.,0.)],dtype="<f8")
        expect = [int(F.from_float(v)*p.U) for v in x.tolist()]
        self.assertEqual(p.lattice(x).tolist(),expect)
        with self.assertRaises(ArithmeticError):
            p.lattice(x,exact=True)
        for bad in [2048.,-2048.,np.nan,np.inf,-np.inf]:
            with self.assertRaises(ArithmeticError):
                p.lattice(np.array([bad],dtype="<f8"))
        for x in [-(1 << 63),1 << 62]:
            with self.assertRaises(ArithmeticError):
                p.guard(np.array([x],dtype="<i8"),2)

    def test_frobenius_integers(self):
        x = np.array([-(1<<63), (1<<62)+1, 0, -1],dtype="<i8")
        self.assertEqual(p.normsq(x),2**126+(2**62+1)**2+1)
        v = np.array([-1.,.5],dtype="<f8")
        self.assertEqual(p.squared_error(v,p.lattice(v)),0)
        self.assertEqual(p.squared_error(v,p.lattice(v)+1),2<<80)

    def test_actual_cyclic_seam(self):
        A = np.arange(p.J,dtype="<i8")[:,None,None]**2
        for k in (0,1,p.J-2,p.J-1):
            for j in (2,6):
                xs = [(i%p.J)**2 for i in range(k-j//2,k+j//2+1)]
                for _ in range(j):
                    xs = [b-a for a,b in zip(xs,xs[1:])]
                self.assertEqual(p.diff(A,j,k).item(),xs[0])

    def test_proposal_verification_and_faults(self):
        arr = np.arange(90,dtype="<i8").reshape(6,3,5)
        block = (arr**5*17)%1037 - 550
        for i,t in enumerate(p.stencils()):
            proposal = p.make_panel(block,t)
            residual, norm = p.check_panel(proposal,block,i)
            self.assertGreater(residual,0)
            self.assertGreater(norm,0)
            for d in (-1,1):
                for k in range(6):
                    broken = proposal.copy()
                    broken[k,0,0] += d
                    with self.assertRaises(ArithmeticError):
                        p.check_panel(broken,block,i)

    def test_signed_degree_five(self):
        for i,t in enumerate(p.stencils()):
            coeffs = [2,-1,5,-4,-9,-7]
            yy = [sum(b*(2*j-i)**k for k,b in enumerate(coeffs))
                  for j in range(-2,4)]
            block = np.array(yy,dtype="<i8")[:,None,None]
            proposal = p.make_panel(block,t)
            self.assertEqual(proposal.flatten().tolist(),coeffs)
            self.assertEqual(p.check_panel(proposal,block,i)[0],0)

    def test_bad_bounds(self):
        row = dict(panels=[[0,0]]*2,Q2=[0]*6,P6=0,low_residual=0)
        values = F("1e-15")
        def check(rows):
            return p.certify(values,[values]*6,values,rows)
        self.assertLess(check([row]*p.J)["low_error"],p.P_LIMIT)
        with self.assertRaises(ArithmeticError):
            check([row]*(p.J-1))
        for key,v in [("Q2",[1 << 84]*6), ("P6",1 << 84), ("low_residual",1 << 164)]:
            with self.assertRaises(ArithmeticError):
                check([row]*(p.J-1)+[dict(row,**{key:v})])


class StripControl(unittest.TestCase):
    def test_markov_and_cosine_data(self):
        for i in (0,1,141,1024,2047,2048):
            z = F(-i,s.CELLS)
            a,b = F(1),z
            for value in s.chebyshev(i):
                self.assertLessEqual(F(value,s.S),a)
                self.assertGreater(F(value+1,s.S),a)
                a,b = b,2*z*b-a
        for p in range(7):
            rho = F(4,5)
            self.assertEqual(s.moment(p,rho),max(k**p*rho**k for k in range(200)))

    def test_exp_and_separation(self):
        for x in (F(0), F(1,17), F(12), F(100)):
            self.assertGreaterEqual(s.expup(x),
                                    sum(x**j/math.factorial(j) for j in range(100)))
        with self.assertRaises(ArithmeticError):
            s.Jet(1).inverse(F(0))
        with self.assertRaises(ArithmeticError):
            s.expup(F(-1))

    def test_derivative_algebra(self):
        g = s.Jet(1,2,3,4)
        self.assertEqual(g.inverse(F(1)),(1,2,7,24))
        self.assertEqual(g.dx()[:3],(2,6,12))
        self.assertEqual((g*g)[:4],(1,4,10,20))
        h = s.exponential(F(1),s.Jet(1))
        for v,k in zip(h,range(4)):
            self.assertLessEqual(F(1,math.factorial(k)),v)
            self.assertLess(v,F(1,math.factorial(k))+F(1,s.S))


if __name__ == "__main__":
    unittest.main()
