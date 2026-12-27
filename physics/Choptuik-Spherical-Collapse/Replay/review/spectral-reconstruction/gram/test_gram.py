"""Analytic controls independent of the RT array or any previous reports."""
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import unittest
from unittest.mock import Mock, patch
import numpy as np
from flint import arb, arb_mat, ctx

spec = spec_from_file_location('gram_solver', Path(__file__).with_name('build.py'))
g = module_from_spec(spec)
spec.loader.exec_module(g)


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = ctx.prec
        placeholder = Mock(shape=(2048,6,81,81), dtype=np.dtype('<f8'))
        placeholder.flags.c_contiguous = True
        with patch.object(np, 'load', return_value=placeholder):
            g.setup('',[(1,-3),(0,0)])
        g.table = np.zeros((1,6,81,81), dtype='<f8')

    @classmethod
    def tearDownClass(cls):
        ctx.prec = cls.old

    def test_signed_export(self):
        for sign in (1,-1):
            for v in (-992515,-1,0,7,95119):
                x = arb((sign*(8*v+3),-195))
                a,b = -g.ceiling(-x),g.ceiling(x)
                self.assertTrue(8*a<sign*(8*v+3)<8*b)
                self.assertEqual(b-a,1)
                record = g.pair(a,b)
                self.assertEqual(a,int.from_bytes(record[:26],'little',signed=True))
                self.assertEqual(b,int.from_bytes(record[26:],'little',signed=True))
        with self.assertRaises(OverflowError):
            g.pair(0,1<<207)

    def test_lattice_failure(self):
        for v in (2.0**-43,129.0,float('nan')):
            g.table[0,1,3,80] = v
            with self.assertRaises(ValueError):
                g.field(0)
        g.table.fill(0)

    def test_dilation(self):
        G = -(g.dil+g.dil.transpose())/g.speed-g.e.transpose()*g.e
        K = arb_mat(g.ident)
        K[0,0] = 0
        self.assertTrue(G.contains(K))
        self.assertTrue((g.e*g.e.transpose())[0,0].contains(6400))

    def test_both_ends(self):
        # Sparse nilpotent H(r) = (3-6r+3r²) e_3 e_70^T. U and W terminate.
        H = []
        for x in (3,-6,3):
            v = arb_mat(81,81)
            v[3,70] = x
            H.append(v)
        U,d,T = g.solve(H,arb(4),order=3)
        V,f,R = g.solve(g.backward(H),arb(4),order=3)
        self.assertTrue(T.overlaps(R.transpose()))
        self.assertTrue(T[3,70].contains(1))
        self.assertTrue(d<arb((1,-160)) and f<arb((1,-160)))
        # r ↦ (1-(1-r)^3), reversed r ↦ r³.
        self.assertTrue(all(A[3,70].contains(x) for A,x in zip(U,[0,3,-3,1],strict=True)))
        self.assertTrue(all(A[70,3].contains(x) for A,x in zip(V,[0,0,0,1],strict=True)))
        obs = g.grams(U,d,arb(4),False)
        ctl = g.grams(V,f,arb(4),True)
        self.assertTrue((obs[0][3,70]/g.h).contains(arb(3)/4))
        self.assertTrue((obs[0][70,70]/g.h).overlaps(arb(9)/14))
        self.assertTrue((obs[2][70,70]/g.h).contains(1))
        self.assertTrue((ctl[0][3,3]/g.h).overlaps(arb(8)/7))
        self.assertTrue((ctl[1][3,3]/g.h).overlaps(arb(5)+arb(5*139).sqrt()/2+arb(139)/7))

    def test_residual(self):
        v = arb_mat(81,81)
        v[0,0] = -1
        v[1,1] = 1
        for p in (2,5,8):
            _,d,T = g.solve([v],arb(1).exp(),order=p)
            self.assertTrue(T[0,0].overlaps(arb(-1).exp()) and T[1,1].overlaps(arb(1).exp()))
            self.assertTrue(d>0)

    def test_concatenation_order(self):
        F,G = arb_mat(g.ident),arb_mat(g.ident)
        F[15,22] = 1
        G[22,15] = -2
        Y = [g.ident*k for k in (1,2)]
        P = [g.ident*k for k in (2,5,7)]
        Z = arb_mat(81,81)
        T,O,C,H,_ = g.merge((F,[Z]*3,Y,[0]*6,None),(G,P,[Z]*2,[0]*6,None))
        self.assertEqual(T[22,22],-1)
        self.assertEqual(T[15,15],1)
        self.assertEqual(O[2][22,22],14)
        self.assertEqual(C[1][22,22],10)
        self.assertEqual(H,[81*i*j for i in (2,5,7) for j in (1,2)])

    def test_triangle(self):
        # Compare against two-endpoint secant integration and constant lower bound.
        for beta in (arb(1),arb(40)):
            H = g.costs(beta,[arb_mat(81,81)]*3)
            for j,d in enumerate(g.RANKS):
                self.assertTrue(H[2*j]>d*g.h*g.h/2)
                self.assertTrue(H[2*j]<d*g.h*g.h*(2+(2*g.h*beta).exp())/6)
        with self.assertRaises(ValueError):
            g.costs(arb(0),[arb_mat(81,81)]*3)


if __name__ == '__main__':
    unittest.main()
