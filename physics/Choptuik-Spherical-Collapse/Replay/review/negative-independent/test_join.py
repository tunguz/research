"""Checks and deliberate failures for Fourier interpolation, seams and weak cuts."""
import json
import math
import struct
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from flint import arb,ctx
from collect import hits, Scan, columns
from joins import join, exp_upper, edge_pads
from face import integrated_range
from run import Q, HERE
from nominal import sampled, bound_H, powers


class Checks(unittest.TestCase):
    def setUp(self):
        ctx.prec=224

    def test_signed_dft(self):
        # u phase, z=2y-1. L=1, M=-2+u z, Y=y, E=1,
        # target 2+3u^2 T_3(z). The constant cancels identically.
        a=arb
        fields=([[a(1)]],[[a(-2),a(0)],[a(0),a(1)]],[[a(.5),a(.5)]],
                [[a(2),a(0),a(0),a(0)],[a(0)]*4,[a(0),a(0),a(0),a(3)]])
        c=sampled(fields,12,8)
        for i,row in enumerate(c):
            for j,x in enumerate(row):
                expected={(1,1):1,(2,3):3}.get((i,j),0)
                self.assertTrue(x.contains(expected) and abs(x-expected)<arb("1e-40"))

    def test_nyquist(self):
        # Nominal mismatch is T_8(z). The Nyquist coefficient is not doubled.
        fields=([[arb(1)]],[[arb(0)]],[[arb(.5),arb(.5)]],
                [[arb(0)]*8+[arb(1)]])
        self.assertTrue(sampled(fields,6,8)[0][8].contains(1))

    def test_conversion(self):
        for n,row in enumerate(powers([[arb(i==j) for j in range(14)] for i in range(14)])):
            for p in range(5):
                x=arb(p)/4
                self.assertTrue(sum(c*x**j for j,c in enumerate(row)).contains(x.chebyshev_t(n)))

    def test_disk_pole(self):
        # E=1-u/2 vanishes on the proposed disk.
        with self.assertRaises(ValueError):
            bound_H(([[1]],[[1]],[[arb(1)],[arb(-.5)]],[[1,2]]),arb(3),arb(1))

    def test_shared_edge(self):
        s=10**9
        for k,m,n in [(470,124,178),(490,150,169),(500,165,162),(510,180,155)]:
            key=k*s
            self.assertEqual(len(hits([key,key,-m*s,-m*s,-n*s,n*s])),2)
            for q,w in [(m*s-1,n*s),(m*s,n*s+1)]:
                with self.assertRaises(ValueError):
                    hits([key,key,q,q,-w,w])

    def test_q_crosses_zero(self):
        with self.assertRaises(ValueError):
            hits([491*10**9,492*10**9,-200*10**9,201*10**9,0,0])

    def test_trace_guard(self):
        for used in [math.nan,1/1024,1/512]:
            with self.assertRaises(ValueError):
                Scan().put([1/1024,used,2.]+[0.]*14,True)

    def test_terminal_peak(self):
        with TemporaryDirectory() as name:
            p=Path(name)/"out"
            p.write_bytes(struct.pack("<4d",1,1,1,2))
            with self.assertRaises(ValueError): columns(p,1,1)
            with self.assertRaises(ValueError): columns(p,2,1)

    def test_face_tensor(self):
        for j in range(9):
            for k in range(8):
                l,h=integrated_range([Q(i)**j for i in range(9)],k)
                self.assertEqual((l,h),(Q(k)**j,Q(k+1)**j))

    def test_exponential(self):
        for x in [Q(0),Q(1,10**12),Q(1,100),Q(1,2),Q(22,5),Q(5)]:
            self.assertTrue(arb(str(exp_upper(x)))>=(arb(str(x))).exp())
        with self.assertRaises(ValueError): edge_pads(Q(35))

    def test_corrupt_section(self):
        for kind,block,key in [
            ("cut","gain","normalized"),("pred","gain","input"),
            ("cut","clock","residual"),("pred","clock","clock_tail"),
            ("pred","nominal","weighted"),("cut","nominal","weighted")]:
            data=json.loads((HERE/"moving.json").read_bytes())
            self.assertEqual(len(join(data)),14)
            target=data[kind][block]
            if key=="weighted":
                target[key][0]="1"
            else:
                target[key]="1e12"
            with self.assertRaises(ValueError):
                join(data)


if __name__=="__main__":
    unittest.main()
