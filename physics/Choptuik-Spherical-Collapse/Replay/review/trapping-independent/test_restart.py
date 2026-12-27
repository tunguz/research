"""Synthetic rational controls for a fixed-radius terminal chart.

No project data files are read. Model fields are bivariate power polynomials
in (y,lambda), transformed to Chebyshev form only for the C++ input. The
comparison values come from exact antiderivatives in the power basis.
"""
from fractions import Fraction as Q
from math import comb
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent


def add(p, q):
    result = p.copy()
    for index, coefficient in q.items():
        result[index] = result.get(index, 0) + coefficient
    return result


def mul(p, q):
    result = {}
    for (i, j), x in p.items():
        for (k, m), y in q.items():
            index = i+k, j+m
            result[index] = result.get(index, 0) + x*y
    return result


def integral(p):
    return {(i+1, j): Q(x, i+1) for (i, j), x in p.items()}


def at_phase(p, t):
    a = [Q(0)]*(1+max(i for i, _ in p))
    for (i, j), c in p.items():
        a[i] += c*t**j

    def value(y):
        total = a[-1]
        for x in reversed(a[:-1]):
            total = total*y+x
        return total
    return value


def pack(p):
    """Use y^i = cos^(2i)(theta/2) with cos(theta)=2y-1."""
    a = [Q(0)]*(9*193)
    for (i, j), x in p.items():
        for k in range(i+1):
            a[193*j+k] += x*Q((1 if k==0 else 2)*comb(2*i,i+k), 4**i)
    if not all(float(x)==x for x in a):
        raise ValueError('coefficient not exactly binary64')
    return b''.join(struct.pack('<dd', x, x) for x in a)


class RestartControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.exe = Path(temp.name)/'restart-probe'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        '-fno-fast-math', '-frounding-math', '-ffp-contract=off',
                        str(HERE/'restart_probe.cpp'), '-o', str(cls.exe)], check=True)

    def enclosed(self, L, D):
        M = mul(L,D)
        result = subprocess.run([str(self.exe)], input=pack(L)+pack(M),
                                capture_output=True, check=True)
        data = list(struct.iter_unpack('<dd', result.stdout))
        self.assertEqual(len(data), 3073)
        count = 0
        for sign in [-1, 1, 0]:
            # For every y in [0,1], the density factor lies in [1-a,1+a].
            # Thus |log(factor)| <= a/(1-a). The M error is bounded
            # pointwise by the sum of absolute power coefficients.
            a = Q(4997,10**7)
            self.assertLess(a/(1-a), Q(1,2000))
            factor = {(0,0):1+sign*a, (1,0):-2*sign*a}
            drift = {(1,0):sign*Q(1,1000)}
            actual_L, actual_D = mul(L,factor), add(D,drift)
            residual = add(mul(actual_L,actual_D), {k:-x for k,x in M.items()})
            self.assertLess(sum(abs(c) for c in residual.values()), Q(1,2500))
            R = integral(actual_L)
            J = integral(mul(R,actual_D))
            for t in [Q(-1), Q(-1,3), Q(0), Q(3,7), Q(1)]:
                l,d,r,j = (at_phase(p,t) for p in (actual_L,actual_D,R,J))
                e = r(Q(1))
                for k in range(3073):
                    y = Q(k,3072)
                    rho = r(y)
                    x, w = rho/e, e*d(y)/l(y)
                    n = e*j(y)/rho**2 if k else w/2
                    if x <= Q(1,10):
                        index = min(511,int(5120*x))
                        self.assertTrue(data[index][0] <= w <= data[index][1])
                        self.assertTrue(data[index+512][0] <= n <= data[index+512][1])
                        count += 2
                    if x >= Q(1,10):
                        index = 1024+int((10*x-1)*2048/9)
                        self.assertTrue(data[index][0] <= n <= data[index][1])
                        count += 1
        self.assertGreater(count,50000)

    def test_constant_proposal(self):
        self.enclosed({(0,0):Q(3,16)}, {(0,0):Q(1,8)})

    def test_eighth_degree_phase(self):
        self.enclosed({(0,0):Q(3,16), (1,0):Q(-1,64), (2,1):Q(1,2048),
                       (1,2):Q(1,4096), (2,3):Q(1,8192)},
                      {(0,0):Q(-1,8), (4,0):Q(1,4), (2,1):Q(-1,64),
                       (0,5):Q(1,16384)})

    def test_reject_loss_of_positive_density(self):
        packet = pack({(0,0): Q(1), (1,0): Q(-2)}) + pack({})
        result = subprocess.run([str(self.exe)], input=packet, capture_output=True)
        self.assertNotEqual(result.returncode,0)
        self.assertIn(b'terminal positivity',result.stderr)


if __name__ == '__main__':
    unittest.main()
