"""Independent signed interval, transform and endpoint tests on a freshly built grid."""
from fractions import Fraction as F
from math import comb,factorial,isqrt
from random import Random
from pathlib import Path
import argparse
import subprocess
import unittest

import grid as g
from grid import D,HERE
from rebuild import FLAGS


def direct_at_cone(field,l,h,comp):
    # At xi=-1 all m rotations for phase 0, pi or 2pi are fourth roots.
    # T_j^(k)(-1)=(-1)^(j+k) prod_{r<k}(j^2-r^2)/(2r+1).
    # Powers of (xi-1) partial_xi expand via Stirling numbers of kind 2.
    S=[[1]]
    for k in range(1,5):
        prev=[0]+S[-1]+[0]
        S.append([prev[j]+j*prev[j+1] for j in range(k+1)])
    weights=[]
    for j in range(g.N+1):
        v=[(-1)**j]
        for r in range(4):
            num=2*(j*j-r*r)*v[-1]
            if num%(2*r+1):raise ValueError('integer derivative')
            v.append(num//(2*r+1))
        weights.append([sum(x*y for x,y in zip(row,v)) for row in S])
    totals=[[0]*5 for _ in range(3)]
    for m in range(int(comp==4),g.M+1,2):
        moments=[]
        for w in zip(*weights):
            moments.append(tuple(sum(t[c]*u for t,u in zip(field[m],w)) for c in (0,1)))
        for k in range(5):
            for j in range(k+1):
                x,y=moments[j]
                factor=comb(k,j)*(2*l)**j*(m*h)**(k-j)
                for s,row in enumerate(totals):
                    row[k]+=factor*(x,-y,-x,y)[(s*m+k-j)%4]
    return [[F(x,g.RAW*factorial(k)*(2*g.Q)**k) for k,x in enumerate(row)]
            for row in totals]


def between(lo,hi):
    return (lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator))


class Lattice(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe=work/'probe'
        cls.data=work/'check/synthesis.bin'
        subprocess.run([compiler,*FLAGS,HERE/'probe.cpp','-o',cls.exe],check=True)
        cls.stream=cls.get(cls.data)

    @classmethod
    def get(cls,*args,inp=''):
        output=subprocess.check_output([cls.exe,*args],text=True,input=inp)
        return [list(map(int,row.split())) for row in output.splitlines()]

    def test_signed_products_and_quotients(self):
        rng=Random(177)
        pairs=[(-D,3*D,4096,D,-2),(-D,-3,-5,-2,-2),(0,0,-5,3,0)]
        for i in range(2500):
            a,b=sorted(rng.randrange(-7*D,7*D) for _ in range(2))
            c,d=sorted(rng.randrange(-4*D,4*D) for _ in range(2))
            if i%3==0 or 0<c<4096:c,d=sorted([D+abs(c),D+abs(d)])
            pairs.append((a,b,c,d,rng.randrange(-12,13)))
        stream=self.get(inp=''.join(' '.join(map(str,r))+'\n' for r in pairs))
        for (a,b,c,d,k),out in zip(pairs,stream,strict=True):
            def bounds(nums):
                return list(between(min(nums),max(nums)))
            exp=bounds([F(x*y,D) for x in (a,b) for y in (c,d)])
            exp+=sorted([a*k,b*k])+bounds([F(x*x,D) for x in (a,b,max(a,min(0,b)))])
            exp+=[a+c,b+d,a-d,b-c]
            if c>0:exp+=bounds([F(x*D,y) for x in (a,b) for y in (c,d)])
            self.assertEqual(out,exp)

    def test_analytic(self):
        for j,(a,b,c,d,v,w) in enumerate(self.get('analytic'),1):
            den=2*j+1
            log=sum(F(2,k*den**k) for k in range(1,26,2))
            self.assertTrue(a<=log*D<=(log+F(3,den**27))*D<=b)
            x=F(j-4096,512)
            low=F(1)
            for k in range(72,0,-1):
                low=1+abs(x)*low/k
            high=low+2*abs(x)**73/factorial(73)
            if x<0:low,high=1/high,1/low
            self.assertTrue(c<=D*low<=D*high<=d)
            self.assertEqual([v,w],[1+isqrt(j*D*D-h) for h in (2,1)])

    def test_cone_rotation_and_derivatives(self):
        nu,fields=g.reference()
        _,lg,ell,_=g.constants(nu)
        for comp in [2,4]:
            oracle=direct_at_cone(fields[comp],g.center(*lg,g.Q),g.center(*ell,g.Q),comp)
            for i,row in enumerate(oracle):
                for k,x in enumerate(row):
                    y=self.stream[i][k+5*(comp==4)]
                    self.assertLess(abs(x-F(y,D)),F('1e-8'))

    def test_synthetic_jet(self):
        # Check all cells at their two ends and middle points. The power of
        # two is bounded independently by a direct 40th order exponential.
        lg=sum(F(1,j*2**j) for j in range(1,101))
        n=len(self.stream)-3
        self.assertEqual(n,1024)
        for idx in range(2*n+1):
            x=lg*F(2*n-idx,2*n)
            t=F(1)
            for j in range(40,0,-1):t=1+x*t/j
            # The rational point is within 2^-96 of 2^(1-z).
            t=F(round(t*(1<<105)),1<<105)
            y=2-t
            values=[F(factorial(j),4*t**(j+1)) for j in range(5)]
            true=[y,lg*t,*values[:2]]+[(2+j)*values[j]+y*values[j+1] for j in range(4)]
            for i in {(idx-1)//2,idx//2}:
                if i<0 or i>=n:continue
                stream=self.stream[3+i]
                for value,a,b in zip(true,stream[::2],stream[1::2],strict=True):
                    self.assertTrue(F(a,D)<=value<=F(b,D),(idx,i))

    def test_truncation_and_extra_bytes(self):
        buf=self.data.read_bytes()
        for i,st in enumerate([buf[:-8],buf+b'X',bytes(64)]):
            f=work/('malformed%d.bin'%i)
            f.write_bytes(st)
            r=subprocess.run([work/'slabs',f,'1'],capture_output=True)
            self.assertEqual(r.returncode,1)
            self.assertFalse(r.stdout)
            f.unlink()

    def test_roundoff_budget(self):
        self.assertLess(F(23600+500,g.C)+F(100000,g.P)+F(2,D),F('1e-8'))
        self.assertLess(F(2,2**14*factorial(14)),F(1,D))
        self.assertLess(F(3,23*3**23),F(1,D))
        self.assertLess(59*2*g.P*g.P,1<<127)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--compiler',default='clang++')
    args,rest=p.parse_known_args()
    work=args.work.resolve()
    compiler=args.compiler
    unittest.main(argv=['test_grid',*rest])
