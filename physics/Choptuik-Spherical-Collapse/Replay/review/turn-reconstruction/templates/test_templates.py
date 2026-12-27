"""Independent algebra tests and explicit rejection checks for reset templates."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from angular import samples, weight
from build import compile_kernel
from engine import kernel, radial_product
from jets import clock, face, powers, primitive, S
from raw import D, basis


def exact_mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
            out[abs(i-j)]+=x*y
    return out


def pure_recurrence(z,G,n,bits):
    # Direct double product, retaining every discarded coefficient.
    K=len(z)
    scale=2**bits
    q=[[0]*(n+1) for _ in range(K+len(G[0])-1)]
    costs=[]
    zero=[[0]*(n+1) for _ in range(K)]
    p=[[x for x in row] for row in zero]
    p[0][0]=scale
    prev=None
    for i,gg in enumerate(G):
        for j,x in enumerate(gg):
            for k,row in enumerate(p):
                for l,t in enumerate(row):
                    q[j+k][l]+=x*t
        if i==0:
            prev=p
            p=[row+[0]*(n+1-len(row)) for row in z]
            continue
        m=sum(abs(x) for row in p for x in row)
        if i+1==len(G):
            costs.append([m,0,0])
            break
        v=[[0]*(n+len(z[0])) for _ in range(K)]
        tail=0
        for j,row in enumerate(z):
            for k,a in enumerate(p):
                if j+k>=K:
                    tail+=2*sum(abs(x*y) for x in row for y in a)
                else:
                    for l,u in enumerate(exact_mul(row,a)):
                        v[j+k][l]+=u
        loss=0
        r=[]
        for k,row in enumerate(v):
            a=[]
            for l,t in enumerate(row):
                if l>n:
                    loss+=abs(t)
                else:
                    rounded=(2*t+scale)//(2*scale)
                    loss+=abs(t-scale*rounded)
                    a.append(rounded-prev[k][l])
            r.append(a)
        costs.append([m,loss,tail])
        prev,p=p,r
    return q,costs


class JetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory=TemporaryDirectory()
        cls.exe=Path(cls.directory.name)/'kernel'
        compile_kernel(cls.exe.parent)

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def test_signed_gmp_products_and_tail_charges(self):
        rng=Random(44333)
        for bits in (13,230):
            for k in (3,5,8):
                z=[[rng.randrange(-(1<<bits),1<<bits)//7 for _ in range(6)] for _ in range(k)]
                G=[[rng.randrange(-100,100) for _ in range(4)] for _ in range(8)]
                self.assertEqual(kernel(z,G,12,self.exe,bits),pure_recurrence(z,G,12,bits))

    def test_rejected_unsafe_packing(self):
        with self.assertRaises(subprocess.CalledProcessError):
            kernel([[0,1<<240],[0,0]],[[1],[1]],10,self.exe)

    def test_exact_radial_product(self):
        rng=Random(13)
        for n,m in ((1,73),(21,39),(303,123)):
            a=[rng.randrange(-S,S) for i in range(n)]
            b=[rng.randrange(-S*S,S*S) for i in range(m)]
            self.assertEqual(radial_product(a,b),exact_mul(a,b))

    def test_discrete_modes(self):
        # Exact axis values plus product-to-sum moments for FFT outputs.
        n=64
        for k in range(n+1):
            p=[0]*k+[S]
            row,err=samples(p,n)
            self.assertLess(err,S//(1<<90))
            for j,c in ((0,1),(n//2,(1,0,-1,0)[k%4]),(n,(-1)**k)):
                self.assertLessEqual(abs(row[j]-c*S),err)
            squares=sum(x*x*(1 if j in (0,n) else 2) for j,x in enumerate(row))
            exact=(2 if k in (0,n) else 1)*n*S*S
            self.assertLessEqual(abs(squares-exact),2*n*err*(2*S+err))

    def test_primitive(self):
        for i in range(40):
            p=[0]*i+[S]
            q=primitive(p)
            val=0 if i%2 else F(S,1-i*i)
            self.assertEqual(sum(q[::2]),sum(q[1::2]))
            self.assertLessEqual(abs(sum(q)-val),2*(i+1))

    def test_clock(self):
        E=[S//2,-S//32,S//256,S//2048,S//1024]
        a=[D//2,D//6]
        tube=clock(a,F(1),E,0,(1<<320,0),4)
        for s in (F(-1),F(-1,3),F(0),F(1,4),F(1)):
            u=sum(t*s**k for k,t in enumerate(E))/S
            r=(1-u)/(1+u)
            closure=sum(v*abs(s)**j for j,v in enumerate(tube))
            exact=sum(F(x,D)*s**j for j,x in enumerate(a))-1
            exact+=2*sum(r**j/j for j in range(1,201,2))
            self.assertLess(abs(exact)+2*r**201/(201*(1-r*r)),closure)
        with self.assertRaises(ValueError):
            clock(a,F(1),[0,0,0,0],0,(1,0),4)

    def test_time_projection(self):
        rows=[[[D//i for i in (3,5,7)],[D//7],[-D//99]],[[D//9],[-D//13],[D//11]]]
        a=[D*513//1000,D//2500,D//88000]
        cap=F(7,11)
        p=powers(a,3,cap)
        out,e=face(rows,p,cap)
        for u in (F(0),F(1,2),F(-1)):
            t=u*cap
            z=500*sum(F(x,D)*t**j for j,x in enumerate(a))-257
            exact=sum(F(sum(row),D)*t**i*z**j
                      for i,r in enumerate(rows) for j,row in enumerate(r))
            calc=sum(F(sum(row),S)*u**i for i,row in enumerate(out))
            self.assertLessEqual(abs(exact-calc),F(e,S))

    def test_weights_and_seams(self):
        knots=[5000]*129
        knots[64]=300
        for a,b in ((0,0),(-S,S),(0,S),(-S,0),(-S//5,S//3)):
            self.assertEqual(weight(knots,a,b),300*S)
        self.assertEqual(weight(knots,S//128,S),2650*S)
        self.assertEqual(weight(knots,S,S+1),5000*S)

    def test_cardinal(self):
        for m in (2,4):
            nodes=[F(j,11) for j in range(-m,m+1)]
            rows=basis(nodes)
            y=F(3,8)
            for j,col in enumerate(zip(*rows,strict=True)):
                expected=prod((y-x)/(nodes[j]-x) for x in nodes if x!=nodes[j])
                self.assertEqual(sum(x*y**i for i,x in enumerate(col)),expected)


if __name__=='__main__':
    unittest.main()
