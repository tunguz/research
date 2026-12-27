"""Synthetic exact tests and controls for the two signed transport methods."""
from fractions import Fraction as F
from math import factorial
from random import Random
import unittest

import audit
import verify as v


def exp_bounds(x):
    y=abs(x)
    l=sum(y**k/factorial(k) for k in range(62))
    h=l+2*y**62/factorial(62)
    return (l,h) if x>=0 else (1/h,1/l)


def synthetic(n=16):
    # Deliberately simple phase and coefficient lattice.
    slab=[128,256,42,7,13,21,113,7,4,16,612,578,24,246]
    return dict(units=512,nt=n,nr=4,rows=[slab[:] for _ in range(n)],clock_lower=[128]*n)


class Matrix(unittest.TestCase):
    def test_scalar(self):
        for j in range(-39,40):
            x=F(j,64)
            l,h=exp_bounds(x)
            a=F(v.exp_hi(int(v.Q*x)),v.Q)
            self.assertTrue(h<=a<=h+F(1,10**32))
            lo,hi=audit.damping(int(abs(x)*audit.S))
            b,c=exp_bounds(-abs(x))
            self.assertTrue(F(lo,audit.S)<=b<=c<=F(hi,audit.S))
        with self.assertRaises(ValueError):
            v.exp_hi(-v.Q-1)
        with self.assertRaises(ValueError):
            audit.damping(-1)

    def test_diagonal_and_partial(self):
        e=[v.exp_hi(-v.Q//2),v.exp_hi(v.Q//2)]
        end,peak=v.advance([v.Q,v.Q],e,[[],[]])
        self.assertEqual([v.Q,end[1]],peak)
        self.assertEqual(e,end)
        self.assertTrue(end[0]<v.Q<end[1])

    def test_nilpotent(self):
        # The DAG contains one path of each admissible length to the fifth row.
        off=[[]]+[[(i-1,(i+1)*v.Q)] for i in range(1,5)]
        end,peak=v.advance([v.Q]*5,[v.Q]*5,off)
        self.assertEqual(peak,end)
        # Row i = sum_{m=0}^i (i+1)!/((i+1-m)! m!) = 2^(i+1)-1.
        self.assertEqual(end,[v.Q*((1<<(i+1))-1) for i in range(5)])
        with self.assertRaises(ValueError):
            v.advance([v.Q],[v.Q],[[(0,1)]])

    def test_opposing_diagonals(self):
        # x'= -x, y'= y+3x, x(0)=y(0)=1.
        e=[v.exp_hi(-v.Q),v.exp_hi(v.Q)]
        end,peak=v.advance([v.Q,v.Q],e,[[],[(0,3*v.Q)]])
        for j in range(11):
            t=F(j,10)
            a,b=exp_bounds(-t)
            _,d=exp_bounds(t)
            self.assertTrue(b*v.Q<=peak[0] and (5*d-3*a)*v.Q<=2*peak[1])
        self.assertEqual(peak[1],end[1])
        self.assertLess(end[0],peak[0])

    def test_zero_and_width(self):
        a=synthetic()['rows'][0]
        mult,edges=v.diagonal_and_edges(a,512,(F(),F(1,100)))
        self.assertEqual(mult[2:],[v.Q]*3)
        for m in [(F(-1),F(1)),(F(1,8),F(1,9)),(F(1),F(1))]:
            with self.assertRaises(ValueError):
                v.diagonal_and_edges(a,512,m)
        e,edges=v.diagonal_and_edges(a,512,(F(),F()))
        x=v.start_vector()
        self.assertEqual(v.advance(x,e,edges),(x,x))

    def test_two_series(self):
        random=Random(93)
        for _ in range(90):
            a=[random.randrange(1,128) for k in range(14)]
            lo,hi=sorted(F(random.randrange(1,25),10000) for j in range(2))
            x=[random.randrange(1,200) for k in range(5)]
            end,peak=v.advance([z*v.Q for z in x],*v.diagonal_and_edges(a,128,(lo,hi)))
            a0,a1=audit.step([z*audit.S for z in x],a,128,lo,hi)
            for u,w in zip(end+peak,a0+a1,strict=True):
                self.assertLessEqual(w*v.Q,u*audit.S)
                self.assertLess(F(u,v.Q)-F(w,audit.S),F(1,1000))

    def test_c1_independence(self):
        a=synthetic()['rows'][0]
        x=v.start_vector()
        clock=(F(1,10),F(3,20))
        r=v.advance(x,*v.diagonal_and_edges(a,512,clock))
        x[4]*=10**8
        a[10:13]=[10**8,10**9,10**10]
        s=v.advance(x,*v.diagonal_and_edges(a,512,clock))
        for i in range(2):
            self.assertEqual(r[i][:4],s[i][:4])
            self.assertGreater(s[i][4],r[i][4])


class Windows(unittest.TestCase):
    def test_coverage(self):
        s=synthetic()
        a={'pi':(F('3.14'),F('3.15')),'T':(F('1.57'),F('1.575')),
           'phi':(F('1.30'),F('1.31'))}
        w={'clock':F(1,5)}
        cycle=v.schedule(s,a,w)
        self.assertEqual([k for k,_,_ in cycle],list(range(3,16))+list(range(4)))
        for j in range(11):
            pi=F('3.14')+F(j,1000)
            for l in range(11):
                phi=F('1.30')+F(l,1000)
                step=2*pi/s['nt']
                lengths=[4*step-phi]+[step]*15+[phi-3*step]
                self.assertEqual(sum(lengths),2*pi)
                for u,(_,lo,hi) in zip(lengths,cycle,strict=True):
                    self.assertTrue(lo<=u/4<=hi)
        a['phi']=F('1.15'),F('1.20')
        with self.assertRaises(ValueError):
            v.schedule(s,a,w)

    def test_extension(self):
        turn=[(k,F(j,100),F(j+2,100)) for k,j in enumerate([1,4,2,4])]
        for stop in range(12):
            needed=F(stop,100)
            visits=v.extension(turn,needed)
            for i in range(81):
                left=needed
                for k,lo,hi in visits:
                    width=turn[k][1]+F(i//(3**k)%3,100)
                    self.assertTrue(lo<=min(left,width)<=hi)
                    left=max(0,left-width)
                self.assertEqual(left,0)
        with self.assertRaises(ValueError):
            v.extension(turn,F(1))

    def test_strict_guard(self):
        signals=dict(slope=16,tight=18,before=1,after=1,interior=1)
        gains=dict(peak=[v.Q]*5,slope=0)
        with self.assertRaisesRegex(ValueError,'wave bootstrap'):
            v.claims(v.GUARD,gains,gains,gains,signals)
        with self.assertRaisesRegex(ValueError,'opposite signs'):
            v.claims(F('1e-8'),gains,gains,gains,dict(signals,after=0))
        with self.assertRaisesRegex(ValueError,'timing bracket'):
            v.claims(F('1e-8'),gains,gains,gains,dict(signals,tight=F('1e-6')))

    def test_bad_rows(self):
        for i,vv in [(0,0),(1,-1),(2,0.1),(13,512)]:
            s=synthetic()
            s['rows'][7][i]=vv
            with self.assertRaisesRegex(ValueError,'row or clock'):
                v.read_inputs(s,{})


if __name__=='__main__':
    unittest.main()
