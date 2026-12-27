"""Rational cross-checks and rejection tests for the one-turn interfaces."""
import itertools
import unittest
from fractions import Fraction as F
from unittest.mock import patch

from grid import Grid, I, ONE, Q, floor_weight, incident, knots
from moving import change, derivative, primitive, time_derivative
import chain


def val(a,x):
    # Independent evaluation through direct Chebyshev recurrence.
    z=2*x-1
    a0,a1=1,z
    total=0
    for v in a:
        total+=v*a0
        a0,a1=a1,2*z*a1-a0
    return F(total)


def read(k):
    return chain.read(chain.HERE/(k+'.json'))


class Arithmetic(unittest.TestCase):
    def test_signed(self):
        for x,y in itertools.product([I(-3*Q,1),I(0,Q),I(-123,-14),I(1,12)],repeat=2):
            p=x*y
            for l,h in itertools.product([x.l,x.h],[y.l,y.h]):
                self.assertLessEqual(p.l*Q,l*h)
                self.assertGreaterEqual(p.h*Q,l*h)
                if y.l>0:
                    b=x/y
                    self.assertLessEqual(b.l,F(l*Q,h))
                    self.assertGreaterEqual(b.h,F(l*Q,h))
            self.assertEqual(x.times(-2).l,-2*x.h)
        with self.assertRaises(ValueError):
            ONE/I(-1,1)

    def test_complete_cells(self):
        g=Grid(16)
        a=[53*(-1)**j*(31*j-95) for j in range(61)]
        a[4]=1<<95
        d=31**21
        (cells,)=g.ranges([(a,d,7)])
        for j in range(513):
            x=F(j,512)
            exact=val(a,x)*Q/d
            cut=[b for c,b in zip(g.cells,cells,strict=True) if c.l<=x*Q<=c.h]
            self.assertTrue(cut)
            self.assertTrue(any(v.l+7<=exact<=v.h-7 for v in cut))
        with self.assertRaises(ValueError):
            Grid(42)

    def test_seams(self):
        for j in range(1025):
            x=Q*j//1024
            self.assertEqual(list(incident(I(x,x))),[k for k in (j-1,j) if 0<=k<1024])
        for j in range(129):
            x=Q*j//128
            self.assertEqual(floor_weight(I(x,x)),knots()[j]*Q//10000)
        self.assertEqual(floor_weight(I(0,Q)),min(knots())*Q//10000)

    def test_calculus(self):
        for degree in range(12):
            a=[(-13)**j+5 for j in range(degree+1)]
            p,d=primitive(a,31)
            self.assertEqual(val(p,0),0)
            self.assertEqual(val(p,1)/d,sum(F(x,31*(1-i*i)) for i,x in enumerate(a) if i%2==0))
            self.assertEqual([F(z,d) for z in derivative(p)],[F(z,31) for z in a])

    def test_recenter(self):
        data=[[[3,1],[-2],[7,10,-8]],[[0,2],[8,-1,2]],[[-12,1]]]
        a,c,b=F(3,4),F(-2,5),F(31,50)
        rows=change(data,13,a,c,b)
        for x,u,v in itertools.product([F(2,7),F(1,2),F(1)],[-1,F(1,8),1],[-1,F(-1,8),1]):
            def evaluate(p):
                return sum(val(f,x)*v**i*u**j/d for (i,j),(f,d) in p.items())
            exact=slope=0
            for i,t in enumerate(data):
                for j,g in enumerate(t):
                    base=val(g,x)*(v*a)**i/13
                    exact+=base*(c+b*u)**j
                    if j:
                        slope+=500*j*base*(c+b*u)**(j-1)
            self.assertEqual(evaluate(rows),exact)
            self.assertEqual(evaluate(time_derivative(rows,b)),slope)


class Interfaces(unittest.TestCase):
    def test_bootstrap(self):
        d=chain.check_window(read('profiles'),read('window/certificate'))
        self.assertLess(F(d['sharper_entry']),F('.001632'))
        self.assertEqual(d,read('induction'))
        p=read('profiles')
        p['upper']['trial_slope']=Q
        with self.assertRaisesRegex(ValueError,'trial_slope'):
            chain.check_window(p,read('window/certificate'))

    def test_edge(self):
        b=read('boundary/certificate')
        chain.check_boundary(b)
        b['edge']['mismatch'][2][1]=1<<176
        with self.assertRaisesRegex(ValueError,'uniform face'):
            chain.check_boundary(b)

    def test_guard(self):
        flow=read('flow')
        chain.check_flow(flow)
        flow['base']['guard_min']='1e-9'
        with self.assertRaisesRegex(ValueError,'base tube'):
            chain.check_flow(flow)

    def test_alignment(self):
        flow,t,m=read('flow'),read('templates/certificate'),read('moving')
        chain.check_sections(m,t,flow)
        m['rows']['negative']['terminal']=flow['plus']['terminal']
        with self.assertRaisesRegex(ValueError,'section link'):
            chain.check_sections(m,t,flow)

    def test_pads(self):
        flow,t,m=read('flow'),read('templates/certificate'),read('moving')
        m['rows']['positive']['X_tau']=Q*100000
        with self.assertRaisesRegex(ValueError,'image padding'):
            chain.check_sections(m,t,flow)
        t['predecessor']['clock'][0]='1e-18'
        with self.assertRaisesRegex(ValueError,'full nominal'):
            chain.check_sections(read('moving'),t,flow)

    def test_coverage(self):
        for name,rows in chain.partitions().items():
            self.assertEqual(len(rows),47 if name=='positive' else 14)
            cover=sorted(rows)
            self.assertTrue(all(l<h for l,h in cover))
            self.assertTrue(all(b==c for (_,b),(c,_) in zip(cover,cover[1:])))

    def test_reset(self):
        t,m=read('templates/certificate'),read('moving')
        self.assertEqual(chain.budgets(m,t),read('handoff'))
        data=chain.read(chain.BUDGET)
        data['positive'][0]='1e-15'
        with patch.object(chain,'read',return_value=data),self.assertRaisesRegex(ValueError,'launch'):
            chain.budgets(m,t)


if __name__=='__main__':
    unittest.main()
