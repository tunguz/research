"""Controls using direct integration and ordinary univariate Taylor coefficients."""
from fractions import Fraction as F
import unittest
from unittest.mock import patch

from laurent import symbols
import verify as v


class Poly:
    """Dense coefficient array. No dependence on the Laurent implementation."""
    def __init__(self,*values):
        self.v=list(map(F,values))
        while self.v and not self.v[-1]:
            self.v.pop()

    def __eq__(self,other):
        return self.v==poly(other).v

    def __add__(self,other):
        b=poly(other).v
        values=[F()] * max(len(self.v),len(b))
        for a in (self.v,b):
            for j,x in enumerate(a):
                values[j]+=x
        return Poly(*values)

    __radd__=__add__

    def __neg__(self):
        return Poly(*(-c for c in self.v))

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        b=poly(other).v
        values=[F()]*(len(self.v)+len(b))
        for i,c in enumerate(self.v):
            for j,d in enumerate(b):
                values[i+j]+=c*d
        return Poly(*values)

    __rmul__=__mul__

    def __pow__(self,k):
        z=Poly(1)
        for _ in range(k):
            z=z*self
        return z

    def __call__(self,y):
        value=F()
        for c in reversed(self.v):
            value=c+y*value
        return value

    def derivative(self):
        return Poly(*(j*c for j,c in enumerate(self.v) if j))

    def primitive(self):
        return Poly(0,*(c/(j+1) for j,c in enumerate(self.v)))

    def integral(self,a=0,b=1):
        p=self.primitive()
        return p(b)-p(a)

    def avg(self,k=0):
        return Poly(*(c/(j+k+1) for j,c in enumerate(self.v)))

    def down(self,n=1):
        if any(self.v[:n]):
            raise ValueError('pole')
        return Poly(*self.v[n:])


def poly(x):
    return x if isinstance(x,Poly) else Poly(x)


def example():
    y=Poly(0,1)
    # n(0)=0 makes the upper antiderivative polynomial too.
    n=y-2*y*y
    G=F(3,4)*(1+y*y)
    return y,n,G,Poly(1,2,-7,3,4,-1)


class Algebra(unittest.TestCase):
    def test_all(self):
        identities=v.report()['identities']
        self.assertEqual(len(set(identities)),65)
        self.assertEqual(len(identities),65)

    def test_ring(self):
        a,b=symbols('a b')
        p=(a-3*b)**3/a**2
        self.assertEqual(p.at(a=b,b=a).evaluate(a=-2,b=3),81)
        for x,y in [(F(-1,7),F(1,8)),(F(5,3),F(-2,9))]:
            direct=(x-3*y)**3/x**2
            self.assertEqual(p.evaluate(a=x,b=y),direct)
            self.assertEqual(p.vary(a=x,b=y).evaluate(a=x,b=y),direct)
        with self.assertRaises(ValueError):
            a/(a+b)
        with self.assertRaises(ValueError):
            p.evaluate(a=1)
        with self.assertRaises(TypeError):
            .5*a

    def test_rejections(self):
        x,y=symbols('x y')
        checker=v.Identities()
        checker('ok',(x+y)**2,x*x+2*x*y+y*y)
        with self.assertRaises(ValueError):
            checker('ok',1,1)
        with self.assertRaises(ArithmeticError):
            checker('omitted cross term',(x+y)**2,x*x+y*y)
        old=v.curvature
        def wrong_sign(y,n,w,p,m):
            P,Q,H=old(y,n,w,p,m)
            return P-40*n*m*w,Q,H
        with patch.object(v,'curvature',wrong_sign):
            with self.assertRaisesRegex(ArithmeticError,'curvature law'):
                v.report()

    def test_curvature_by_series(self):
        y=Poly(0,1)
        w=Poly(-3,1,F(2,3),0,-2)
        n=w.avg(1)
        # G' = (2y n^2) G determines the formal germ from G(0).
        u=(2*y*n*n).v
        coeff=[F(3,8)]
        for i in range(26):
            coeff.append(sum(c*coeff[i-j] for j,c in enumerate(u) if j<=i)/(i+1))
        G=Poly(*coeff)
        b=G.avg()
        S=(G-b).down(2)
        p=w.derivative()
        m=n.derivative()
        b2=b.derivative().derivative()
        R=2*y*G*n**3-3*b.derivative()*n
        by_derivatives=5*b2*p+2*b2.derivative()*w+R.derivative().derivative()
        P,Q,H=v.curvature(y,n,w,p,m)
        by_formula=G*P+S*Q+S.derivative()*H
        self.assertEqual((by_formula-by_derivatives).v[:24],[F()]*24)
        self.assertEqual(S.derivative().v[:24],(4*(G*n*(m+y*n**3)).avg(3)).v[:24])

    def test_normalized_variation(self):
        x,n,G,u=example()
        q=u-u.avg()
        self.assertEqual(G.integral(),1)
        k=(4*n*q).primitive()
        direct=G*(k-(G*k).integral())
        F0=G.primitive()
        A=(F0*n*q).primitive()
        B=(1-F0)*n*q
        B=B.integral()-B.primitive()
        self.assertEqual(direct.integral(),0)
        self.assertEqual(direct,4*G*(A-B))
        self.assertEqual(x*direct.avg(),4*((F0-1)*A-F0*B))
        self.assertEqual((u*u-q*q).integral(),u.integral()**2)

    def test_kernel_integrals(self):
        x,n,G,u=example()
        # A unit sign step realizes the sharp 1/2 constant for the
        # auxiliary triangular estimate. The bound applies by continuity
        # also to smooth profiles approaching this step.
        for y in (F(1,23),F(5,8),F(1)):
            for t in (F(),F(1,3),F(1,2),F(1)):
                left=y*t
                right=y-left
                direct=2*left*right
                self.assertEqual(direct,(y*y-(right-left)**2)/2)
                self.assertLessEqual(direct,y*y/2)
                self.assertEqual(direct==y*y/2,t==F(1,2))
        b=G.avg()
        w0=Poly(-1,F(2,7),2)
        F0=G.primitive()
        S=(G-b).down(2)
        q=u-u.avg()
        L=n*F0
        M=n*(1-F0)
        d=-4*(n*G+(w0-n)*b)
        P=L.down().primitive()
        Q=M.down().primitive()
        Q=Q(1)-Q
        for y in [F(1,512),F(2,9),F(1,2),F(13,17),F(1)]:
            a=4*(n(y)*G(y)-(w0(y)-n(y))*(1-F0(y))/y)
            r=d(y)*Q(y)+S(y)
            lower=a*(L+P-P(y))-r
            upper=d(y)*(M-Q)
            g=M(y)-Q(y)
            kernel=(lower*u).integral(0,y)+(upper*u).integral(y,1)
            direct=a*(L*q).integral(0,y)+d(y)*(M*q).integral(y,1)-S(y)*u.integral(0,y)
            self.assertEqual(kernel,direct)
            ell=(L*L).integral(0,y)
            right=(M*M).integral(y,1)
            row=a*a*ell+d(y)**2*right+y*S(y)**2+2*d(y)*y*S(y)*Q(y)
            self.assertEqual((lower**2).integral(0,y)+(upper**2).integral(y,1),row)
            centered=(d*d).avg()(y)-d.avg()(y)**2
            mixed=(L*(d-d.avg())).integral(0,y)
            square=a*a*ell+y*(g*g*centered+(g*d.avg()(y)-r)**2)+2*a*g*mixed
            self.assertEqual(((lower+d*g)**2).integral(0,y),square)
            self.assertGreaterEqual(square,0)
            if 0<y<1:
                self.assertNotEqual(a*g*mixed,0)


if __name__=='__main__':
    unittest.main()
