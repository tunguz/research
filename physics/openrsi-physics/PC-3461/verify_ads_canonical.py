"""Check the identities and elementary bounds used in ADS_CANONICAL.md."""

from fractions import Fraction as Q
from itertools import product

import sympy as s


def identity(expr):
    assert s.factor(expr) == 0


def equations():
    m, G, L, J, r, p, y, h = s.symbols("m G L J r p y h")
    a = 3*m/(4-2*m)
    b = a*a/6 + Q(1,8)
    rho = Q(1,2) - a/3
    D = 6*G + L + J - 4
    Dh = 6*G - 3*L + 3*J
    Du = 6*rho*G + (1-3*rho)*L + (3*rho-2)*J
    chi = a*y + (a**2/3-b)*p
    Dz = D + p**2/4 + 3*y**2
    identity(Dz + 2*chi*p - D - 3*(y+a*p/3)**2)
    identity(3*G-1 - a*Dh/6 + (a*a/3-b)*D - (Du+2*b*D)/2)
    identity(-Dh/6 + a*D/3 + (Dh-2*a*D)/6)
    coefs = (6*m,2-2*m,2-4*m,-4)
    c = (rho,1-3*rho,3*rho-2,0)
    f = (1,-3,3,0)

    def moment(i,j):
        return sum(v*(u+2*b)**i*(e-2*a)**j for v,u,e in zip(coefs,c,f))

    identity(moment(0,0))
    identity(moment(1,0)-2*(3*m-1))
    identity(moment(0,1))
    identity(moment(1,1))
    identity(moment(2,0)-6*m*(1-m)/(2-m))
    identity(moment(0,2)-6*(6-8*m))
    print("PASS canonical time gauge and central derivatives")

    z, R, E, Z, p, d, D, De, Du, U, g, gp, D0, D1 = s.symbols(
        "z R E Z p d D De Du U g gp D0 D1")
    z = d*d
    X = U + Q(3,4)*z*E**2
    Y = p + Q(3,2)*d*E*Z + Q(3,4)*z*R*E**2
    field = {U:p, E:Z/d, R:Du/2-R**2,
             p:(D-3*Z**2)/2, Z:-R*Z-De/(6*d)}

    def dot(expr):
        return sum(s.diff(expr,k)*v for k,v in field.items())

    identity(dot(X)-Y + Q(3,4)*z*R*E**2)
    identity(dot(Y)-D/2 + E*De/4 - Q(3,4)*z*field[R]*E**2)
    H = ((D-D0-E*De/2)/(2*z) + Q(3,4)*E**2*((Du-D1)/2-R**2+gp*R))
    identity(dot(Y) - gp*dot(X) + gp*Y - (D0+(X-U)*D1)/2 - z*H)
    print("PASS corrected slow equations")


class I:
    """Closed rational interval. Only +, -, *, / are used."""
    def __init__(self,a,b=None):
        self.lo = Q(a)
        self.hi = self.lo if b is None else Q(b)
        assert self.lo <= self.hi

    @staticmethod
    def as_interval(x):
        return x if isinstance(x,I) else I(x)

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __add__(self,other):
        other = I.as_interval(other)
        return I(self.lo+other.lo,self.hi+other.hi)

    __radd__ = __add__

    def __sub__(self,other):
        return self + (-other)

    def __rsub__(self,other):
        return other + (-self)

    def __mul__(self,other):
        other = I.as_interval(other)
        x = [u*v for u in (self.lo,self.hi) for v in (other.lo,other.hi)]
        return I(min(x), max(x))

    __rmul__ = __mul__

    def __truediv__(self,other):
        other = I.as_interval(other)
        assert other.lo > 0
        return self*I(1/other.hi,1/other.lo)

    def __pow__(self,n):
        assert n>=0
        return I(1) if not n else self*(self**(n-1))

    def exponential(self):
        assert self.hi<1
        return I(1+self.lo,1/(1-self.hi))

    def within(self,left,right):
        assert Q(left) <= self.lo and self.hi <= Q(right), (
            left,right, float(self.lo),float(self.hi))


def parts(left,right,n):
    a = Q(left)
    b = (Q(right)-a)/n
    return [I(a+b*j,a+b*(j+1)) for j in range(n)]


def derivatives():
    for z,U,E in product(parts(0,Q(1,256),8),parts(-2,'0.005',8),parts('-1.5','1.5',8)):
        m = (1+z)/3
        a = 3*m/(4-2*m)
        b = a*a/6 + Q(1,8)
        rho = Q(1,2) - a/3
        v = (6*m,2-2*m,2-4*m,-4)
        c = [u+2*b for u in (rho,1-3*rho,3*rho-2,0)]
        f = [e-2*a for e in (1,-3,3,0)]
        A = [v[j]*(z*(c[j]*U+f[j]*E)).exponential() for j in range(4)]

        def moment(i,j):
            return sum(val*(ci**i)*(fi**j) for val,ci,fi in zip(A,c,f))

        moment(2,0).within('.79','.82')
        moment(0,2).within('19.5','20.5')
        moment(3,0).within('.43','.47')
        moment(2,1).within('.92',1)
        moment(1,2).within(-1,'-.6')
        moment(0,3).within(-55,-49)
    print("PASS potential derivative ranges by rational intervals")



def coefficients():
    # Nonnegative triples in the order b, sqrt(M_i) N_i and M_i |delta R_i|.
    # b here abbreviates M_i B_1. Products involving M_i use M_i <= 2.
    class Triple:
        def __init__(self,*vals):
            self.x = [Q(v) for v in vals]

        def __add__(self,b):
            return Triple(*(x+y for x,y in zip(self.x,b.x)))

        def __rmul__(self,k):
            return Triple(*(Q(k)*x for x in self.x))

        def check(self,y):
            assert all(a <= b for a,b in zip(self.x,y.x))

    B,N,R = Triple(1,0,0),Triple(0,1,0),Triple(0,0,1)
    z = Q(1,256)
    # Some scalar margins, avoiding floating point operations.
    assert 6-8*(1+z)/3 > Q('1.82')**2
    assert Q('55.35')/(16*12*Q('1.82')) < Q('.16')
    assert Q('1.22')**2 * Q('.68') >= 1
    assert (Q('.95')/Q('1.16'))**2 < Q('.68')
    assert (Q('2.425')/(16*6*Q('.031')))**2 < Q('.68')
    assert Q('.95')/Q('.34') <= Q('2.80')
    assert Q('2.425')/(16*6*Q('.34')) < Q('.075')
    assert z*Q('2.425')/(2*Q('1.82')) < Q('.0027')
    # (10) and the estimates after it.
    A = Triple('.834','.0068','1.016')
    ((1/(1-Q('.0054')*Q('2.80')))*(
        R + Q('.82')*B + Q('.0054')*(Q('1.22')*N + Q('.075')*B)
    )).check(A)
    C2 = Triple('2.42','1.25','2.86')
    Ci = Triple('1.01','1.01','1.18')
    (Q('1.22')*N+Q('2.80')*A+Q('.075')*B).check(C2)
    (N+Q('1.16')*A+Q('.031')*B).check(Ci)
    B2 = B + (2*Q('.66')*z)*Ci
    D = Triple('18.2','7.5','18.2')
    (Q('1.59')*(Q('.38')*B+Q('3.68')*C2+Q('.82')*A+Q('1.36')*B2)).check(D)
    (Q('.66')*(N+Ci)+Q('.60')*(
        D+Q('.75')*(Q('.64')*A+Q('1.06')*Ci)
    )).check(Triple('12.6','6.4','12.8'))
    r = 1/(1-2*z*Q('12.6'))
    (r*Triple(1,'6.4','12.8')).check(Triple('1.12','7.2','14.4'))
    (Q('18.2')*Triple('1.12',2*z*Q('7.2'),2*z*Q('14.4'))+
        Q('7.5')*N+Q('18.2')*R).check(Triple(21,9,21))
    print("PASS variation estimates and final coefficients")



def inner_ranges():
    # Here u,e are the physical coordinates, prior to dividing by z.
    for q,u,e in product(parts(0,'0.001',4),parts('-.01','.002',8),parts('-.055','.055',16)):
        m = (1+q)/3
        a = 3*m/(4-2*m)
        b = a*a/6 + Q(1,8)
        rho = Q(1,2) - a/3
        v = (6*m,2-2*m,2-4*m,-4)
        c = [x+2*b for x in (rho,1-3*rho,3*rho-2,0)]
        f = [y-2*a for y in (1,-3,3,0)]
        # Exponent bounds by the degree-five Taylor polynomial
        # on the argument interval, with |remainder| <= 2*.21^6/720
        def ev(t):
            assert -Q(".21") <= t.lo and t.hi <= Q(".21")
            p = I(1)
            for j in range(5,0,-1):
                p = 1 + p*t/j
            return p+I('-.00000025','.00000025')
        A = [v[j]*ev(c[j]*u+f[j]*e) for j in range(4)]

        def moment(i,j):
            return sum(val*(ci**i)*(fi**j) for val,ci,fi in zip(A,c,f))

        moment(2,0).within('.73','.87')
        moment(0,2).within('17.3','24')
        moment(3,0).within('.42','.47')
        moment(2,1).within('.85','1.1')
        moment(1,2).within('-1.4','-.2')
        moment(0,3).within(-68,-35)
        (6*m*(1-m)/(2-m)).within('.799','.802')
    print("PASS inner potential ranges by rational intervals")

if __name__ == "__main__":
    equations()
    derivatives()
    coefficients()
    inner_ranges()
