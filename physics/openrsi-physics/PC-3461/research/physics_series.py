"""Exact entropy comparison near the first six homogeneous seeds.
Python with SymPy. No floating point input. See physics.md for the derivation.
"""
import sympy as sy

x, C = sy.symbols('x C')
R = sy.Rational


def primitive(f):
    p = sy.integrate(f, x)
    return p-p.subs(x,0)


def qfrom(g):
    q = 6*primitive(primitive(g))
    return (q-(1+x)*q.subs(x,1)/2-(1-x)*q.subs(x,-1)/2).expand()


def profile(n,degree):
    """Expand W=G'''/G and G in the amplitude W^(n)(0)/n!."""
    d = n*(n+7)
    m = R(d+6,3*d+28)
    b = 1-3*m
    G,Q,W = [m],[b*(1-x*x)],[sy.S.Zero]
    for k in range(1,degree+2):
        forcing = sy.S.Zero
        for i in range(1,k):
            w,q,g = W[k-i],Q[i],G[i]
            forcing -= q*w.diff(x,2)+4*q.diff(x)*w.diff(x)+28*g*w
        forcing = forcing.expand()
        # Solve downwards in monomials of x. The resonant row determines
        # the previously unspecified constant term of G[k-1].
        w = sy.S.Zero
        for j in range(max(n,forcing.as_poly(x).degree()),-1,-1):
            rhs = forcing.coeff(x,j)-b*(j+2)*(j+1)*w.coeff(x,j+2)
            if j == n:
                if k == 1:
                    assert rhs == 0
                else:
                    assert rhs.diff(C) == -(3*d+28)
                    val = rhs.subs(C,0)/(3*d+28)
                    assert rhs.subs(C,val).expand() == 0
                    w = w.subs(C,val)
                    forcing = forcing.subs(C,val)
                    G[k-1],Q[k-1] = [p.subs(C,val) for p in (G[k-1],Q[k-1])]
                term = sy.Integer(1 if k==1 else 0)
            else:
                term = rhs/(b*(d-j*(j+7)))
            w += term*x**j
        assert not w.has(C)
        if k > degree:
            break
        W.append(w)
        g3 = sum(G[i]*W[k-i] for i in range(k))
        h = sum(Q[i]*W[k-i].diff(x)+3*Q[i].diff(x)*W[k-i] for i in range(k))
        g2 = primitive(g3)-h.subs(x,0)/10
        assert (h+10*g2).expand()==0
        g = C+primitive(primitive(g2))
        G.append(g)
        Q.append(qfrom(g))
    assert all(not p.has(C) for p in G+Q)
    return G,Q


class Jet:
    """Truncated Taylor arithmetic with rational coefficients."""
    def __init__(self, entries):
        self.c = tuple(map(R,entries))
    def __getitem__(self,i):
        return self.c[i]
    def lift(self, y):
        return y if isinstance(y,Jet) else Jet([y]+[0]*(len(self.c)-1))
    def __add__(self,y):
        v = self.lift(y)
        return Jet(a+b for a,b in zip(self.c,v.c))
    __radd__ = __add__
    def __neg__(self):
        return Jet(-a for a in self.c)
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        v = self.lift(y)
        return Jet(sum(self[j]*v[i-j] for j in range(i+1)) for i in range(len(self.c)))
    __rmul__ = __mul__
    def __truediv__(self,y):
        v = self.lift(y)
        assert v[0] != 0
        out = []
        for i,t in enumerate(self.c):
            out.append((t-sum(out[j]*v[i-j] for j in range(i)))/v[0])
        return Jet(out)
    def __rtruediv__(self,y):
        return self.lift(y)/self
    def __pow__(self,n):
        assert n >= 0
        a = self.lift(1)
        for _ in range(n):
            a = a*self
        return a


def charges(G,Q):
    """Squares of the scaled area and spins, with no radicals."""
    def axis(sign):
        g,g1,g2,qp = [Jet(p.diff(x,j).subs(x,sign) for p in seq)
                     for seq,j in ((G,0),(G,1),(G,2),(Q,1))]
        p = qp*g1+2*g*(1-g)
        p1 = qp*(2*g2-g1*g1/g)+2*g*g1
        K = g*p*qp*p1-2*g*g*p*p+p**3
        return -sign*qp, 4*g*g*p/(qp*qp), K
    qm,lm,K = axis(-1)
    qp,lp,K2 = axis(1)
    assert K.c == K2.c
    U = (4-qm-qp)/6
    W2 = 16*(1-U)**2/K
    a2 = lm*lp*W2/4
    return a2,a2*lm*W2*(qm+2*U)**2/16,a2*lp*W2*(qp+2*U)**2/16


def kerr(m,z):
    area2 = 2*m*(m*m-z*z)*(1-2*m)/((1-3*m)**2-z*z)**2
    def spin2(y):
        return area2*(m-y)*(1-2*m)*(1-m+y)/((m+y)*(1-3*m+y)**2)
    return area2,spin2(z),spin2(-z)


def compare(n,degree):
    G,Q = profile(n,degree)
    area,left,right = charges(G,Q)
    m = [G[0]]+[0]*degree
    z = [0]*(degree+1)
    seed = m[0]
    j2 = left[0]
    # Jacobian of the two squared angular momenta at the equal-spin seed.
    Dm = j2*(3/seed-4/(1-2*seed)-1/(1-seed)+18/(1-3*seed))
    Dz = j2*(-2/seed+1/(1-seed)-2/(1-3*seed))
    assert Dm>0 and Dz<0
    for i in range(1,degree+1):
        _,a,b = kerr(Jet(m),Jet(z))
        l,r = left[i]-a[i],right[i]-b[i]
        m[i] = (l+r)/(2*Dm)
        z[i] = (l-r)/(2*Dz)
    ak,a,b = kerr(Jet(m),Jet(z))
    assert left.c==a.c and right.c==b.c
    diff2 = area/ak-1
    assert diff2[0]==0
    assert all(c==0 for c in diff2.c[:-1])
    print('n =',n,'degree',degree,'coefficient',diff2[degree]/2,(diff2[degree]/2).evalf(18))
    return diff2[degree]/2


def audit_jacobian():
    y = sy.symbols('y')
    s,p = x+y,x*y
    a,b = 1-s-x,1-s-y
    h = 1/s-2/(1-s)
    common = h+4/a+4/b
    l = h+2/x-1/(1-x)+8/a+2/b
    r = h+2/y-1/(1-y)+8/b+2/a
    determinant = 2*(s*(1-s)**2*(3-2*s)+p*(1-s**2+p))/(p*(1-x)*(1-y)*s*(1-s)*a*b)
    assert sy.cancel(l*r-common**2-determinant)==0


if __name__ == '__main__':
    audit_jacobian()
    for n in range(6):
        coefficient = compare(n,4-n%2)
        assert (-1)**n*coefficient > 0
        if n == 0:
            assert coefficient == R(3683,1805895000)
        if n == 1:
            assert coefficient == -R(1,68318250)
