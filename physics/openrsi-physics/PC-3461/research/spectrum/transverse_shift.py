"""Exact leading shifts of simple invariant gravitational modes.

Uses rational polynomial identities in x throughout. See transverse.md.
"""
from functools import lru_cache
from pathlib import Path
import sys
import sympy as S

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from physics_series import profile, charges, kerr, Jet, x, qfrom

spins = (0,1,1,2,2)
q = 1-x*x
R = S.Rational


@lru_cache(maxsize=1)
def raw_operator():
    """q X LL in the rescaled polynomial tensor components, X=seed size."""
    # e_1 = sqrt(q) F d/dx in dimensionless units. Keep sqrt(q), b, H
    # formal until their powers have cancelled in each output coefficient.
    rho, b, H = S.symbols('rho b H')
    F, Fp, U, V, W, Wp, A, Ap, C, Cp = args = S.symbols('F Fp U V W Wp A Ap C Cp')
    y = S.symbols('y:15')
    a = (1, H, b, 1, H*b)
    def tensor(ys):
        l, m, n, d, e = ys
        return S.Matrix([[-l/2+d, e, m], [e, -l/2-d, n], [m,n,l]])
    def skew(i,j,k):
        return S.Matrix([[0,-i,-j],[i,0,-k],[j,k,0]])
    def comm(M,T):
        return M*T-T*M
    def sym(M):
        return (M+M.T)/2

    Y = tensor([a[i]*rho**s*y[i] for i,s in enumerate(spins)])
    DY = tensor([a[i]*rho**(s-1)*F*(rho**2*y[5+i]-s*x*y[i])
                 for i,s in enumerate(spins)])
    DDY = tensor([a[i]*rho**(s-2)*F*(
        rho**4*F*y[10+i] + (rho**4*Fp-(2*s+1)*x*rho**2*F)*y[5+i]
        + (s*(s-1)*x**2*F-s*rho**2*(F+x*Fp))*y[i])
        for i,s in enumerate(spins)])
    u,v,w = U/rho, V*rho, b*W
    om = [skew(0,0,-w/2), skew(u,w/2,0), skew(w/2,v,0)]
    domega = skew(0,0,-b*rho*F*Wp/2)
    h = S.Matrix([rho*A,0,H*C])
    dh = S.Matrix([(m*h).T for m in om])
    dh[0,0] += F*(rho**2*Ap-x*A)
    dh[0,2] += rho*F*H*Cp
    X = S.Symbol('X')
    ric = h*h.T/2-sym(dh)-X*S.eye(3)
    riem = S.eye(3)*(ric*Y).trace()-ric*Y-Y*ric+ric.trace()*Y/2
    dy = [comm(m,Y) for m in om]
    lap = DDY + 2*comm(om[0],DY)+comm(domega,Y)
    lap += sum((comm(m,t) for m,t in zip(om,dy)),S.zeros(3))+(u+v)*(dy[0]+DY)
    dy[0] += DY
    div = sum((t[:,i] for i,t in enumerate(dy)),S.zeros(3,1))
    dkh = S.Matrix([(t*h).T for t in dy])
    L = -lap/2 + sym(ric*Y)-riem + R(3,2)*(h[0]*dy[0]+h[2]*dy[2])
    L += sym(h*div.T-dkh+(dh-dh.T)*Y) - h.dot(h)*Y/2
    assert S.expand(L.trace())==0
    out = [L[2,2],L[0,2],L[1,2],(L[0,0]-L[1,1])/2,L[0,1]]
    # All monomials are rational after replacing even powers of rho,H,b.
    result = []
    for i,s in enumerate(spins):
        expr = S.expand(rho**(2-s)*out[i]/a[i])
        terms = []
        for powers, value in S.Poly(expr, rho,H,b,*y,*args,X,x).terms():
            r,j,k = powers[:3]
            assert r%2==j%2==k%2==0 and sum(powers[3:18])==1
            terms.append((powers[3:18].index(1), value*q**(r//2)*x**powers[-1],
                          j//2,k//2,powers[18:-1]))
        result.append(terms)
    return result


class PolyJet(Jet):
    """Exact polynomial Taylor coefficients to the requested order."""
    def __init__(self, entries):
        self.c = tuple(S.expand(t) for t in entries)
    def lift(self, y):
        if isinstance(y,PolyJet):
            return y
        return PolyJet([y]+[0]*(len(self.c)-1))
    def __add__(self,y):
        v = self.lift(y)
        return PolyJet(a+b for a,b in zip(self.c,v.c))
    __radd__ = __add__
    def __neg__(self):
        return PolyJet(-a for a in self.c)
    def __mul__(self,y):
        v = self.lift(y)
        return PolyJet(sum(self[j]*v[i-j] for j in range(i+1)) for i in range(len(self.c)))
    __rmul__ = __mul__
    def __truediv__(self,y):
        v = self.lift(y)
        assert v[0] != 0 and not v[0].has(x)
        out = []
        for i,t in enumerate(self.c):
            out.append(S.expand((t-sum(out[j]*v[i-j] for j in range(i)))/v[0]))
        return PolyJet(out)
    def sqrt_unit(self):
        assert self[0] == 1
        z = self-1
        return sum(S.binomial(R(1,2),j)*z**j for j in range(len(self.c)))
    def d(self):
        return PolyJet(p.diff(x) for p in self.c)
    def axis(self):
        return PolyJet(p.subs(x,1) for p in self.c)


def coefficients(G,Q):
    """Polynomial jets of q times the gravitational operator."""
    m = G[0]
    X = m/(1-3*m)
    h2,b2 = 2+4*X,2+2*X
    g,d = PolyJet(G),PolyJet(Q)
    p = g*(d*g.d()/g).d()+2*g*(1-g)
    K = (g*p*d.d()*p.d()-2*g*g*p*p+p**3).axis()
    # Check the full twist first integral, independently of axis evaluation.
    Kx = g*p**2*(d*p.d()/p).d()-2*g*g*p*p+p**3
    assert Kx.c == K.c
    B = PolyJet(S.cancel(c/q) for c in Q)
    F = (X*B/g).sqrt_unit()
    V = F*p.d()/(2*p)
    U = -x*F+q*(F.d()-V)
    W = (X*K/(b2*(g*p)**2)).sqrt_unit()
    A = -F*g.d()/g
    C = (X*p/(h2*g**2)).sqrt_unit()
    args = [F,F.d(),U,V,W,W.d(),A,A.d(),C,C.d(),g.lift(X)]
    def term(powers):
        prod = g.lift(1)
        for var,k in zip(args,powers):
            if k:
                prod *= var**k
        return prod
    cache = {}
    rows = []
    for i,terms in enumerate(raw_operator()):
        row = [g.lift(0)]*15
        for j,c,a,b,powers in terms:
            if powers not in cache:
                cache[powers] = term(powers)
            row[j] += cache[powers]*(c*h2**a*b2**b)
        row = [2*g*t/X for t in row]
        row[i] += 2*q
        rows.append(row)
    return [S.Matrix([[p[i] for p in row] for row in rows]) for i in range(len(G))]


def apply(op, v):
    z = op*S.Matrix.vstack(v,v.diff(x),v.diff(x,2))
    z = z.applyfunc(lambda t:S.cancel(t/q))
    assert all(t.is_polynomial(x) for t in z)
    return z


@lru_cache(maxsize=None)
def harmonic(r):
    return S.diag(*[S.legendre(r,x).diff(x,s).expand() for s in spins])[:,:sum(s<=r for s in spins)]


def expand(v):
    v = v.applyfunc(S.expand)
    data = {}
    rmax = max([0]+[S.degree(z,x)+s for z,s in zip(v,spins) if z!=0])
    for r in range(rmax,-1,-1):
        base = harmonic(r)
        row = S.Matrix([v[i].coeff(x,r-s)/base[i,i].coeff(x,r-s)
                        for i,s in enumerate(spins) if s<=r])
        v = (v-base*row).applyfunc(S.expand)
        if not row.is_zero_matrix:
            data[r] = row
    assert v.is_zero_matrix, v
    return data


def shift(G,Q,rank,initial=0):
    ops = coefficients(G,Q)
    ops[0][:,:5] -= q*initial*S.eye(5)
    @lru_cache(maxsize=None)
    def block(r):
        cols = []
        for v in harmonic(r).columnspace():
            w = expand(apply(ops[0],v))
            assert set(w)=={r}
            cols.append(w[r])
        return S.Matrix.hstack(*cols)
    M = block(rank)
    null, left = M.nullspace(), M.T.nullspace()
    assert len(null)==len(left)==1
    e, f = null[0], left[0]
    assert f.dot(e)!=0
    modes = [harmonic(rank)*e]
    eigen = [initial]
    for k in range(1,len(G)):
        rhs = sum((apply(ops[i],modes[k-i])-eigen[i]*modes[k-i]
                   for i in range(1,k)),apply(ops[k],modes[0]))
        split = expand(rhs)
        coeff = f.dot(split.get(rank,S.zeros(5,1)))/f.dot(e)
        eigen.append(coeff)
        # Solve the inhomogeneous equation in every forced block. Fix
        # the arbitrary kernel coefficient by left orthogonality.
        v = S.zeros(5,1)
        for r,z in split.items():
            if r==rank:
                z -= coeff*e
                mat = M+e*f.T
            else:
                mat = block(r)
            v -= harmonic(r)*(mat.inv()*z)
        v = v.applyfunc(S.expand)
        assert (apply(ops[0],v)+rhs-coeff*modes[0]).applyfunc(S.expand).is_zero_matrix
        modes.append(v)
    return eigen


def match(G,Q):
    """Match the two squared spins to the same Taylor order."""
    _,left,right = charges(G,Q)
    degree = len(G)-1
    m,z = [G[0]]+[0]*degree,[0]*(degree+1)
    seed = m[0]
    Dm = left[0]*(3/seed-4/(1-2*seed)-1/(1-seed)+18/(1-3*seed))
    Dz = left[0]*(-2/seed+1/(1-seed)-2/(1-3*seed))
    for i in range(1,degree+1):
        _,a,b = kerr(Jet(m),Jet(z))
        l,r = left[i]-a[i],right[i]-b[i]
        m[i],z[i] = (l+r)/(2*Dm),(l-r)/(2*Dz)
    _,a,b = kerr(Jet(m),Jet(z))
    assert left.c==a.c and right.c==b.c
    return ([u+x*v for u,v in zip(m,z)],
            [((1 if i==0 else 0)-3*u-x*v)*q for i,(u,v) in enumerate(zip(m,z))])


def tilted_profile(n,a):
    """Order two on the ray G'(0)=a tau for an even n."""
    assert n%2==0
    G,Q = profile(n,2)
    m = G[0]
    g1 = G[1]+a*x
    q1 = qfrom(g1)
    w1 = g1.diff(x,3)/m
    c = S.symbols(f'c:{n+4}')
    g2 = sum(v*x**(2*i) for i,v in enumerate(c))
    w2 = (g2.diff(x,3)-g1*w1)/m
    q2 = qfrom(g2)
    E = Q[0]*w2.diff(x)+3*Q[0].diff(x)*w2+q1*w1.diff(x)+3*q1.diff(x)*w1+10*g2.diff(x,2)
    forcing = sum(qq*ww.diff(x,2)+4*qq.diff(x)*ww.diff(x)+28*gg*ww
                  for qq,ww,gg in ((q1,w2,g1),(q2,w1,g2)))
    proj = S.integrate(q**3*w1*forcing,(x,-1,1))
    sol = S.solve(E.as_poly(x).all_coeffs()+[proj],c,dict=True)
    assert len(sol)==1 and len(sol[0])==len(c)
    g2 = S.expand(g2.subs(sol[0]))
    assert a or g2==G[2]
    return [m,g1,g2],[Q[0],q1,qfrom(g2)]


def check_seed(n,rank,initial):
    """Prove simplicity in the whole invariant sector via the Berger blocks."""
    l = S.Symbol('l')
    X = R((n+1)*(n+6),10)
    t = 1+2*X
    H,b,v = S.sqrt(2*t),S.sqrt(1+t),l-2
    M = S.Matrix([[(l+t+3)/2,-H*l,b*l,0,0],
                  [-3*H/4,(l+2)/2,0,-H*v/4,b*v/4],
                  [3*b/4,0,(l+2)/2,-b*v/4,-H*v/4],
                  [0,-H,-b,(l-3*t-1)/2,0],
                  [0,b,-H,0,(l-3*t-1)/2]])
    D = (2-initial)*S.eye(5)+2*M/(1+3*X)
    assert D[0,0].subs(l,0)!=0 and D[:3,:3].subs(l,2).det()!=0
    det = S.Poly(D.det(),l,domain=S.QQ)
    roots = {r:k for r,k in det.ground_roots().items() if r>=6 and r.is_integer}
    assert roots=={rank*(rank+1):1}
    if n==4:
        # Positivity of the shifted operator on every other harmonic.
        # A positive diagonal symmetrizer preserves principal-minor signs.
        weight = S.diag(R(3,2),2*l,2*l,l*v/2,l*v/2)
        assert (weight*D-D.T*weight).applyfunc(S.expand).is_zero_matrix
        for size in range(1,6):
            minor = S.Poly((16*D)[:size,:size].det(),l)
            assert all(c>0 for c in minor.shift(42).all_coeffs())
            for j in range(6):
                if size<=min(2*j+1,5):
                    val = minor.eval(j*(j+1))
                    if (j,size)==(5,5):
                        assert val==0
                    else:
                        assert val>0
    print('n =',n,'seed determinant',S.factor(det.as_expr()),flush=True)


def verify():
    a = S.Symbol('a')
    for n,rank,initial in [(0,3,0),(1,4,0),(4,5,-R(1,4))]:
        check_seed(n,rank,initial)
    for n in (0,1,4):
        rank, initial = (5,-R(1,4)) if n==4 else (n+3,0)
        samples = (0,) if n==1 else (0,1,-1)
        pairs = [profile(1,1) if n==1 else tilted_profile(n,t) for t in samples]
        for tag in ('branch','matched'):
            values = []
            for G,Q in pairs:
                p = (G,Q) if tag=='branch' else match(G,Q)
                eig = shift(*p,rank,initial)
                assert eig[0]==initial and (n==1 or eig[1]==0)
                values.append(eig[-1])
            poly = S.interpolate(list(zip(samples,values)),a).expand()
            print('n =',n,tag,'leading coefficient',poly,flush=True)
            if n==4:
                slope = -R(1,2000)
                pair = tilted_profile(n,slope)
                direct = shift(*(pair if tag=='branch' else match(*pair)),rank,initial)
                assert direct[:2]==[initial,0] and direct[2]==poly.subs(a,slope)
                assert poly.subs(a,0)>0
                if tag=='branch':
                    assert direct[2]<0
                else:
                    assert direct[2]>0 and S.discriminant(poly,a)<0
                print('Direct at -1/2000',direct[2],float(direct[2]),flush=True)
            elif n==0:
                expected = (910*a/5973-R(1033847,205459254) if tag=='branch'
                            else R(1003,1135134)-910*a/5973)
                assert poly==expected
            else:
                assert poly==(1 if tag=='branch' else -1)*R(4050,2887027)


if __name__=='__main__':
    verify()
