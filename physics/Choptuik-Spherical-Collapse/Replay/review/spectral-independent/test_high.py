"""Checks independent of the computed high-mode maxima."""
from fractions import Fraction as Q
from math import comb
from types import SimpleNamespace as NS
import pytest
from flint import arb, acb, arb_series, acb_series, ctx

import high


@pytest.fixture(autouse=True)
def precision():
    with ctx.workprec(192):
        yield


def same(x, y):
    d = x-y
    assert d.contains(0) and d.abs_upper() < arb(2)**-125


@pytest.mark.parametrize('d,t',[(1,Q(1,3)), (7,Q(7,9)), (80,Q(1,7))])
def test_hardy_monomial_projection(d,t):
    # Normal equations in monomials, including the usually ill-conditioned d=80.
    x = 1-t
    def moment(i):
        def tail(k):
            return (1-x**(k+1))/(k+1)
        return (x**(i+1)/(i+1)+(tail(i)-2*tail(i+1)+tail(i+2))/t**2)/2
    m = [moment(i) for i in range(d)]
    def inverse(i,j):
        return ((-1)**(i+j)*(i+j+1)*comb(d+i,d-j-1)*comb(d+j,d-i-1)
                *comb(i+j,j)**2)
    proj = [sum(v*inverse(i,j) for j,v in enumerate(m)) for i in range(d)]
    for i in range(d):
        assert sum(v/(i+j+1) for j,v in enumerate(proj)) == m[i]
    e = (x+t/5)/4 - sum(a*b for a,b in zip(m,proj))
    p,s = high.hardy_square(d)
    assert sum(int(c)*t**k for k,c in enumerate(p.coeffs())) == s*e


def test_ray_operator():
    z = acb_series([0,1],prec=8)
    xi = arb(-3)/7
    log2, l = arb(2).log(),arb(7)/3
    m = 11
    a = [acb(0), acb(2,5), acb(3), acb(-7,4)]
    r = 1+(xi-1)*(log2*z).exp()
    target = (a[1]*r+a[2]*(2*r**2-1)+a[3]*(4*r**3-3*r))*(acb(0,m*l/2)*z).exp()
    for j in range(7):
        same(sum(v*xi.chebyshev_t(i) for i,v in enumerate(a)),target[j])
        a = high.ray_next(a,m,l,log2,j+1)


def test_flat_chart():
    log2,nu = arb(2).log(),arb(1)/6
    u = arb_series([0,1],prec=7)
    t = 2-arb(3)/2*(-u*log2).exp()
    q = -arb(2).sqrt()*nu*(2-t)*(1+t)
    a = high.chart(NS(t=t[0]), [arb(0)]*5, q.coeffs()[:5],arb(1),nu,log2)
    for x,y in [(a.J,1),(a.Jx,0),(a.Jxx,0),(a.ht,0),(a.n,arb(3)/2),
                (a.ny,1),(a.w,arb(7)/2),(a.wy,3),(a.wyy,0),(a.wyyy,0)]:
        same(x,y)


def test_derivative_and_signed_potential():
    # Solve the constraints as local Taylor series and differentiate k itself.
    y = arb_series([arb(2)/5,1],prec=8)
    n,J,f = 1+y+y**2+y**3+y**4,1+y+y**2,1-y+2*y**2
    w = 2*n+y*n.derivative()
    G,S,d,D,B,F = [arb_series([v],prec=8) for v in (1,2,-3,4,-5,6)]
    for i in range(1,4):
        for u,p in [(G,2*y*n*n*G), (S,(2*n*n*G-3*S)/y), (d,(f/J**2-2*d)/y),
                    (D,2*y*n*n*D+4*y*n*G*d), (B,y*F), (F,(4*n*G*d+2*n*n*D-3*F)/y)]:
            u[i] = p[i-1]/i
    def dx(v):
        return -J*v.derivative()
    Z = 6*n*n*G - 3*S
    k = J**2*(w.derivative()*B+y*(2*w-3*n)*F+y*Z*d+2*y*n**3*D)
    z = NS(y=y[0], t=arb(1)/2, J=J[0], Jx=dx(J)[0], Jxx=dx(dx(J))[0], n=n[0],
           ny=n[1], w=w[0], wy=w[1], wyy=2*w[2], wyyy=6*w[3], G=G[0], S=S[0], Sy=S[1])
    first,m,second,c,potential = high.derivative_rows(z)
    v = (B[0],F[0],d[0],D[0])
    def apply(row):
        return sum(a*b for a,b in zip(row,v))
    same(dx(k)[0],apply(first)+m*f[0])
    same(dx(dx(k))[0],apply(second)+c*F[1]+(dx(-J*Z)[0]/2-potential)*f[0]+m*dx(f)[0])
    assert not dx(k)[0].overlaps(apply(first)-m*f[0])


def test_axis_and_interior_means():
    edges = [arb(i)/8 for i in range(9)]
    cells = [NS(a=a,b=b) for a,b in zip(edges,edges[1:])]
    for p in (1,arb(5)/2,3,4):
        caps = high.means(cells,[z.a.union(z.b)**2 for z in cells],p)
        for z,v in zip(cells,caps):
            for i in range(5):
                assert v.overlaps((p/(arb(p)+2))*(z.a+(z.b-z.a)*i/4)**2)


def test_cover_and_caps():
    rows = [(i,10**11,80000001,10000000,249000000,351000000) for i in range(1024)]
    assert high.merge(rows,512,1024,192)['NQ_micro']==[80001]*1024
    for wrong in (rows[:-1], rows[:-1]+[rows[0]],
                  [(0,10**11,120000000,10000000,249000000,351000000)]+rows[1:]):
        with pytest.raises(ArithmeticError):
            high.merge(wrong,512,1024,192)


def test_phase_and_ray_box_corners(monkeypatch):
    scale = high.dyadic.DEN
    raw = {(0,0,0):(scale//4,0), (2,2,3):(scale//8,-scale//16),
           (4,3,4):(-scale//16,scale//4), (2,6,11):(1,-1)}
    monkeypatch.setattr(high,'MM',4)
    monkeypatch.setattr(high,'NN',4)
    monkeypatch.setattr(high.dyadic,'read',lambda:raw)
    bg = high.mesh(32,64)
    for f,tag,m,n in zip(bg.fields,(2,4),(2,3),(3,4)):
        a = 4*acb(*raw[tag,m,n])/scale
        i = 16
        line,trace = next(high.boxes(bg,f,[i]))
        for u in (i,i+1):
            tau = 2*arb.pi()*u/64
            assert trace.overlaps((a*acb(0,m*tau/2).exp()).real)
            for j in (0,17,31):
                for v in (j,j+1):
                    s = acb_series([arb(v)/32,1],prec=6)
                    z = 1-(s*bg.log2).exp()
                    T = 4*z**3-3*z if n==3 else 8*z**4-8*z**2+1
                    arg = m*(tau+4*bg.log2*(s-1))/2
                    value = a*T*(acb(0,1)*arg).exp()
                    for k in range(5):
                        assert line[j][k].overlaps(value[k].real)
