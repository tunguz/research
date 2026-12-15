"""Independent rational-coordinate ADM Hessian spot checks using full spatial curvature."""
import sympy as sp
from flint import fmpq, fmpq_poly
from energy import energy, constraint_factor

x, mu, t = sp.symbols('x mu t')
s=sp.Rational(7,5)
d=s*s*(1+2*s)
e=2*d*s*(1+s)**2
X=x/4
Y=x+d/x
f=4*(x-s)**2*(x+1+2*s)/x
k=1/x + sp.diff(Y,x)/(2*Y)
P=(3*mu**2-1)/2
Q=1-mu**2
V=3*mu*Q

def rational(value):
    a,b=value.as_numer_denom()
    return fmpq(int(a),int(b))

def tensor_test(x0):
    r=x-x0
    a=1-2*r+3*r**2
    b=-2+r+r**2
    D=2+3*r-2*r**2
    L=3-3*r+r**2
    l=5-2*r
    # Fix j by the proposed scalar constraint, using its independent
    # unsolved form. A first-order jet suffices for evaluating H.
    W=e/(2*X**2*Y**2)
    g=Y/(8*X**2)
    H=2/X-g+12-W
    u=1/(2*x)
    v=Y.diff(x)/(2*Y)
    rhs=((2*H+12/X)*a-4*f*(u-v)*b.diff(x)+2*k*f*a.diff(x)
         +g*(8*b+24*D)-16*b/X-12*f*(L.diff(x)+(u+k)*L)-6*f.diff(x)*L)
    j=rhs/(2*W)-2*b
    def val(y): return y.subs(x,x0)
    def jet(y): return val(y),val(y.diff(x))
    j0,j1=jet(j)
    j=j0+r*j1
    trial=energy(x0,[jet(y) for y in (a-6*L/k,b,D,j,l)])
    div=2*val(sp.diff(x*f*(k*a*a/2-6*L*a),x))

    # Metric expanded directly in (x,mu,psi,phi).
    B=sp.eye(4)
    B[1,0]=t*L*V
    B[2,3]=mu/2+t*D*V
    def exp(y): return 1+t*y+t*t*y*y/2
    h=B.T*sp.diag(exp(2*a*P)/f, X*exp(2*b*P)/Q, Y*exp(-4*b*P), X*Q*exp(2*b*P))*B
    # J rows correspond to x,mu and columns to psi,phi. Factor -sqrt(e) out.
    J=sp.Matrix([[1+t*P*j, t*V*l],[t*V*j1/6,t*3*Q**2*(l.diff(x)+j1/12)/4]])
    J[:,1]+=J[:,0]*mu/2
    assert all(sp.expand(J[0,i].diff(x)+J[1,i].diff(mu))==0 for i in (0,1))
    dvol2=X**2*Y*exp(2*a*P)/f

    cs=(x,mu)
    I=range(4)
    hd=[h]+[h.diff(y) for y in cs]+[h.diff(y,z) for y in cs for z in cs]
    hd=[a.subs(x,x0) for a in hd]
    def raw(m):
        def poly(s):
            p=sp.Poly(s.subs({x:x0,mu:m}),t)
            return fmpq_poly([rational(p.nth(i)) for i in range(3)])
        def mat(a): return [[poly(v) for v in row] for row in a.tolist()]
        M,*der=map(mat,hd)
        inv=sp.Matrix([[sp.Rational(str(v[0])) for v in row] for row in M]).inv()
        h0=[[rational(v) for v in row] for row in inv.tolist()]
        def mul(U,V): return [[sum(U[i][k]*V[k][j] for k in I) for j in I] for i in I]
        step=mul(h0,M)
        F=mul(step,h0)
        G=mul(step,F)
        hi=[[G[i][j]-3*F[i][j]+3*h0[i][j] for j in I] for i in I]
        def dh(i,j,k):
            return der[k][i][j] if k<2 else 0
        def dd(i,j,k,l):
            return der[2+2*k+l][i][j] if max(k,l)<2 else 0
        C={(i,j,k):(dh(i,j,k)+dh(i,k,j)-dh(j,k,i))*fmpq(1,2)
           for i in I for j in I for k in I}
        R=0
        for i in I:
            for j in I:
                for p in I:
                    for q in I:
                        if i==j or p==q or not hi[i][p] or not hi[j][q]: continue
                        z=(dd(i,q,j,p)+dd(j,p,i,q)-dd(i,p,j,q)-dd(j,q,i,p))*fmpq(1,2)
                        z+=sum(hi[m1][m2]*(C[m1,i,q]*C[m2,j,p]-C[m1,i,p]*C[m2,j,q])
                               for m1 in I for m2 in I)
                        R+=hi[i][p]*hi[j][q]*z
        JJ=mat(J)
        mom=sum(M[i][j]*hi[2+a1][2+a2]*JJ[i][a1]*JJ[j][a2]
                for i in range(2) for j in range(2) for a1 in range(2) for a2 in range(2))
        delta=mom*rational(e)-2*poly(dvol2)*(R+12)
        assert delta[0]==0 and delta[1]==0
        return delta[2]*rational(x0/2/val(dvol2.subs(t,0)))
    # Exact weighted average in latitude, with independent check points.
    abscissas=[sp.Rational(i,5) for i in range(3)]
    p=sp.interpolate([(m*m,sp.Rational(str(raw(m)))) for m in abscissas],mu)
    for m in [sp.Rational(-2,3),sp.Rational(5,6)]:
        assert rational(p.subs(mu,m*m))==raw(m)
    total=5*sp.integrate(p.subs(mu,mu**2),(mu,0,1))
    assert total==trial+div,(total,trial+div)
    print(x0, 'Hamiltonian constraint and integrated quadratic coefficient agree.')

def algebra():
    W=e/(2*X**2*Y**2)
    H=2/X-Y/(8*X**2)+12-W
    u=1/(2*x)
    v=Y.diff(x)/(2*Y)
    n=f.diff(x)/(2*f)-v
    assert sp.cancel(H-f*(k*k-2*u*u-v*v+2*k*n))==0
    assert sp.cancel(H-f*(2*u*u+v*v+k*k+2*k.diff(x))-k*f.diff(x))==0
    T=-12*(H+6/X)/k+12*f*k.diff(x)/k+12*f*(u+k)+6*f.diff(x)
    assert sp.cancel(T-constraint_factor(1/x))==0

if __name__=='__main__':
    algebra()
    for point in [sp.Rational(9,5),sp.Integer(3),sp.Integer(43)]: tensor_test(point)
