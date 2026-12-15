"""Exact helicity-2 Einstein identity for arbitrary stationary radial coefficients."""
import sympy as p
from reconstruction import equations


def transverse(g,pert,zero,coords):
    """Check orbit trace and divergence using the constant angular volume density."""
    gamma=g[2:,2:]
    inv=gamma.inv()
    mixed=inv*pert[2:,2:]
    up=mixed*inv
    assert p.cancel(p.trace(mixed).subs(zero))==0
    for j,y in enumerate(coords):
        dr=sum(mixed[i,j].diff(x) for i,x in enumerate(coords))
        tr=p.trace(up*gamma.diff(y))/2
        assert p.cancel((dr-tr).subs(zero))==0


def static_check():
    s,K,k,y=p.symbols('s K k y',positive=True)
    x=s+y
    d=s*s*(1+2*s)
    A=1+3*s
    wh=2*K*p.sqrt(1+1/(2*s))
    Z=k+wh*(1-(s*s+d)/(x*x+d))
    potential=x*(x*x+d)*Z**2/(4*y*y*(A+y)**2)+(K-K*K*x*x/(x*x+d))/(A+y)
    H=wh*x*(x+s)/(2*(A+y)**2)
    G=x*(x*x+d)/(4*(A+y)**2)
    C=K/(A+y)+K*K*x/(2*s*(A+y)**2)
    assert p.cancel(potential-C-k/y*H-(k/y)**2*G)==0
    alpha=p.sqrt(G.subs(y,0))
    beta=K*p.sqrt((1+2*s)/(1+s))/A
    assert p.simplify(H.subs(y,0)-2*alpha*beta)==0


def check():
    X,A,T,P,Q=p.symbols("X A T P Q")
    h,f,c,b,s=p.symbols('h f c b S')
    dh,df,dc,db,ds=p.symbols('h1 f1 c1 b1 S1')
    x,mu,u,omega,K=p.symbols('x m u omega K')
    h2,f2,c2,b2,s2=p.symbols('h2 f2 c2 b2 S2')
    z=x+X
    m=mu+A
    H,F,C,B,S=[a+X*j+X**2*r/2 for a,j,r in zip((h,f,c,b,s),(dh,df,dc,db,ds),(h2,f2,c2,b2,s2))]
    D=p.Matrix([C,0,0,1,m/2])
    g=p.zeros(5)
    g[0,0]=-H**2*F
    g[0,1]=g[1,0]=H
    q=u-2*mu*A-A*A
    g+=p.diag(0,0,1/q,0,q)*z/4+D*D.T*B
    E=p.Matrix([0,0,1,0,p.I*q])
    w=-p.I*omega*T+2*p.I*K*P
    a=(K-4)/2
    angular=(1+a*(q-u)/u+a*(a-1)*(q-u)**2/(2*u**2))
    pert=z/4*S*(1+w+w*w/2)*angular*(E*E.T)
    ric=equations(g,pert,T,X,A,P,Q)
    zero={T:0,X:0,A:0,P:0,Q:0}
    transverse(g,pert,zero,(A,P,Q))
    # Factor out horizontal background curvature.
    base=ric(2,2,0)*4*u/x
    j=1/x+db/(2*b)
    Z=omega+2*K*c
    wave=(f*s2+((j+dh/h)*f+df)*ds-p.I*(2*Z*ds+(Z*j+2*K*dc)*s)/h
            -(4*K**2/b-4*K/x)*s)
    desired=x/4*(base*s-wave/2)*(E*E.T).subs(zero)
    for i in range(5):
        for j in range(i,5):
            r=p.factor(ric(i,j,1)-desired[i,j])
            val=p.factor(r.subs(u,1-mu*mu))
            assert val==0

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    check()
    static_check()
    print('PASS  TT tensor, arbitrary stationary radial jets, all 15 Einstein rows, static potential')
