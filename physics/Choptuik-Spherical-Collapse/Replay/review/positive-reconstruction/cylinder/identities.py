"""Symbolic differentiation over exact multivariate Laurent polynomials."""
from fractions import Fraction as F
from collections import defaultdict

from dyadic import check


def poly(x):
    if isinstance(x,Series):
        return x
    return Series({():F(x)})


class Series(dict):
    def __init__(self,coeff):
        super().__init__((k,v) for k,v in coeff.items() if v)

    def __add__(self,x):
        a=self.copy()
        for k,v in poly(x).items():
            a[k]=a.get(k,0)+v
        return Series(a)

    __radd__=__add__

    def __neg__(self):
        return Series({k:-v for k,v in self.items()})

    def __sub__(self,x):
        return self+(-poly(x))

    def __rsub__(self,x):
        return poly(x)+(-self)

    def __mul__(self,x):
        a=defaultdict(F)
        b=poly(x)
        for k,v in self.items():
            for r,t in b.items():
                m=dict(k)
                for y,j in r:
                    m[y]=m.get(y,0)+j
                    if not m[y]:
                        del m[y]
                a[tuple(sorted(m.items()))]+=v*t
        return Series(a)

    __rmul__=__mul__

    def inv(self):
        check(len(self)==1,'Laurent reciprocal')
        (k,v),=self.items()
        return Series({tuple((name,-e) for name,e in k):1/v})

    def __truediv__(self,x):
        return self*poly(x).inv()

    def __rtruediv__(self,x):
        return poly(x)*self.inv()

    def __pow__(self,n):
        a=poly(1)
        for _ in range(n):
            a=a*self
        return a

    def jet(self,values):
        result=poly(0)
        for key,coeff in self.items():
            for name,n in key:
                v=values[name]
                if v:
                    result+=Series({key:n*coeff})*v/sym(name)
        return result


def sym(name):
    return Series({((name,1),):F(1)})


def vars_of(names):
    return map(sym,names.split())


def derivative(**rules):
    return lambda val:poly(val).jet(rules)


def escaping(eq):
    # On the characteristic rectangle, d can vanish. No reciprocal of d occurs.
    x,m,a,k,z,t,l,e=vars_of('x m a k z t l e')
    d=1-2*m/x
    av=2*a*k*m/x**2
    du=derivative(x=a,m=d*z**2/a,k=2*k*z**2/(x*a),t=-k*d*z/x)
    dv=derivative(x=k*d+l,m=t**2/k+e,a=av,z=-a*t/x)
    eq('null radius error',av-du(k*d))
    eq('null mass error',dv(d*z**2/a)-du(t**2/k)-2*z**2/(x*a)*(m*l/x-e))
    dv=derivative(x=k*d,m=t**2/k,a=av,z=-a*t/x)
    eq('closed scalar differential',dv(z/x)-du(t/x))
    eq('ingoing constraint',du(-1/(4*k))-2*z**2/(4*x*a*k))
    eq('null mixed log lapse',du(2*k*m/x**2)+dv(2*z**2/(x*a))+
       4*a*k*m/x**3+4*z*t/x**2)
    eq('outgoing constraint',dv(-d/(4*a))-t**2/(2*x*a*k))


def cylinder(eq):
    x,d,q,Q,Z,b,ab,delta=vars_of('x d q Q Z b ab delta')
    k=1/d-1
    W=q-Z
    P=Q+k*q
    source=2*k*Q+2*(1+k)*q**3-3*k*q
    A=2*(1+k)*q*(q+Z)-k
    m=(1-d)*x/2
    dx=derivative(x=1,b=b*k/x,d=(1-d-2*d*q**2)/x,q=(Q-q)/x,
                  Z=(Q-q-P+k*W)/x)  # Differentiated x psi_u=bW, using x h_u=bP.
    dot=derivative(x=0,q=P-W,d=-2*d*(q**2-Z**2))
    ell=derivative(x=x,q=-(1+k)*q+W,Q=Q-source,d=1-d-2*d*Z**2,
                   ab=k*ab,delta=-(1+k)*delta+W)
    eq('radial mass',dx(m)-d*q**2)
    eq('incoming radial derivative',x*dx(d)-dot(d)-ell(d))
    eq('incoming scalar derivative',x*dx(q)-dot(q)-ell(q))
    eq('flux split',dot(m)/x-d*(q**2-Z**2))
    eq('virial identity',b/x*dot(d*q**2/x**2-m/x**3)-dx(b*d*q**2/x**2)-
       b*d/x**3*((q+Z)**2+2*q**2*Z**2))
    eq('outgoing damping',x*dx(W)+(x*dx(b)/b-1)*W/2+(1+k)*W/2-P)
    # x Dq = x(Dh-Dpsi) and D h = b_x q.
    Dq=dx(b)*q+b*Z/x
    eq('wave compatibility',x*(Dq+b*dx(q))/b+W-P)
    eq('incoming momentum',ell(P)-(1-2*k)*P+A*W)
    eq('incoming lapse',ell(k)-(1+k)*(2*Z**2-k))
    eq('incoming mean',ell(ab*x*q)-ab*x*W)
    eq('momentum integrating factor',ell(ab**2*P/x)+ab**2*A*W/x)
    eq('cylinder energy',dot(q**2)-dot(d)/(2*d)-2*q*P+W**2)
    eq('dotted lapse',dot(k)-2*(1+k)*(2*q*W-W**2))
    dG=-dot(k*q**2)-(dot(k)+dot(d)/d)/4
    eq('dotted projection',dG+2*k*q*P+q*A*W-k*W**2/2)
    eq('momentum projection',ell(ab*q*P)-ab*(dG+W*P-k*W**2/2))
    eq('subtraction',ell(ab*delta*P)-ab*(W*P-2*k*delta*P-delta*A*W))


def infinity(eq):
    z,m,g,F0,H,b=vars_of('z m g F0 H b')
    d=1-2*m*z
    q=z*(z*H-F0)
    h=z**2*H
    # D x = -b, D h = b_x q, x=1/z.
    Dz=b*z**2
    Dh=2*m*g*z**2*q
    eq('compact transport',Dh/z**2-2*h*Dz/z**3-
       ((-2*z*b+2*m*g*z**2)*H-2*m*g*z*F0))
    eq('compact mass',-d*q**2/z**2+d*(z*H-F0)**2)
    eq('compact lapse',-2*z*q**2/z**2+2*z*(z*H-F0)**2)
    dz=derivative(z=1,m=-d*(z*H-F0)**2,g=-2*z*g*(z*H-F0)**2)
    eq('radial Einstein',-z**2*dz(g*d)-2*m*g*z**2)


def end(eq):
    r,a,l,s,F0,Z,V,A,L,U,C,e=vars_of('r a l s F0 Z V A L U C e')
    d=s**2
    H=a*l*(1-d)/(r*d)
    B=2*a*l/d
    mass=r*(1-d)/2
    rs=(a*(1-d)-2*d*Z**2/a)/(2*r*s)
    rv=(l*(1-d)-2*d*V**2/l)/(2*r*s)
    Ds=derivative(r=a,a=A,l=H,s=rs,F0=Z+a*F0/r,V=-l*Z/r,U=0,C=0)
    Dv=derivative(r=l,a=H,l=L,s=rv,F0=V+l*F0/r,Z=-a*V/r,U=0,C=0,A=Ds(H))
    eq('end scalar',Ds(V+l*F0/r)-H*F0/r)
    eq('end radial flux',Dv(mass)-d*V**2/l)
    eq('end past flux',Ds(mass)-d*Z**2/a)
    # Allow error e in past mass equation.
    De=derivative(r=a,l=H,s=rs-e/(r*s),V=-l*Z/r)
    eq('end mass propagation',De(d*V**2/l)-Dv(d*Z**2/a)+2*V**2*e/(r*l))
    eq('past log lapse',Ds(B)/B-A/a-2*Z**2/(r*a))
    eq('radial log lapse',Dv(B)/B-L/l-2*V**2/(r*l))
    eq('mixed log lapse',Dv(Ds(B)/B)+2*H/r+4*Z*V/r**2)
    # Four-dimensional Ricci calculation, U=cos(theta), C=1-U^2.
    I=range(4)
    g={(0,1):B,(1,0):B,(2,2):r**2/C,(3,3):r**2*C}
    gi={key:v.inv() for key,v in g.items()}
    g=defaultdict(lambda:poly(0),g)
    gi=defaultdict(lambda:poly(0),gi)
    # Only the mixed second derivative of ln B enters Ricci.
    ang=derivative(U=1,C=-2*U,r=0,a=0,l=0,s=0,A=0,L=0,V=0,Z=0)
    delta=[Ds,Dv,ang,lambda _:poly(0)]
    conn={}
    for i in I:
        for j in I:
            for n in I:
                conn[i,j,n]=sum(gi[i,k]*(delta[j](g[k,n])+delta[n](g[k,j])-delta[k](g[j,n]))
                                 for k in I)/2
    def dc(h,i,j,n):
        if i==j==n and i<2:
            if h==i:
                return poly(0)  # cancels in the diagonal Ricci contraction
            if h<2:
                return Dv(Ds(B)/B)
        return delta[h](conn[i,j,n])
    grad=[Z/r,V/r,poly(0),poly(0)]
    for i in I:
        for j in I:
            Ric=sum(dc(k,k,i,j)-dc(j,k,i,k) for k in I)+sum(
                conn[k,k,h]*conn[h,i,j]-conn[k,j,h]*conn[h,i,k] for k in I for h in I)
            eq(f'Ricci {i}{j}',Ric-4*grad[i]*grad[j])
    mixed=Ds(V/r)
    eq('wave',2*mixed/B-sum(gi[i,j]*conn[k,i,j]*grad[k] for i in I for j in I for k in I))
    eq('radius metric',2*a*l/B-d)
    eq('geodesic angular',conn[1,2,2]+a/(B*r)*g[2,2])
    eq('geodesic angular azimuth',conn[1,3,3]+a/(B*r)*g[3,3])
    T=[1/(2*a),1/(2*l)]
    N=[-s/(2*a),s/(2*l)]
    def inner(v,w):
        return B*(v[0]*w[1]+v[1]*w[0])
    def act(v,f):
        return v[0]*Ds(f)+v[1]*Dv(f)
    eq('areal slope',act(T,r)-1)
    eq('normal radius',act(N,r))
    eq('induced metric',inner(T,T)-1/d)
    eq('orthogonality',inner(T,N))
    eq('timelike normal',inner(N,N)+1)
    acc=[act(T,T[i])+sum(conn[i,j,k]*T[j]*T[k] for j in range(2) for k in range(2))
         for i in range(2)]
    phi=act(T,F0/r)
    mom=act(N,F0/r)
    eq('extrinsic curvature',d*inner(N,acc)+2*r*mom*phi)
    eq('constraint mass',act(T,mass)-r**2*(mom**2+d*phi**2))
    eq('ADM integrand',r*(1/d-1)/2-mass/d)


def prove():
    done=[]
    def eq(name,expr):
        check(not poly(expr),name+' failed: '+str(poly(expr)))
        done.append(name)
    for fn in (escaping,cylinder,infinity,end):
        fn(eq)
    return done


if __name__=='__main__':
    print(prove())
