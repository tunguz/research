"""Exact bounds for the spacelike end and a directional-derivative audit."""
from fractions import Fraction as Q
from dataclasses import dataclass
import sympy as s


def require(condition,name):
    if not condition:
        raise ArithmeticError(name)


@dataclass(frozen=True)
class Bound:
    size:Q
    lip:Q

    def __post_init__(self):
        require(isinstance(self.size,(int,Q)) and isinstance(self.lip,(int,Q))
                and min(self.size,self.lip)>=0,'positive rational majorants')

    def __add__(self,other):
        return Bound(self.size+other.size,self.lip+other.lip)

    def __mul__(self,other):
        return Bound(self.size*other.size,self.size*other.lip+self.lip*other.size)

    def invert(self,floor):
        require(isinstance(floor,(int,Q)) and 0<floor<=self.size,'reciprocal margin')
        return Bound(Q(1,floor),self.lip*Q(1,floor**2))


def contraction():
    one=Bound(1,0)
    two=one+one
    v=1024
    unit=Bound(Q(1,v),0)
    radius=Q(1,4)
    # m_b' <= 2(|F_b'|^2+4/(s+v)^2). Use the weaker unit trace bound.
    edge=1+2+Q(8,v)
    require(1-2*edge/v>Q('.99'),'trace continuation')
    u=Bound(1+radius,1)
    inv=u.invert(1-radius)
    f=Bound(2+radius,1)
    m=Bound(edge+radius,1)
    diff=two*unit*m*inv
    d=one+diff
    floor=1-diff.size
    require(floor>Q('.99'),'metric')
    H=two*u*u*m*inv*inv*d.invert(floor)
    Y=H*f*inv*Bound(Q(1,2),0)
    angular=unit*Y+u*f*inv
    mass=d*inv*angular*angular
    major={name:unit*x for name,x in [('a',H),('lambda',H),('F',Y),('mass',mass)]}
    shift=max(x.size for x in major.values())
    lip=max(x.lip for x in major.values())
    require(shift<=Q(695,25992)<radius and lip<=Q(189125,1111158)<1,'global contraction')
    require(4*(1-radius)**2/d.size>2 and 4*(1+radius)**2/floor<7,'null lapse')
    require(edge+major['mass'].size<Q('3.03'),'coarse ADM')
    # 433/250 is a lower rational for sqrt(3). The stricter trace choice
    # gives ||F_b'||_2 <= 2^-12 and the flux remainder uses the Y bound.
    require(Y.size<28 and Q(433,250)**2<3 and 32**2==v,'radiation norm')
    tail=(Q(1,4096)+Y.size/(Q(433,250)*v*32))**2
    require(tail<Q('1e-6'),'ADM margin')
    return dict(V=v,component={k:[str(z.size),str(z.lip)] for k,z in major.items()},
                d_floor=str(floor),displacement=str(shift),lip=str(lip),ADM_excess=str(tail))


def identities():
    passed=[]
    def eq(name,x,y=0):
        expr=s.cancel(x-y)
        require(expr==0 and name not in passed,name)
        passed.append(name)
    def diff(f,dx):
        return sum(s.diff(f,x)*fx for x,fx in dx.items())

    # Past null system. Use the Ricci tensor of a two-sphere warped product.
    a,l,m,r,F,Z,v,aa,ll,defect=s.symbols('a l m r F Z v aa ll defect',positive=True)
    d=1-2*m/r
    B=2*a*l/d
    H=B*m/r**2
    ds={r:a,l:H,a:aa,m:d*Z**2/a,F:Z+a*F/r,v:-l*Z/r}
    dv={r:l,a:H,l:ll,m:d*v**2/l,F:v+l*F/r,Z:-a*v/r}
    eq('wave_s',diff(ds[F],dv),H*F/r)
    eq('wave_v',diff(dv[F],ds),H*F/r)
    eq('propagate_mass',diff(dv[m],dict(ds)|{m:ds[m]+defect})-diff(ds[m],dv),
       -2*v**2*defect/(r*l))
    ls,lv=diff(B,ds)/B,diff(B,dv)/B
    eq('logB_s',ls,aa/a+2*Z**2/(r*a))
    eq('logB_v',lv,ll/l+2*v**2/(r*l))
    lsv=diff(s.cancel(ls),dict(dv)|{aa:diff(H,ds)})
    eq('Ricci_ss',-2*(aa-ls*a)/r,4*(Z/r)**2)
    eq('Ricci_vv',-2*(ll-lv*l)/r,4*(v/r)**2)
    eq('Ricci_sv',-lsv-2*H/r,4*Z*v/r**2)
    eq('Ricci_sphere',1-2*a*l/B-2*r*H/B)
    eq('radius_squared_norm',2*a*l/B,d)
    eq('scalar',diff(Z/r,dv)+(a*v+l*Z)/r**2)
    T=(1/(2*a),1/(2*l))
    # Normal divided by sqrt(d).
    N=(-T[0],T[1])
    inner=lambda x,y:B*(x[0]*y[1]+x[1]*y[0])
    eq('tangent',inner(T,T)*d,1)
    eq('normal',inner(N,N)*d,-1)
    eq('orthogonality',inner(N,T))
    eq('radius_normal',a*N[0]+l*N[1])
    eq('radius_tangent',a*T[0]+l*T[1],1)
    Dt=lambda f:T[0]*diff(f,ds)+T[1]*diff(f,dv)
    grad=(Dt(T[0])+ls*T[0]**2,Dt(T[1])+lv*T[1]**2)
    pi=(N[0]*Z+N[1]*v)/r
    phi=(T[0]*Z+T[1]*v)/r
    eq('curvature',d*inner(N,grad),-2*r*pi*phi)
    eq('mass_constraint',Dt(m),r**2*d*(pi**2+phi**2))
    eq('ADM_integrand',r*(1/d-1)/2,m/d)

    # Unit cylinder in retarded time. Differentiate at fixed radius x
    # and at fixed incoming label. Here b is the Bondi lapse.
    x,b,q,Qw,k,W,delta,ab=s.symbols('x b q Q k W delta ab')
    d=1/(1+k)
    Z=q-W
    P=Qw+k*q
    mass=x*(1-d)/2
    F=(2*k-1)*Qw+2*(1+k)*q**3-3*k*q
    partial={x:x,k:(1+k)*(2*q*q-k),b:k*b,q:Qw-q}
    dot={q:P-W,k:2*(1+k)*(2*q*W-W*W)}
    ell={k:partial[k]-dot[k],q:partial[q]-dot[q],Qw:-F,ab:k*ab,delta:W-(1+k)*delta}
    eq('energy',diff(q*q+s.log(1+k)/2,dot),2*q*P-W**2)
    eq('retarded_mass',diff(mass,dot),x*d*(q*q-Z**2))
    eq('radial_mass',diff(mass,partial),x*d*q**2)
    eq('virial',b*diff(d*q*q/x**2-mass/x**3,dot)-diff(b*d*q*q/x**2,partial),
       b*d*((q+Z)**2+2*q*q*Z**2)/x**2)
    A=2*(1+k)*q*(q+Z)-k
    G=-k*q*q-(k-s.log(1+k))/4
    eq('incident',diff(P,ell),(1-2*k)*P-A*W)
    eq('projection_q',diff(ab*q*P,ell),ab*(diff(G,dot)+W*P-k*W**2/2))
    eq('projection_delta',diff(ab*delta*P,ell),ab*(W*P-2*k*delta*P-delta*A*W))

    # Small-cone comparison, including the shifted axis.
    y,eps,t,c,u=s.symbols('y eps t c u',positive=True)
    V2=16*y*y/(1+129*y*y)
    eq('cubic_sign',2-3*u+u**3,(1-u)**2*(2+u))
    eq('barrier_log',y*s.diff(V2,y)/(2*V2),1-129*V2/16)
    Y=(x+eps)/(t+x+eps)
    eq('shifted_axis',x*(s.diff(Y,t)/c-s.diff(Y,x))/Y,
       -x/(x+eps)+x*(c-1)/(c*(t+x+eps)))
    require(Q('0.35')**2<Q(8,65) and Q(129,16)>8 and 6+4*Q(8,65)<8 and
            Q(16,65)<1,'dispersion threshold')
    return passed


def run():
    return dict(spacelike=contraction(),identities=identities())


if __name__=='__main__':
    import json
    print(json.dumps(run(),indent=2))
