"""Stage 3 comparison identities. No external numerical or symbolic package."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from laurent import Jet,Q,lift,symbols

HERE=Path(__file__).resolve().parent


class Identities:
    def __init__(self):
        self.names=[]

    def __call__(self,key,lhs,rhs):
        if not key or key in self.names:
            raise ValueError('missing or repeated identity name')
        difference=lift(lhs)-rhs
        if difference.terms:
            raise ArithmeticError((key,difference.terms))
        self.names.append(key)


def curvature(y,n,w,p,m):
    P=(16*n**2*p+20*n*m*w-48*n**2*m+20*y**2*n**4*m
       +20*y*n**4*w-24*y*n**5+8*y**3*n**7)
    return P,12*m-13*p,12*n-7*w


def dynamics(test):
    y,w,n,b,G,S,p,m,T,j,z=symbols('y w n b G S p m T j z')
    # p=w_y, j=w_yy, z=w_yyy, m=n_y, T=S_y.
    b2=2*(G*n*n-S)
    dg=2*y*n**2*G
    def dy(a):
        return a.vary(y=1,w=p,p=j,j=z,n=m,b=y*S,G=dg,S=T)
    def reduce(a):
        return a.at(m=(w-2*n)/y,T=(b2-S)/y).at(G=b+y*y*S)
    def radial(key,f,g):
        test('radial/'+key,reduce(dy(f)),reduce(g))
    radial('n',y*y*n,y*w)
    radial('lapse',y*b,G)
    radial('average',y**3*S,2*y*y*n*n*G)
    radial('b_y',y*S,b2)
    radial('S',G*n*n,2*G*n*(m+y*n**3))
    b3=4*G*n*(m+y*n**3)-2*T
    test('radial/b_yyy',dy(b2),b3)
    R=y*n*(2*n*n*G-3*S)
    Z=6*n*n*G-3*S
    R1=Z*(w-2*n)+2*n**3*G+4*y*y*n**5*G-3*b2*n
    w_source=(2*y*S-1)*w+R
    p_source=(3*y*S-2)*p+2*b2*w+R1
    P,Q2,L=curvature(y,n,w,p,m)
    R2=G*P+S*Q2+T*L
    j_source=(4*y*S-3)*j+R2
    hdot=(b-y)*w+(G-b)*n
    radial('wave law',hdot,(b-y)*p+w_source)
    radial('R_y',R,R1)
    radial('slope law',(b-y)*p+w_source,(b-y)*j+p_source)
    radial('curvature law',(b-y)*j+p_source,(b-y)*z+j_source)
    # Stronger check with unconstrained m and S_y after simplifying R_y.
    test('radial/curvature regrouped',3*b2*p+dy(2*b2*w+R1),R2)
    test('radial/axis speed',((b-y)*p+w_source).at(y=0),b*p-w)
    test('radial/axis slope turn',((b-y)*j+p_source).at(y=0,n=0,w=0),b*j-2*p)
    # Endpoint subtraction. For h, compute the weighted n source as well.
    u,w0,p0,j0,z0,b0,S0,n0,G0,m0,T0=symbols('u w0 p0 j0 z0 b0 S0 n0 G0 m0 T0')
    def base(a):
        return a.at(w=w0,p=p0,j=j0,z=z0,b=b0,S=S0,n=n0,G=G0,m=m0,T=T0)
    def along(a,v):
        return a-base(a)+(y-b)*(v-base(v))
    test('difference/primitive',along(hdot,w),
         (b-b0)*w0+(G-b)*n-(G0-b0)*n0)
    for number,(rhs,field,slope,k,forcing) in enumerate([
        (w_source,w,p,2,R),(p_source,p,j,3,2*b2*w+R1),
        (j_source,j,z,4,R2)
    ]):
        expr=(k*y*S-(k-1))*(field-base(field))
        expr+=k*y*(S-S0)*base(field)+(b-b0)*base(slope)+forcing-base(forcing)
        test('difference/row '+str(number),along((b-y)*slope+rhs,slope),expr)
    test('difference/slope split',2*b2*w-base(2*b2*w),
         2*b2*(w-w0)+2*w0*(b2-base(b2)))
    # Variation on the chord, independent of the radial derivative above.
    A,B,q,u0,dw,dn,dG,dS,dT=symbols('A B q u0 dw dn dG dS dT')
    F=y*b
    K=n*F
    M=n*(1-F)
    H=4*((F-1)*A-F*B)
    dotG=4*G*(A-B)
    dotb=H/y
    dotby=4*((y*S+1/y**2)*A-y*S*B)
    logdiff=dict(y=1,A=K*q,B=-M*q,b=y*S)
    test('variation/log G',(4*(A-B)).vary(**logdiff),4*n*q)
    test('variation/normalization',H.vary(**logdiff),dotG.at(G=b+y**2*S))
    test('variation/b derivative',dotb.vary(**logdiff),dotby)
    test('variation/trace consistency',(dotG-dotb).at(G=b+y*y*S),y*dotby)
    test('variation/right boundary',H.at(b=1,y=1,B=0),0)
    test('variation/left boundary',H.at(y=0,A=0),0)
    test('variation/A0 identity',(y*u0**2).vary(y=1,u0=(u-u0)/y),u**2-(u-u0)**2)
    a=4*(n*G-(w0-n)*(1-F)/y)
    d=-4*(n*G+(w0-n)*b)
    chord=dict(n=q/y,b=dotb,G=dotG,S=dotby/y,w=dw)
    forcing=((G-b)*n+w0*b).vary(**chord)
    test('variation/primitive forcing',reduce(forcing.at(q=u-u0)),
         reduce(a*A+d*B+y*S*(u-u0)))
    C=2*w0-3*n
    A1=-(1-F)*p0+C*(y**2*S+1/y)+2*y*y*n**3*G
    B1=-b*p0-C*y*S-2*y*n**3*G
    wforc=(R+b*p0+2*w0*y*S).vary(**chord)
    test('variation/wave forcing',wforc,4*(A1*A/y+B1*B)+Z*q)
    test('variation/wave singular part',4*(A1*A/y+B1*B),4*(
         (-(1-F)*p0+C*y**2*S+2*y*y*n**3*G)*A/y+B1*B+C*A/y**2))
    v1,v2=symbols('v1 v2')
    test('variation/joint lapse multiplier',v1*dotb+v2*dotG,
         4*((-(1-F)*v1+y*v2*G)*A/y+(-b*v1-v2*G)*B))
    # Slope and curvature keep G and S independent to charge each multiplier.
    vary=dict(n=dn,G=dG,S=dS,w=dw,T=dT)
    Cu=6*n**2*w-16*n**3+4*y*y*n**5+4*n*n*w0
    Cn=(12*n*w-48*n*n+20*y*y*n**4+8*n*w0)*G+12*S
    Cs=3*y*p0-4*w0-3*w+12*n
    pforc=(R1+2*b2*w0+3*y*S*p0).vary(**vary)
    test('variation/slope forcing',pforc,Cu*dG+Cn*dn+Cs*dS+Z*dw)
    Pn=32*n*p+20*m*w-96*n*m+80*y*y*n**3*m+80*y*n**3*w-120*y*n**4+56*y**3*n**6
    Pw=20*n*m+20*y*n**4
    test('variation/curvature n coefficient',P.vary(n=1),Pn)
    test('variation/curvature w coefficient',P.vary(w=1),Pw)
    test('variation/curvature frozen forcing',(R2+4*y*S*j0).vary(**vary),
         P*dG+G*(Pn*dn+Pw*dw)+(12*dn-7*dw)*T+L*dT+(Q2+4*y*j0)*dS)
    test('variation/curvature endpoint restoration',R2-R2.at(p=p0,m=m0,T=T0),
         (16*G*n*n-13*S)*(p-p0)+((20*n*w-48*n*n+20*y*y*n**4)*G+12*S)*(m-m0)+L*(T-T0))
    # Local integrand for S_y=4 A_3[integrand].
    inner=G*n*(m+y*n**3)
    test('variation/S_y frozen',inner.vary(**vary),
         dG*n*(m+y*n**3)+G*dn*(m+4*y*n**3))
    test('variation/S_y restored',inner-inner.at(m=m0),G*n*(m-m0))
    test('variation/S',(G*n**2).vary(**vary),dG*n*n+2*G*n*dn)


def kernel(test):
    z,y,h,L,M,Qz,d,D,a,dY,QY,S,g=symbols('z y h L M Qz d D a dY QY S g')
    # z is the dummy coordinate, h=P(z)-P(y), D=dbar(z).
    derivative=dict(z=1,h=L/z,Qz=-M/z,D=(d-D)/z)
    def prime(v):
        return v.vary(**derivative)
    u,U=symbols('u U')
    # Primitive of u is U(z), derivative u. Products here justify integration by parts.
    test('kernel/lower source',(U*h).vary(U=u,h=L/z),u*(L+h)-L*(u-U/z))
    test('kernel/upper source',(U*Qz).vary(U=u,Qz=-M/z),M*(u-U/z)-(M-Qz)*u)
    offset=dY*QY+S
    near=a*h-offset
    far=-dY*Qz
    T=L+h
    row=a*T-offset
    test('kernel/lower row',prime(z*near),row)
    test('kernel/upper row',prime(z*far),dY*(M-Qz))
    test('kernel/lower energy',row**2,a*a*L*L+prime(z*near**2))
    test('kernel/upper energy',(dY*(M-Qz))**2,dY**2*M**2+prime(z*far**2))
    test('kernel/jump',y*near.at(h=0)**2-y*far.at(Qz=QY)**2,y*S*S+2*y*S*dY*QY)
    test('kernel/mean',prime(z*h),T)
    test('kernel/second moment',prime(z*h*h),T*T-L*L)
    test('kernel/mixed moment',prime(z*D*h),d*T-L*(d-D))
    # A single local primitive eliminates all the P(z)-P(y) terms at once.
    primitive=z*a*h*(a*h+2*(g*D-offset))
    test('kernel/triangle', (row+g*d)**2,
         a*a*L*L+2*a*g*L*(d-D)+(g*d-offset)**2+prime(primitive))
    test('kernel/triangle upper endpoint',primitive.at(h=0),0)
    test('kernel/triangle lower endpoint',primitive.at(z=0),0)
    first,second=symbols('first second')
    test('kernel/centered variance',g*g*second-2*g*offset*first+offset**2,
         g*g*(second-first**2)+(g*first-offset)**2)
    norm,alpha,pair,score=symbols('norm alpha pair score')
    test('kernel/subtract constant',norm+2*alpha*(-alpha)+alpha**2,norm-alpha**2)
    test('kernel/constant contribution',score,(score+alpha*pair**2)-alpha*pair**2)


def comparison(test):
    y,z,u,w,b,k,m,e,r,v=symbols('y z u w b k m e r v')
    def integrate(expr,name,a,b):
        def unit(key,c):
            exponent=dict(key).get(name,0)
            if exponent<0:
                raise ValueError('only ordinary polynomials allowed')
            coefficient=Jet([([(x,k) for x,k in key if x!=name],c)])
            return coefficient*(lift(b)**(exponent+1)-lift(a)**(exponent+1))/(exponent+1)
        return sum(unit(key,c) for key,c in expr.terms.items())
    diff=e*(y*y-z*z)/2
    test('comparison/sup initialization',
         integrate(diff,'z',0,y)-integrate(diff,'z',y,1),
         e*(Q(1,3)-(1-y)*(4*y*y+y+1)/6))
    test('comparison/variance initialization',
         integrate(integrate(diff**2,'z',0,1),'y',0,1)/2,e**2/45)
    test('comparison/flux',((y-b)*u**2/2).vary(y=1,b=k,u=w),
         (1-k)*u**2/2+(y-b)*u*w)
    theta,av,end=symbols('theta av end')
    test('comparison/energy diagonal',(1-end)/2+av,(1+av+(av-end))/2)
    test('comparison/chord average',integrate(m*(1-theta),'theta',0,1),m/2)
    n,N,G,m0=symbols('n N G m0')
    test('comparison/oscillation',integrate(4*y*N*r/2,'y',0,1),N*r)
    test('comparison/normalized comparison',2*y*((n+r/2)**2-n**2),r*y*(2*n+r/2))
    test('comparison/S bound',G*N*r*n**2+2*G*n*r/2,G*r*(n+n*n*N))
    test('comparison/frozen derivative bound',G*N*r*n*(m0+y*n**3)+G*r*(m0+4*y*n**3)/2,
         G*r*(m0*(Q(1,2)+n*N)+y*n**3*(2+n*N)))
    test('comparison/H2 bound',12*r/2+7*r,13*r)
    test('comparison/first cell',integrate(2*z*v,'z',0,y),y*y*v)
    p,p1,W,W1,b1=symbols('p p1 W W1 b1')
    test('comparison/axis mismatch',((b1*p1-W1)-(b*p-W))/2,
         (b1*(p1-p)+(b1-b)*p-(W1-W))/2)


def report():
    t=Identities()
    dynamics(t)
    kernel(t)
    comparison(t)
    return dict(status='PASS_RETURN_ALGEBRA',identities=t.names,
                sources={name:sha256((HERE/name).read_bytes()).hexdigest()
                         for name in ('laurent.py','verify.py')})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    a=parser.parse_args()
    result=report()
    a.out.mkdir(parents=True,exist_ok=True)
    (a.out/'certificate.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(result['status'],len(result['identities']),'exact identities')
