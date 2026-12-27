"""Scalar inequalities for the exterior cylinder. All radii in 3000 R_i."""
from flint import arb as R
from spectral import check


def upper(v):
    n,b=map(int,v.upper().man_exp())
    return str(-((-n*10**24<<max(0,b))//(1<<max(0,-b))))+'e-24'


def record(**kw):
    return {k:upper(v) for k,v in kw.items()}


def values(*args):
    return tuple(map(R,args))


V=2*10**17
C=3000


def flight(T,nu):
    x=R('6e-6')
    a,b=values('.75','1.23')
    check(1+R('.51')<b*(1+R('.25')) and 2*R('.35')**2<R('.25'),'lapse envelope')
    budget=12*(2*R.pi()*nu-R('1.1e-6')*T)
    need=(R(1).expm1()/x.expm1()).log()
    check(budget>R('12.6900')>need,'travel to one')
    check(a.exp()>b,'travel denominator')
    onward=((R(C*V)**a-b)/(a.exp()-b)).log()/a
    total=12*T+onward
    check(total<R('68.677')<40*T and R(8).exp()<C,'travel to last launch label')
    return record(need=need,distance=R(C*V).log(),time_upper=total)


def launch(compare):
    """Turn cell and endpoint bounds into launch and cylinder data."""
    w,z,p=compare['errors']
    g,gp,rest,q,k,a=compare['face']
    qt=q+z
    kt=(1+k)*p.exp()-1
    check(1-R('1.1')*p>0,'metric lower bound')
    at=a/(1-R('1.1')*p)
    check(qt<R('.002') and kt<R('.00032') and at<R('.00055'),'face at eight')
    check(g<R('.00253') and gp<R('.0047') and rest<R('3.7e-8'),'harmonic')
    qmax=R('.003')
    check(2*qmax**2<kt and kt<R('.00044'),'post-eight comparison')
    F=qmax+2*(1+kt)*qmax**3+3*kt*qmax
    check(F<R('.0031'),'tail equation')
    charge=w+rest+(F+gp)*at/((1-kt)*(1-at))
    check(charge<R('.00031') and charge+g<R('.00284')<qmax,'harmonic residual')
    d=1-kt*R(8).exp()/C-2*qmax**2
    check(d>0,'launch metric')
    Y=qmax**2-d.log()/2
    check(Y<R('.00018'),'initial cylinder energy')
    return record(q8=qt,k8=kt,a8=at,defect=charge,global_Q_near=g+charge,Y_initial=Y)


def barriers(A,B,N,H,D,K,M,Y):
    """Check every scalar comparison, including interpolation between the regimes."""
    e=R(1).exp()
    c0,A0,A1,cut=values('.0235','.736','.607','.0023')
    check(2*(Y.sqrt()+B)**2<c0 and Y.sqrt()+B<N,'coupled edge')
    check(2/e<A0 and 1/e.sqrt()<A1,'log estimates')
    a0=c0+cut
    a2=2*A**2+(2*N*A*A0)**2/cut
    check(1-a0-a2>0 and a0/(1-a0-a2)<H and a2/(1-a0-a2)<D,'near metric')
    check(D>0 and D<1 and H.exp()*R('2.05')**D/(1-D)<R('1.05'),'clock factor 1.05')
    check(2*(1+H+D)*(N*N/H+A*A/D)<3,'near cancellation')
    J=5*H*A+A1*D*(2*B+3*N)
    J3=H*(2*B+3*N)/3
    near=R('.00288')+J+R('7.5')*D*A
    check(near<A and J3<B,'near comparison')

    w,a,beta,c,lead,amp=values('.3501','.9999','8.01','2.001','.025','2.62')
    check(beta*w*w<a<1 and w/(1-beta*w**2/a).sqrt()<amp and A<R('.35')<w,'far profile')
    cutoff=R(10**9)
    F=amp*(4*cutoff/V)**a
    d0=c0+4*N*F*cutoff.log()
    check(F<R('5.25e-8') and (1+2*F**2)*d0<1 and
          (1+2*F**2)**2*d0/(1-(1+2*F**2)*d0)<lead,'far inner metric')
    # Use 2F/sqrt(x) <= F^2+1/x for the logarithmic term.
    Yoff,split=values('5e-9','.00017')
    check(cutoff>e**2 and (c0+4*N*w*cutoff.log())/cutoff<Yoff and
          2*N*cutoff.log()/cutoff.sqrt()<split,'far outer logarithm')
    den=1-(1+2*w*w)*Yoff
    check(den>0 and (c0+split)/den<lead and (split+(4+4*w*w)*Yoff)/den<c-2,'far outer metric')
    check(lead<H and c*w*w<R('.246') and c*amp**2<14 and D<R('.246'),'combined speed')
    far_clock=H+14/(2*a*R(8)**(2*a))+R('.246')*R(8).log()
    check(far_clock<R(2).log() and 2*R(5)**R('.25')/R('.75')<4,'clock factor 4')
    q=R('.0005')
    ksmall=lead+c*q*q
    check(ksmall<R('.02501'),'small field')
    small=2*ksmall*(B+q)+(2*(1+ksmall)*(N+q)**3).max(3*ksmall*(N+q))
    check(small<3*B,'small source')
    radius=R(2*10**6)
    check(amp*(4*radius/V)**a*radius<q,'large-field radius')
    cube=2*c+(3*c-2).max(2*(1+c*w*w)).max(2*c*(c/2).sqrt())
    check(cube<beta,'cubic reduction')
    check(1+N/q<218 and w+N/radius<R('.351') and 1+B/(q*radius)<R('1.001'),'clipping path')
    clip=(lead*(R('2.002')+3*218)+N*(6*(1+c*w*w)*R('.351')*218).max(3*c*w)+2*c*w*B)
    check(clip<79<(1-a)*radius,'clipping slack')

    h,b=values('.54','1.5')
    check(h*b<1 and 3*h<2 and b>1,'moving boundary')
    far_weight=amp*b**(h*(a+R('.5')))*R(V//4)**(h/2-(1-h)*a)
    check(h/2-(1-h)*a<0 and far_weight<R('.00245'),'far moving region')
    check(H+D*b*b<K and b*A+N<M and lead+c*far_weight**2<K and far_weight+N<M,'moving caps')
    return J,J3,h,b,a,amp,record(near=near,cube=cube,far_clock=far_clock.exp(),small=small,
                                 clip=clip,far_weight=far_weight,J=J,J3=J3)


def response(K,M):
    """Bound the quadratic form by solving a 2x2 comparison and taking its Schur complement."""
    D=K/2+K*K/4
    L=K.max(2*(1+K)*M*M)
    N=2*(1+K)*M
    R1=K/2+2*L/3+N*(D/3).sqrt()
    R2=4*K/3
    CI=(2*K).exp()
    CW=(3*K/2).exp()*(L/R(6).sqrt()+N*(4*D/27).sqrt())
    check(2*CW<1,'weighted convolution')
    # W <= a U + b I, P <= c U + d I.
    a=1/(1-2*CW)
    b=2*CI*a
    c=CW*a
    d=CI+CW*b
    rr=2*(R1*a*a+R2*a*c)
    cross=2*(2*R1*a*b+R2*(a*d+b*c))
    ii=2*(R1*b*b+R2*b*d)
    check(rr<1,'negative square')
    schur=ii+cross**2/(4*(1-rr))
    return schur,record(R1=R1,R2=R2,C_I=CI,C_W=CW,UU=rr,UI=cross,II=ii,schur=schur)


def cylinder(T,gamma):
    A,B,N,H,D,K,M,Y=values('.0035','.00345','.1084','.0266','.00023','.0272','.1141','.011')
    J,J3,h,b,a,amp,guard=barriers(A,B,N,H,D,K,M,Y)
    schur,pair=response(K,M)
    alpha=R('.0028')*(-4*T).exp()/C
    check(0<alpha<1 and 1-2*Y>0,'positive wedge')
    L=(14*T).exp()
    check(L<V and 1+b*(L/R('1.05')-1)>L and 3*h>a,'tail split')
    p1,p3=(1+K)*A,B+K*N

    def tail(j):
        r=2*a-1-h*j
        check(r>0,'decay')
        return (amp*(1+K)+(p3 if j==0 else 0))*(b**(h*j)/r).sqrt()*R(V//4)**(-r/2)

    check(h<1 and 3*h>1,'moving powers')
    I=p1*(b**h/(1-h)).sqrt()+p3/(b*(5*h-1)).sqrt()+tail(1)
    late=2/(2*alpha*(1-2*Y)).sqrt()*(p1*(R('1.05')/L).sqrt()+
                                    p3*L**(R('.5')-3*h)/(b*(6*h-1)).sqrt()+tail(0))
    def incident(energy,price):
        d=energy+2*(K*M*M+K*K/8)+schur*I**2
        early=14*T*(2*R('.00253')/R.pi()+R('7.5')*D*A+price)+(J3+K*N)/(b*(3*h-1))+(J+K*A)/h
        bound=(d.sqrt()+early)**2+late
        check(I<R('.010563') and d<R('.001211') and early<R('.054701') and
              late<R('.001553') and bound<R('.009562')<Y,'cylinder')
        factor=R(C)/2
        launch=factor*(1-(-2*bound).exp())
        mass=launch*(4*T).exp()*((1+R('2.32e-15'))/R('.0003322'))**gamma
        check(launch<R('28.411') and mass<558507,'mass coefficient')
        return record(D0=d,I=I,early=early,late=late,Y_max=bound,launch_mass=launch,mass=mass)
    q0=R('.003')
    historical=q0**2-(1-R('.00044')*R(8).exp()/C-2*q0**2).log()/2
    check(historical<R('.000237'),'historical launch')
    return dict(barrier=guard,response=pair,
                published=incident(historical,R('.000342')),
                refined=incident(R('.00018'),R('.00031')))
