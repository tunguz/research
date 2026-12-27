"""Directed exterior estimates after the incident-harmonic comparison."""
from fractions import Fraction as F
from dyadic import point as p, segment, check, exp, log, root, hi, pi


def near(A,B,N,H,D2,Y,wave_in):
    joint=2*(root(Y)+B)**2
    check(root(Y)+B<N and joint<p('.0235'),'joint cylinder bound')
    # |q1|+B <= N. Retain the cross term before bounding d from below.
    check(2/exp(1)<p('.736') and exp(p('-.5'))<p('.607'),'logarithmic maxima')
    delta=p('.0023')
    c0=joint+delta
    c2=2*A*A+(2*N*A*p('.736'))**2/delta
    f=1-c0-c2
    check(f>0 and c0/f<H and c2/f<D2,'near metric')
    speed=exp(H)*p('2.05')**D2/(1-D2)
    scalar=2*(1+H+D2)*(A*A/D2+N*N/H)
    check(speed<p('1.05') and scalar<3,'near speed and cubic')
    J=5*H*A+p('.607')*D2*(2*B+3*N)
    J3=H*(2*B+3*N)/3
    wave=wave_in+J+p('7.5')*D2*A
    check(wave<A and J3<B,'near comparison')
    return J,J3,dict(joint=joint,k1=c0/f,k2=c2/f,speed=speed,cubic=scalar,
                     J=J,J3=J3,near_wave=wave)


def far(A,B,N,H,D2,V,a,joint,H_far):
    w,c,beta=map(p,('.3501','2.001','8.01'))
    check(0<a<1 and w>p('.35')>A and beta*w**2<a,'far barrier')
    F=p('2.62')
    asym=w/root(1-beta*w**2/a)
    check(asym<F,'far amplitude')
    # d comparison below and above the split at x=10^9.
    R=p(10**9)
    f=F*(4*R/V)**a
    xt=joint+4*N*f*log(R)
    small=(1+2*f**2)**2*xt/(1-(1+2*f**2)*xt)
    check(f<p('5.25e-8') and small<H_far,'far inner metric')
    delta=p('5e-9')
    tiny=(joint+4*N*w*log(R))/R
    split=2*N*log(R)/root(R)
    check(log(R)>2 and tiny<delta and split<p('.00017'),'far tail split')
    check(4+4*w**2<p('4.5'),'metric numerator')
    bottom=1-(1+2*w**2)*delta
    large1=(joint+p('.00017'))/bottom
    large2=(p('.00017')+p('4.5')*delta)/bottom
    check(large1<H_far and large2<p('.001'),'far outer metric')
    H=hi(H,H_far)
    check(hi(c*w**2,D2)<p('.246') and hi(c*F**2,D2)<14,
          'combined metric')
    rate=H+14/(2*a*p(8)**(2*a))+p('.246')*log(8)
    check(exp(rate)<2 and 2*p(5)**p('.25')/p('.75')<4,'far speed')
    # Source before and after clipping.
    tau=p('.0005')
    kk,QQ,qq=H_far+p('.00001'),tau+B+p('.000001'),tau+N+p('.000001')
    check((H_far+c*tau**2)<kk and tau+B<QQ and tau+N<qq,
          'small source caps')
    xb=2*kk*QQ+hi(2*(1+kk)*qq**3,3*kk*qq)
    check(xb<3*B,'small source')
    R=p(2*10**6)
    sep=F*(4*R/V)**a*R
    check(sep<tau,'large source threshold')
    clip=2*c+hi(2*(1+c*w**2),3*c-2,2*c*root(c/2))
    check(clip<beta,'large source extrema')
    check(1+N/tau<218 and w+N/R<p('.351') and 1+B/(tau*R)<p('1.001'),
          'clipping domain')
    penalty=(H_far*(p('2.002')+3*218)
             +N*hi(6*(1+c*w**2)*p('.351')*218,3*c*w)+2*c*w*B)
    check(penalty<79 and 79/R<1-a,'clipping cost')
    return dict(F_coefficient=asym,inner_F=f,inner_metric=small,outer_delta=tiny,
                split=split,outer_k1=large1,outer_k2=large2,speed=exp(rate),
                source_small=xb,large_threshold=sep,source_large=clip,clipping=penalty)


def moving(A,N,H,D2,V,a,b,h,K,M,near_weight,H_far):
    check(h>0 and b>1 and b*h<1 and 3*h<2,'boundary speed')
    # Bernoulli concavity bounds (1+b*s)^(3h/2) by 1+(3h/2)*b*s.
    check(hi(1,3*h*b/2)<near_weight,'near moving factor')
    slope=h/2-(1-h)*a
    check(slope<0,'distant decay')
    far_weight=p('2.62')*b**(h*(a+p('.5')))*(V/4)**slope
    k=hi(H+D2*near_weight**2,H_far+p('2.001')*far_weight**2)
    m=N+hi(A*near_weight,far_weight)
    check(k<K and m<M,'moving region')
    return dict(far_weight=far_weight,xk=k,root_x_q=m)


def projection(K,M):
    D=K/2+K**2/4
    L=hi(K,2*(1+K)*M**2)
    Z=2*(1+K)*M
    R1=K/2+2*L/3+Z*root(D/3)
    R2=4*K/3
    CI=exp(2*K)
    CW=exp(3*K/2)*(L/root(6)+Z*root(4*D/27))
    check(2*CW<1,'Volterra coupling')
    # W <= w0 U + w1 I, P <= p0 U + p1 I.
    w0=1/(1-2*CW)
    w1=2*CI*w0
    p0=CW*w0
    p1=CI+CW*w1
    r=2*R1*w0**2+2*R2*w0*p0
    c=4*R1*w0*w1+2*R2*(w0*p1+w1*p0)
    q=2*R1*w1**2+2*R2*w1*p1
    check(r<1,'absorption')
    sigma=q+c**2/(4*(1-r))
    check(sigma<p('.721666026789'),'quadratic projection')
    return dict(D=D,L=L,N=Z,R1=R1,R2=R2,CI=CI,CW=CW,r=r,c=c,q=q,sigma=sigma)


def incident(T,A,B,N,D2,J,J3,V,a,K,b,h,periods,harmonic,mismatch):
    p1=(1+K)*A
    p3=B+K*N
    L=exp(periods*T)
    check(type(periods)==int and periods>0 and L<V and 3*h>a and 3*h>1 and
          (b/p('1.05')-1)*L>b-1,'pairing split')
    def distant(j):
        r=2*a-1-h*j
        check(r>0,'integrable tail')
        return (p('2.62')*(1+K)+(0 if j else p3))*root(b**(h*j)/r)*(V/4)**(-r/2)
    f0,f1=distant(0),distant(1)
    I=p1*root(b**h/(1-h))+p3/root(b*(5*h-1))+f1
    E=(periods*T*(2*harmonic/pi()+p('7.5')*D2*A+mismatch)
       +(J3+K*N)/(b*(3*h-1))+(J+K*A)/h)
    late=2*(p1*root(p('1.05')/L)+p3*L**(p('.5')-3*h)/root(b*(6*h-1))+f0)
    return dict(I=I,E=E,L=L,f0=f0,f1=f1,late_numerator=late)


def physics(T):
    check(p('1.7227262011139106749857559')<T<p('1.7227262011139106749857560'),'RT duration')
    trial=F('100.15346556405219474910905')
    drift=F('5.5e-14')
    mu=segment(trial-drift,trial+drift)
    gamma=T/log(mu)
    check(p('100.15')<mu<p('100.154') and p(F(43,115))<gamma<p('.374'),'spectral interval')
    eta=segment(1-F('1.12e-15'),1+F('1.12e-15'))
    check(eta<p('1.00000000000000232'),'normalization')
    return dict(mu=mu,gamma=gamma,eta=eta,T=T)


def price(T,gamma,eta,Y,K,M,a0,sigma,fees,initial):
    I,E=fees['I'],fees['E']
    alpha=a0*exp(-4*T)/3000
    late=fees['late_numerator']/root(2*alpha*(1-2*Y))
    direct=initial+2*(K*M**2+K**2/8)+sigma*I**2
    boot=(root(direct)+E)**2+late
    check(boot<Y,'energy bootstrap')
    coeff=1500*(1-exp(-2*boot))*exp(4*T)*(eta/p('.0003322'))**gamma
    return dict(alpha=alpha,late=late,direct=direct,energy=boot,coefficient=coeff)


CASES={
    'standard':('.0035','.00345','.1084','.0266','.00023','.011','.0272','.1141',
                '1.5','.54','.025','.009025',527440),
    'refined': ('.0032','.0016','.085','.0174','.00013','.0069','.018','.0905',
                '1.8','.55','.015','.006661',390186),
    'enhanced':('.00305','.0013','.079','.015','.00013','.006','.0154','.0842',
                '1.8','.55','.0138','.005898',345755)
}
LAUNCH={
    'standard':('.00284','.00253','.00031','.00018'),
    'refined': ('.00284','.00253','.00031','.00018'),
    'enhanced':('.002770','.002524','.000246','.000159')
}


def calculate(T,variant):
    spectral=physics(T)
    V,a,r=map(p,('2e17','.9999','1.5'))
    periods=14
    case=CASES[variant]
    A,B,N,H,D2,Y,K,M,b,h,H_far=map(p,case[:-2])
    wave_in,harmonic,mismatch,initial=map(p,LAUNCH[variant])
    check(initial<Y and Y<p('.5') and min(wave_in.lo,harmonic.lo,mismatch.lo)>0,'initial')
    check(K>0 and M>0 and D2>0 and B>0,'positive parameters')
    near_J,near_J3,near_data=near(A,B,N,H,D2,Y,wave_in)
    far_data=far(A,B,N,H,D2,V,a,near_data['joint'],H_far)
    moving_data=moving(A,N,H,D2,V,a,b,h,K,M,r,H_far)
    proj=projection(K,M)
    fees=incident(T,A,B,N,D2,near_J,near_J3,V,a,K,b,h,periods,harmonic,mismatch)
    out=dict(spectral=spectral,near=near_data,far=far_data,moving=moving_data,
             projection=proj,pairings=fees)
    if variant=='standard':
        check(fees['I']<p('.010562376755868') and fees['E']<p('.053928983021194'),
              'printed incidence bounds')
        for name,a0,sigma,target in [('legacy','.0028','.722',542130),
                                     ('tighter','.0028','.721666026789',542124),
                                     ('previous','.0034','.722',534000)]:
            out[name]=price(T,spectral['gamma'],spectral['eta'],Y,K,M,p(a0),p(sigma),fees,initial)
            check(out[name]['coefficient']<target,name+' coefficient')
    out['current']=price(T,spectral['gamma'],spectral['eta'],Y,K,M,p('.004'),
                         proj['sigma'],fees,initial)
    check(out['current']['energy']<p(case[-2]) and out['current']['coefficient']<case[-1],
          'energy or mass gate')
    return out
