"""Bounds on the true turn, linear gauge subtractions and compact collar."""
import json
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
import sys

from coefficients import rt,ROOT,check,ceil
from fixed import Box,A,SQ2,from_grid
sys.path.insert(0,str(ROOT/'review/trial-reconstruction'))
from calculus import Model,scalar,S


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def value(f,side):
    p=f.at(side)
    return from_grid(p.a[0]-p.e[0],p.a[0]+p.e[0],S)


def read_trial(path):
    cert=json.loads((path/'certificate.json').read_bytes())
    check(cert['result']=='PASS_CHART_GIVEN_RT' and cert['chart_denominator']==S,'trial status')
    for p in ('rays/certificate.json','packets/certificate.json','chart.json'):
        check(digest(path/p)==cert['evidence_sha256'][p],'trial data')
    rays=json.loads((path/'rays/certificate.json').read_bytes())
    pk=json.loads((path/'packets/certificate.json').read_bytes())
    check(rays['reference']==rt.PIN and S==1<<rays['export'],'ray grid')
    check(digest(path/'rays/rays.json')==rays['sha256'],'ray field digest')
    check(digest(path/'packets/data.json')==pk['data_sha256'],'mode digest')
    data=json.loads((path/'rays/rays.json').read_bytes())
    mode=json.loads((path/'packets/data.json').read_bytes())
    chart=json.loads((path/'chart.json').read_bytes())
    nu,ph,T,rho=[from_grid(m-e,m+e,S) for m,e in [data[key] for key in ('nu','phi','T','rho')]]
    h=from_grid(*rt.log_one_plus(rt.ONE),rt.Q)/nu
    q2,q4=Model(*data['q2']),Model(*data['q4'])
    x=Model([S//2,S//2])
    iv=(scalar(*data['nu'])*(1+x)).inv()
    H=iv*q2
    s=(-H.primitive()).exp_integral(0)
    Y=(1-x)*s
    J=s+Y*H
    v=J.inv()
    n=-q4*iv*v*scalar(isqrt(S*S//2),1)
    w=2*n-Y*n.dx()*v
    fr=-w.dx()*v
    frr=-fr.dx()*v
    b0=1/from_grid(*chart['scalars']['gc'],S)
    r0,r1=value(J,0),value(J,1)
    p0,p1=value(fr,1),value(frr,1)
    a0,a1=b0*p0,b0*p1-2*p0
    coef=mode['W']
    d=mode['denominator']
    direction=Box(F(sum((-1)**j*t for j,t in enumerate(coef)),d))
    slope=Box(F(-2*sum((-1)**j*j*j*t for j,t in enumerate(coef)),d))
    alpha=direction/a0
    beta=(slope-alpha*a1)/(2*p0)
    check(abs(alpha)<F('.028') and abs(beta)<F('.014') and abs(beta-alpha)<F('.015'),
          'gauge subtractions')
    check(r0.l>A*F('3.03786') and nu.l>A*F('.16'),'turn origin')
    tau=from_grid(*chart['scalars']['tau'],S)
    check(A*F('.513137')<tau.l<=tau.u<A*F('.513141'),'ray crossing')
    # Extend the ray clock by 0.3 optical time.
    delta=rho*(1-(-nu*F('.3')).exp())/3
    check(tau.l+delta.l>A*F('.516') and T.u+A*F('.3')*F('.37')<A*F('1.845')
          and Box('1.845').exp().u<8*A,'extended clock')
    magnitudes=F(sum(map(abs,coef)),d),F(2*sum(j*j*abs(t) for j,t in enumerate(coef)),d)
    jets=dict(J0=r0,J1=r1,axis_fy=p0,axis_fyy=p1,axis_a=a0,axis_ay=a1,
              alpha=alpha,beta=beta,difference=beta-alpha,tau=tau,
              cone_w=value(w,0),cone_fy=value(fr,0),cone_n=value(n,0),duration_increase=delta)
    return (nu,ph,T,r1,h),jets,magnitudes


def parameter_bounds(n,g,b,bp,w,d,e,m,t):
    # Upper prices given n,G,|b-r|,b',f,f',f'',S, and upper radius t.
    bpp=2*n*n*g+2*m
    a=b*d+(2*bp+1)*w+2*t*n**3*g+3*bp*n
    ap=(b*e+(3*bp+2)*d+2*bpp*w+2*n**3*g+6*n*n*(w+2*n)*g
        +4*t*t*n**5*g+3*bpp*n+3*m*(w+2*n))
    z=F('1.45')+F('.028')*a+F('.014')*(w+t*d)
    zp=89+F('.028')*ap+F('.014')*(2*d+t*e)
    return z,zp


def taper(fields,jets,magnitudes,edge):
    weighted=[]
    for field in (2,4):
        powers=[F(5,4)**j for j in range(1350)]
        den=4**1349
        weights=[(w*den).__floor__() for w in powers]
        mass=sum(F(65,64)**m*sum((abs(a)+abs(b))*w for (a,b),w in zip(row,weights,strict=True))
                 for m,row in fields[field].items())/(rt.D*den)+rt.EPS
        check(mass<6,'collar analytic bound')
        weighted.append(ceil(A*mass))
    # Complex optical x disks around points of the extended collar.
    u,v=jets['cone_w'],jets['cone_fy']
    q,Q,k=[Box(*edge['edge'][i]) for i in (1,0,2)]
    check((u-Q).lower()==0 and (q-jets['cone_n']).lower()==0,'two edge formulas')
    d=F('2e-4')
    arg=d/(1-d)
    check(abs(Box(arg/F('.32')).exp())<F(65,64) and 1+2*arg<F(41,40),'analytic weights')
    h=6/(F('.16')*(1-d))
    sk=abs(Box(d*h).exp())
    j=sk*(1+(1+d)*h)
    check(j<50 and F(jets['J0'].l,A)-50*F('1.001e-6')/(d-F('1.001e-6'))>2
          and F(jets['J0'].l,A)-50*F('1e-12')/(d-F('1e-12'))>3,'complex chart')
    check(6/(F('1.4')*F('.16')*(1-d)*2)<20,'complex n')
    c=F('1e-50')
    r=1+2*c
    M=10**34
    check(20*(4*(5*10**6)**2+r*(5*10**6)**3)<M,'physical second derivative')
    incr=2*c*abs(v)+2*c*c*M
    w=abs(u)+incr
    der=abs(v)+2*c*M
    check(w<F('.184') and der<F('.66'),'collar wave')
    check(abs(Box(4*c*r*49).exp())*F('1.65')<2,'collar G')
    fac=abs((192*Box(8*c).sqrt()).exp())
    check(magnitudes[0]*fac<F('1.45') and magnitudes[1]*fac<89,'trial growth')
    core=parameter_bounds(F('3.84'),F('1.65'),1,F('1.6'),13,445,18000,F('5.19'),1)
    Smax=F(4*49,3)
    ext=parameter_bounds(7,2,2,r*Smax,w,der,M,Smax,r)
    check(max(core[0],ext[0])<10**4 and max(core[1],ext[1])<10**36,'full gauge wave')
    delta,delta1=F('4e-86'),F('4e-54')
    cancel=abs(7*u/2+v)
    check(cancel<F('.01821'),'collar cancellation')
    # r^4 >= r^(7/2).
    L=r**4*(cancel+F(7,2)*(incr+delta)+2*c*abs(v)+r*(2*c*M+delta1))
    B=2*c*L+delta
    f=F('.184')
    check(L<F('.019') and B<F('.04')*c and abs(u)+B<f and delta<L*c/(1+c),'join')
    dec=F(Box(10).exp().l,A)
    div=2*L/5+f/(dec-1)
    slope=F(5,2)*f+L+8*r*B/c+8*f/dec
    check(div<F('.0077') and slope<F('.77'),'exterior entry')
    shift=2*(F('3.84')+delta/4)*delta
    kplus=(1+k)*Box(shift).exp()-1
    b=2*u/3
    a=q+b
    tail=delta/2+2*B/3+abs(b)*abs(Box(-6).exp())
    cp=abs(a)+tail
    mass=kplus/(2*(1+kplus))+((a*a-4*a*b/5+b*b/4).sqrt()+tail)**2
    duration=Box('3.02')*Box(F('3.02')*F('.1522')).exp()/F('.755')
    check(tail<F('.00031') and cp<F('.035') and abs(mass)<F('.1522')
          and abs(duration)<F('6.34'),'mass, tail and duration')
    prices=dict(cancellation=cancel,derivative=L,slope=slope,divided_difference=div,
                tail=tail,scalar=cp,mass=abs(mass),duration=abs(duration))
    return dict(weighted=weighted,jets={k:x.pair() for k,x in jets.items()},
                core=[ceil(t*A) for t in core],collar=[ceil(t*A) for t in ext],
                upper={k:ceil(x*A) for k,x in prices.items()})
