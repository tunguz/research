"""Independent rational estimate for escape and mass, starting from the face and residual prices."""
from math import isqrt
import json,argparse
from joins import S,A,E,HERE,Q,get,ceil,floor,exp,log,bounds,need,up

def sqrt(x):
    # Upward, including one unit even for perfect squares.
    need(x>=0,'square root')
    return Q(isqrt((x*10**80)//1)+1,10**40)

def positive_exp(x):
    if x<0:return ceil(1/exp_lo(-x))
    if x>12:return ceil(positive_exp(x/2)**2)
    return exp(x)[1]

def exp_lo(x):
    if x>12:return floor(exp_lo(x/2)**2)
    return exp(x)[0]

def power(x,y):
    need(x>1,'power base')
    return positive_exp(y*log(x)[int(y>=0)])

def price():
    T0,T=bounds(get(S)['T'])
    nu=bounds(get(A)['geometry']['nu'])[0]
    # Machin identity, odd-degree truncation with negative last term.
    pi=16*sum(Q((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(10))-Q(4,239)
    C=3000
    V=2*10**17
    need(12*(2*pi*nu-Q('1.1e-6')*T)>log((exp(1)[1]-1)/(exp(Q('6e-6'))[0]-1))[1],'twelve turns')
    # Pay excess travel all the way to infinity beyond x=1.
    arrival=12*T+log(C*V)[1]-1+Q(4,3)*log(1/(1-Q('1.23')/exp(Q('.75'))[0]))[1]
    need(arrival<40*T0,'arrival')
    trial=get(E,'exterior/certificate')['spectral']
    g,gp,rest,q,k,a=map(Q,trial['face'])
    w,z,p=map(Q,trial['errors'])
    kt=ceil((1+k)*exp(p)[1]-1)
    at=ceil(a/(1-Q('1.1')*p))
    edge=Q('.003')
    need(2*edge**2<kt<Q('.00032') and at<Q('.00055') and q+z<edge,'outward flow')
    # Keep the coarse forcing bound even though the independent launch allows a sharper one.
    need(edge+3*kt*edge+2*(1+kt)*edge**3<Q('.0031'),'forcing')
    charge=w+rest+(Q('.0031')+gp)*at/((1-kt)*(1-at))
    d=1-kt*exp(8)[1]/C-2*edge**2
    Y0=edge**2+log(1/d)[1]/2
    need(exp(8)[1]<C and charge<Q('.00031') and g<Q('.00253') and g+charge<Q('.00288')
         and Y0<Q('.00018'),'launch')
    A1,B,N,H,D,K,M,Y=map(Q,'.0035 .00345 .1084 .0266 .00023 .0272 .1141 .011'.split())
    b,h,alpha=Q('1.5'),Q('.54'),Q('.9999')
    # Check price for the moving boundary in both radial ranges.
    near_metric=H+D*b*b
    far_field=Q('2.62')*power(b,h*(alpha+Q('.5')))*power(V//4,h/2-(1-h)*alpha)
    need(b*h<1 and 3*h<2 and near_metric<K and b*A1+N<M
         and Q('.025')+Q('2.001')*far_field**2<K and far_field+N<M,'moving caps')
    # Upper-triangular energy comparison. Bound its quadratic form directly by U^2+.722 I^2.
    Z=K/2+K*K/4
    L=max(K,2*(1+K)*M*M)
    m=2*(1+K)*M
    c=exp(2*K)[1]
    d=exp(3*K/2)[1]*(L*sqrt(Q(1,6))+m*sqrt(4*Z/27))
    need(0<2*d<1,'response')
    A2=K/2+2*L/3+m*sqrt(Z/3)
    B2=4*K/3
    def response(u,i):
        w=(u+2*c*i)/(1-2*d)
        return 2*w*(A2*w+B2*(c*i+d*w))
    uu=response(1,0)
    ii=response(0,1)
    half=(response(1,1)-uu-ii)/2
    schur=Q('.722')
    need(uu<1 and ii<schur and (1-uu)*(schur-ii)>half*half,'Schur')
    # Positive coefficients allow majorizing each tail separately.
    rmin=Q('.0028')/(C*exp(4*T)[1])
    cutoff=exp_lo(14*T0)
    need(3*h>alpha and b*(cutoff/Q('1.05')-1)+1>cutoff and positive_exp(14*T)<V,'harmonic range')
    j=5*H*A1+Q('.607')*D*(2*B+3*N)
    j3=H*(2*B+3*N)/3
    need(g+charge+j+Q('7.5')*D*A1<A1 and j3<B,'near bootstrap')
    p1,p3=(1+K)*A1,B+K*N
    def tail(i):
        z=2*alpha-1-h*i
        need(z>0,'integral')
        f=Q('2.62')*(1+K)+(p3 if not i else 0)
        return f*sqrt(power(b,h*i)*power(V//4,-z)/z)
    I=p1*sqrt(power(b,h)/(1-h))+p3*sqrt(1/(b*(5*h-1)))+tail(1)
    late=2*sqrt(1/(2*rmin*(1-2*Y)))*(p1*sqrt(Q('1.05')/cutoff)
                +p3*sqrt(power(cutoff,1-6*h)/(b*(6*h-1)))+tail(0))
    early=14*T*(2*Q('.00253')/pi+Q('7.5')*D*A1+Q('.00031'))+(j3+K*N)/(b*(3*h-1))+(j+K*A1)/h
    cost=Q('.00018')+2*(K*M**2+K**2/8)+schur*I*I
    top=(sqrt(cost)+early)**2+late
    need(top<Q('.009279')<Y,'strict improvement')
    scale=log((1+Q('2.32e-15'))/Q('.0003322'))[1]*Q('.37396071601257412325')
    mass=1500*(1-1/exp(2*top)[1])*exp(4*T+scale)[1]
    need(mass<559000,'paper mass ceiling')
    return {name:up(x,17)for name,x in zip(
        ['travel','charge','initial_energy','response_price','weighted_norm','late','early','cylinder','mass_upper'],
        [arrival,charge,Y0,schur,I,late,early,top,mass],strict=True)}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    out=price()
    if cli.parse_args().write:(HERE/'cylinder.json').write_text(json.dumps(out,indent=2)+'\n')
    need(get(HERE,'cylinder')==out,'cylinder changed')
    print('PASS_RATIONAL_CYLINDER',out)
