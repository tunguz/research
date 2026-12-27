"""Rational scalar checks for the marginal sphere to final mass proof.

No solver, floating-point exp/log, or saved mass estimates enter this check.
All inputs in the paper's displayed table are rounded outwards.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'review/chain-audit/evidence.sha256'
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'
UNIT = 10**65
C = 3000
V = 2*10**17


def need(test, what):
    if not test:
        raise ValueError(what)


def down(x):
    return Q((x*UNIT)//1, UNIT)


def up(x):
    return -down(-x)


def printed(x, places):
    v = -(-x*10**places//1)
    return f'{v//10**places}.{v%10**places:0{places}d}'


def sqrt_hi(x):
    need(x >= 0, 'real root')
    return Q(1+isqrt(x*UNIT**2//1), UNIT)


def exp_pair(x):
    x = Q(x)
    if x < 0:
        a,b = exp_pair(-x)
        return down(1/b), up(1/a)
    if x > Q(1,8):
        a,b = exp_pair(x/2)
        return down(a*a), up(b*b)
    # Include 40 terms, then dominate orders 40 and up by twice term 40.
    a,b = 0,2
    for j in range(40,0,-1):
        a,b = 1+x*a/j, 1+x*b/j
    return down(a), up(b)


def ex(x):
    return exp_pair(x)[1]


def small_log(y):
    need(1 <= y <= 2, 'log reduction')
    u = Q(y-1, y+1)
    # log y = 2 atanh u. The final remainder has nonnegative terms.
    v = u*u
    q = Q(0)
    for j in range(69,-1,-1):
        q = Q(2,2*j+1)+v*q
    return down(u*q),up(u*q+2*u**141/(141*(1-v)))


def log_pair(x):
    x = Q(x)
    need(x>0,'positive log argument')
    k = x.numerator.bit_length()-x.denominator.bit_length()
    k -= int(x < Q(2)**k)
    a,b = small_log(x/Q(2)**k)
    c,d = small_log(2)
    return a+min(k*c,k*d),b+max(k*c,k*d)


def power(x, y):
    a,b = log_pair(x)
    return ex(max(y*a,y*b))


def pi_lower():
    def partial(n,k):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))
    return 16*partial(5,26)-4*partial(239,9)


def read_inputs():
    data = (ROOT/MANIFEST).read_bytes()
    need(sha256(data).hexdigest()==PIN, 'evidence manifest')
    pins = {name: digest for digest,name in (z.split(maxsplit=1) for z in data.decode().splitlines())}
    def read(name):
        name = 'review/'+name+'.json'
        buf = (ROOT/name).read_bytes()
        need(sha256(buf).hexdigest()==pins[name], name)
        return json.loads(buf, parse_float=Q)
    rt = read('rt-independent/geometry/certificate')
    spec = read('spectral-independent/certificate')
    eta = read('retention-independent/certificate')['section']['eta_error']
    face = read('escape-independent/boundary/edge')['face']
    need(face['proposal']=='97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8',
         'periodic trial identity')
    need(0 <= Q(eta) < Q('1.12e-15') and face['steps_per_half']==32768
         and face['band']==4600, 'overlap and edge mesh')
    p = Q(22,7)
    need(16*sum(Q((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(5))
         -4*(Q(1,239)-Q(1,3*239**3))<p, 'upper pi')
    chord = (4600*p/(2*32768))**2/2
    for key in ('Q','q','k','a'):
        cost = Q(face['strip']['costs'][key])
        grid = Q(face['grid_errors'][key])
        tail = 2*cost*ex(-Q(4601,80))/(1-ex(-Q(1,80)))
        need(cost>=0 and grid>=0 and 0<chord<1 and 0<=tail and
             (grid+tail)/(1-chord)+tail<Q('2e-14'), 'face interpolation '+key)
    need(Q(face['critical']['q'])+Q('8.5e-8')<Q('.340') and
         Q(face['critical']['Q'])+Q('1.7e-7')<Q('.202'), 'edge caps')
    lo,hi = map(Q,face['padded']['k'])
    need(Q('.26958')<lo<=hi<Q('.50332'), 'edge lapse')
    strips = [[0,470,0,202],[470,490,124,178],[490,500,150,169],[500,510,165,162],
              [510,520,180,155],[520,525,197,144],[525,530,208,137],[530,536,221,128]]
    need(strips == face['thresholds'], 'common contact rows')
    for (hits,l,h),(left,right,a,b) in zip(face['padded']['rows'],strips,strict=True):
        if hits:
            need(Q(l)>=Q(a,1000) and Q(h)<=Q(b,1000), 'prelaunch strip')
        else:
            need(hi<Q(left,1000) or lo>Q(right,1000), 'unreached strip')
    T0,T = map(Q,rt['T'])
    nu = Q(rt['nu'][0])
    m0,m1 = map(Q,spec['dominant']['mu'])
    need(Q('100.15')<m0<=m1<Q('100.154') and 1<T0<=T<2, 'scale and multiplier')
    need((1+Q(eta))*Q('3.11e-90')*m1**43 < Q('.0003322'), 'at least 44 turns')
    need(Q(spec['T'][0])<=T0<=T<=Q(spec['T'][1]),'period compatibility')
    glo = T0/log_pair(m1)[1]
    ghi = T/log_pair(m0)[0]
    need(Q(43,115)<glo<=ghi<Q('.37396071601257412325'), 'exponent for both powers')
    need(Q('1.7227262011139106749857559')<T0<=T<Q('1.7227262011139106749857560'),'period')
    return Q('1.7227262011139106749857559'),Q('1.7227262011139106749857560'),nu


def prelaunch(t0,t,nu):
    pi = pi_lower()
    travel = 12*(2*pi*nu-Q('1.1e-6')*t)
    target = log_pair((ex(1)-1)/(exp_pair(Q('6e-6'))[0]-1))[1]
    onward = log_pair(C*V)[1]-1-Q(4,3)*log_pair(1-Q('1.23')*ex(Q('-.75')))[0]
    need(travel>Q('12.6900')>target and 12*t+onward<Q('68.677')<40*t0, 'travel time')
    # check_periodic.py establishes the cut and harmonic inequalities
    # directly. Use their displayed upper bounds here.
    q,k,a = map(Q,('.003','.00032','.00055'))
    need(2*q*q<k and q+3*k*q+2*(1+k)*q**3<Q('.0031'), 'harmonic data')
    error = Q('.000298')+Q('3.7e-8')+Q('.0078')*a/((1-k)*(1-a))
    d = 1-k*ex(8)/C-2*q*q
    need(ex(8)<C and error<Q('.00031') and d>0 and
         q*q-log_pair(d)[0]/2<Q('.00018'), 'launch')
    print('travel <',printed(12*t+onward,9),'incident error <=',printed(error,12))


A,B,N,H,D,K,M,Y = map(Q,'.0035 .00345 .1084 .0266 .00023 .0272 .1141 .011'.split())
h,b,a,w,c = map(Q,'.54 1.5 .9999 .3501 2.001'.split())
J = 5*H*A+Q('.607')*D*(2*B+3*N)
J3 = H*(2*B+3*N)/3


def barriers():
    need(sqrt_hi(Y)+B<N and 2*(sqrt_hi(Y)+B)**2<Q('.0235'), 'joint bound')
    need(2*ex(-1)<Q('.736') and ex(Q(-1,2))<Q('.607'), 'log maxima')
    f = Q('.0235')+Q('.0023')
    g = 2*A**2+(2*N*A*Q('.736'))**2/Q('.0023')
    need(1-f-g>0 and f<H*(1-f-g) and g<D*(1-f-g), 'near lapse')
    need(ex(H)*power(Q('2.05'),D)<Q('1.05')*(1-D) and
         2*(1+H+D)*(N**2/H+A**2/D)<3, 'near clock and cancellation')
    need(Q('.00284')+J+Q('7.5')*D*A<A and J3<B, 'near strictness')
    beta = Q('8.01')
    need(beta*w*w<a<1 and w*w<Q('2.62')**2*(1-beta*w*w/a) and
         w>Q('.35')>A, 'far denominator')
    radius = 10**9
    small = Q('2.62')*power(Q(4*radius,V),a)
    log = log_pair(radius)[1]
    cap = Q('.0235')+4*N*small*log
    need(small<Q('5.25e-8') and (1+2*small**2)**2*cap <
         Q('.025')*(1-(1+2*small**2)*cap), 'far inner region')
    pad = Q('5e-9')
    need(ex(2)<radius and (Q('.0235')+4*N*w*log)/radius<pad and
         2*N*log<Q('.00017')*isqrt(radius), 'far outer logarithm')
    # Check the printed .00066 directly without a rounded denominator.
    need(log**2 < Q('.00066')**2*radius, 'log endpoint')
    den = 1-(1+2*w*w)*pad
    need(den>0 and Q('.02367')<Q('.025')*den and
         Q('.00017')+Q('4.5')*pad<(c-2)*den, 'far outer region')
    need(4+4*w*w<Q('4.5') and Q('.025')<H and c*w*w<Q('.246') and c*Q('2.62')**2<14
         and D<Q('.246') and 2*a<2, 'combined speed')
    need(H+14*power(8,-2*a)/(2*a)+Q('.246')*log_pair(8)[1]<log_pair(2)[0]
         and 2*power(5,Q(1,4))<3, 'combined clock')
    tiny = Q('.0005')
    k = Q('.02501')
    need(Q('.025')+c*tiny**2<k and
         2*k*(B+tiny)+max(2*Q('1.026')*(N+tiny)**3,3*k*(N+tiny))<3*B, 'small source')
    radius = 2*10**6
    need(radius*Q('2.62')*power(Q(4*radius,V),a)<tiny and
         2*c+max(3*c-2,2*(1+c*w*w),2*c*sqrt_hi(c/2))<beta,'far cubic')
    need(1+N/tiny<218 and w+N/radius<Q('.351') and
         1+B/(tiny*radius)<Q('1.001'), 'clipping path')
    clip = Q('.025')*(Q('2.002')+3*218)+N*max(6*(1+c*w*w)*Q('.351')*218,3*c*w)+2*c*w*B
    need(clip<79<(1-a)*radius, 'clipping cost')
    far = Q('2.62')*power(b,h*(a+Q(1,2)))*power(V//4,h/2-(1-h)*a)
    need(h*b<1 and 3*h<2 and H+D*b*b<K and b*A+N<M and
         far<Q('.00245') and Q('.025')+c*far**2<K and far+N<M, 'moving region')


def schur():
    z = K/2+K*K/4
    l,n = max(K,2*(1+K)*M**2),2*(1+K)*M
    r1,r2 = K/2+2*l/3+n*sqrt_hi(z/3),4*K/3
    ci,cw = ex(2*K), ex(3*K/2)*(l*sqrt_hi(Q(1,6))+n*sqrt_hi(4*z/27))
    need(2*cw<1, 'coupled norms')
    # Coefficients of U,I in W*, and then in P*.
    pair = (1/(1-2*cw), 2*ci/(1-2*cw))
    other = (cw*pair[0], ci+cw*pair[1])
    def term(i,j):
        return 2*pair[i]*(r1*pair[j]+r2*other[j])
    r,cross,q = term(0,0),term(0,1)+term(1,0),term(1,1)
    need(r<1,'absorption')
    bound = q+cross**2/(4*(1-r))
    need(bound<Q('.721666026789')<Q('.722'), 'Schur bound')
    rp,cp,qp = (Q(printed(v,15)) for v in (r,cross,q))
    need(rp<1 and qp+cp**2/(4*(1-rp))<Q('.721666026789'), 'printed quadratic form')
    print('r, c, q, Schur <=', *(printed(x,15) for x in (r,cross,q,bound)))


def incident(t0,t,alpha0):
    pi = pi_lower()
    L = exp_pair(14*t0)[0]
    need(1<L and ex(14*t)<V and 1+b*(L/Q('1.05')-1)>L and
         3*h>a and h<1 and 5*h>1 and 6*h>1, 'integrals')
    p1,p3 = (1+K)*A,B+K*N
    def remote(i):
        decay = 2*a-1-h*i
        need(decay>0, 'remote integrability')
        scale = Q('2.62')*(1+K)+(0 if i else p3)
        return scale*sqrt_hi(power(b,h*i)*power(V//4,-decay)/decay)
    I = p1*sqrt_hi(power(b,h)/(1-h))+p3*sqrt_hi(1/(b*(5*h-1)))+remote(1)
    E = 14*t*(2*Q('.00253')/pi+Q('7.5')*D*A+Q('.00031'))+(J3+K*N)/(b*(3*h-1))+(J+K*A)/h
    alpha = alpha0/(C*ex(4*t))
    late = 2*sqrt_hi(1/(2*alpha*(1-2*Y)))*(p1*sqrt_hi(Q('1.05')/L)+
            p3*sqrt_hi(power(L,1-6*h)/(b*(6*h-1)))+remote(0))
    return I,E,late


def mass_check(t0,t,alpha0,sigma,goal):
    raw = incident(t0,t,alpha0)
    # The values recombined here are exactly the printed upward bounds.
    I,E,late = [Q(printed(z,15)) for z in raw]
    d0 = Q('.00018')+2*(K*M*M+K*K/8)+sigma*I**2
    energy = (sqrt_hi(d0)+E)**2+late
    ytop = Q(printed(energy,15))
    need(ytop<Y, 'strict energy improvement')
    mult = ex(4*t)*power((1+Q('2.32e-15'))/Q('.0003322'),Q('.37396071601257412325'))
    price = 1500*(1-1/ex(2*ytop))*mult
    need(Q(printed(price,9))<goal, 'printed final mass comparison')
    print('alpha factor, sigma =',printed(alpha0,4),printed(sigma,12))
    print('I, E, late, Y <=', *(printed(z,15) for z in (I,E,late,ytop)))
    print('mass coefficient <=',printed(price,9),'<',goal)
    return (I,E,late,ytop,price)


def run():
    t0,t,nu = read_inputs()
    prelaunch(t0,t,nu)
    barriers()
    schur()
    for factor,sigma,goal,late,y,upper in (
        ('.0028','.722',542130,'.001552550146909','.009278189908300','542129.567633867'),
        ('.0028','.721666026789',542124,'.001552550146909','.009278093491705','542123.986069068'),
        ('.0034','.722',534000,'.001408916300719','.009134556062110','533813.398565597')):
        result = mass_check(t0,t,Q(factor),Q(sigma),goal)
        caps = map(Q,('.010562376755868','.053928983021194',late,y,upper))
        need(all(x<=limit for x,limit in zip(result,caps,strict=True)), 'paper table')
    print('PASS conditional on the stated field and crossing enclosures.')


if __name__ == '__main__':
    run()
