"""Exact compact checks for the Stage 4 continuum/induction supplement.

Python 3.9+, standard library. No saved induction or arithmetic results
enter these calculations. Inputs are the earlier interval enclosures.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'review/chain-audit/evidence.sha256'
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def cardinal_cell(cell, cells):
    # x=(4*xi+4) ranges from 0 to 8. Write the jth cardinal as a
    # homogeneous polynomial in (1-u,u) on this cell, at degree 8.
    # The returned integers INCLUDE binomial factors. This lets us
    # elevate degree by multiplying by ((1-u)+u)^(n-8).
    scale = cells // 8
    rows = []
    for j in range(9):
        a = [(-1)**j * comb(8, j)]
        for i in range(9):
            if i != j:
                left = cell - scale*i
                a = [left*x + (left+1)*y for x, y in zip(a+[0], [0]+a)]
        rows.append(a)
    return rows, factorial(8)*scale**8


def phase_caps():
    leb = Q(0)
    for cell in range(128):
        rows, d = cardinal_cell(cell, 128)
        for k, col in enumerate(zip(*rows)):
            leb = max(leb, Q(sum(map(abs, col)), d*comb(8,k)))
    # Compute each Bernstein bound directly on the final grid.
    # xi = ((cell-32)*(1-u) + (cell-31)*u) / 32.
    caps = [0]*66
    for cell in range(64):
        rows, d = cardinal_cell(cell, 64)
        for n in range(66):
            elev = [comb(max(n-8,0), k) for k in range(max(n-8,0)+1)]
            deg = max(n, 8)
            naive = [sum((j-4)**n*x for j,x in enumerate(col))
                     for col in zip(*rows)]
            coefficients = [0]*(deg+1)
            for j, val in enumerate(naive):
                for k, a in enumerate(elev):
                    coefficients[j+k] += val*a*8**n
            for k in range(deg+1):
                value = sum(comb(n, i)*(cell-32)**(n-i)*(cell-31)**i
                            *comb(deg-n, k-i)
                            for i in range(max(0,k+n-deg), min(n,k)+1))
                num = abs(value*d-coefficients[k]) << 64
                den = d*32**n*comb(deg,k)
                caps[n] = max(caps[n], (num+den-1)//den)
    check(10 < leb < Q('10.976') and not any(caps[:9])
          and Q(max(caps), 2**64) < Q('.588'), 'phase interpolation')
    return leb, caps


def exp_above(x):
    # Positive Taylor terms through order 60, geometric majorant for
    # the tail. Keep denominators small for nested exponential calls.
    x = Q(x)
    check(0 <= x < 6, 'exponential domain')
    value = 1/(1-x/62)
    for k in range(61,0,-1):
        value = 1 + x*value/k
    return Q(-(-value*10**60//1), 10**60)


def ceiling(x, places):
    return f'{-(-x*10**places//1)}e-{places}'


def evidence(leb):
    raw = (ROOT/MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == PIN, 'manifest')
    pins = {path:digest for digest,path in
            (line.split(maxsplit=1) for line in raw.decode().splitlines())}

    def read(name):
        path = 'review/' + name + '.json'
        b = (ROOT/path).read_bytes()
        check(sha256(b).hexdigest() == pins[path], path)
        return json.loads(b, parse_float=Q)

    def cap(data, pairs):
        for key,bound in pairs.items():
            check(0 <= Q(data[key]) < Q(str(bound)), f'input {key} < {bound}')

    spec = read('spectral-independent/certificate')
    sec = read('retention-independent/certificate')
    a = 'escape-independent/'
    rec = read(a+'flow/receipt')
    check(list(map(Q, rec['cardinal'])) == [leb,255], 'cardinal bounds')
    weight = [Q(x,10000) for x in read(a+'weight')]
    check(len(weight)==129 and min(weight)>Q(1,41) and max(weight)<Q('.53')
          and max(abs(x-y)*128 for x,y in zip(weight,weight[1:]))==Q('9.408'), 'weight')
    field,edge = (read(a+'boundary/'+k) for k in ('field','edge'))
    base,small = (read(a+'flow/'+k) for k in ('base','small'))
    profiles,turn = (read(a+'window/'+k) for k in ('profiles','transfer'))
    check(field['rt']==edge['rt']==sec['rt'] and
          edge['mode']==profiles['hashes']['mode']==sec['mode'] and
          profiles['hashes']['weight']==pins['review/'+a+'weight.json'] and
          profiles['flow']==pins['review/'+a+'flow/base.json'] and
          turn['profiles']==pins['review/'+a+'window/profiles.json'], 'input chain')
    check(Q(edge['T'][1])<Q('1.723') and
          Q('.513')<Q(profiles['time'][0])<=Q(profiles['time'][1])<Q('.513141'),
          'clock')
    cap(field['bounds'], dict(f=13,fy=445,fyy=18000,fyyy=1210000,n='3.84',G='1.65',
                              by='1.6',S='5.19',fs=168,slope=134))
    cap(profiles['bounds'], dict(W='3.0824',Wy='29.4',Q='.192',Qy=6,A=132,C=77,
                                 embedding=105,foot='.817',residual='2.35e-13',
                                 terminal=1410,base='2e-39'))
    cap(base['domain'],{2:13,3:30,4:7,14:170})
    cap(base['peaks'],{0:'1e-17',1:'1e-17',4:'34.75',5:'34.75',6:198,7:198})
    check(Q(base['domain'][1])>Q('.21') and Q(base['guard'])>Q('1.09e-9')
          and Q(small['radius'])==Q('3.63e-14') and Q(small['d'])==0
          and Q(small['domain'][0])<Q(small['guard']), 'tube data')
    cap(small['peaks'],{4:'4.8e-8',5:'4.8e-8'})
    cap(turn,{'price':'52.732'})
    check(Q(turn['clock'][0])>Q('3.30') and Q(turn['E'][0])>Q('.29')
          and max(map(abs,map(Q,turn['lambda_interval'])))<1, 'clock quotient')
    cap(turn['peaks'],{0:'.57',1:2,2:20,6:'2.1',8:20,12:5,13:'1.2',14:26,
                       15:5,16:24,17:100,18:100,19:60,20:250})
    v = spec['dominant']
    cap(v,dict(tangent='1.85e-17',mu_error='5.5e-14',sharper_remainder=3800,
               overlap_error='1.12e-15'))
    cap(spec['circle'],{'inner_power_prefactor':136000000})
    cap(spec['forward'],{'operator_norm':2010})
    cap(sec['section'],{'eta_error':'1.12e-15'})
    low,high = map(Q,v['mu'])
    trial = Q(v['trial'])
    check(trial==Q('100.15346556405219474910905') and
          Q('100.15')<low<high<Q('100.16') and
          max(trial-low,high-trial)<Q('5.5e-14'), 'multiplier')
    r0,r1 = map(Q,spec['gauge'])
    ca,cb = (list(map(Q,sec['section']['jets'][k])) for k in ('ca','cb'))
    check(Q('2.87')<r0<r1<Q('2.88') and Q('2.88')/low<Q('.0288')
          and max(abs(x-y) for x in ca for y in cb)<Q('.015')
          and max(map(abs,cb))<Q('.014'), 'gauge')
    return low,high


def add(*args):
    return tuple(sum(a) for a in zip(*args))


def prod(*terms):
    # Value, norm of differential, norm of full second differential.
    x,y,z = 1,0,0
    for a in terms:
        p,q,r = a if isinstance(a,tuple) else (a,0,0)
        x,y,z = x*p, y*p+x*q, z*p+2*y*q+x*r
    return x,y,z


def ray_bounds():
    unit = (1,1,1)
    L = prod(Q('1.01'),unit)
    U = prod((30,Q('.21')**-2,0),(1,2,4))
    N = (13, *prod(Q(1,2),unit,unit,U,(1,2,8))[1:])
    _,x,y = prod(L,L,N,N)
    g = prod(7,(1,x,x*x+y))
    P = prod(g,N,N)
    J = (170,*prod(Q(2,3),unit,unit,unit,(1,3,15),P)[1:])
    d = prod(L,J)
    F = prod(N,add(prod(2,L,P),prod(3,d)))
    d_y = prod(2,L,add(P,J))
    F_y = prod(L,add(prod(add(U,prod(2,N)),add(prod(6,P),prod(3,J))),
                     prod(N,add(prod(8,P),prod(4,L,L,N,N,P),prod(6,J)))))
    log_src = prod(L,d)
    mom_src = prod(L,L,L,F)
    hessian = max(log_src[2],mom_src[2])
    z = 152*prod(L,d_y)[1]
    m = 10**14+152*prod(L,L,L,F_y)[1]+2*(1200*mom_src[1]*152+mom_src[0]*z)
    time = max(z+152*log_src[1],m+152*(1+mom_src[1]))
    check(hessian<10**16 and z<152*5*10**8 and time<10**18, 'ray differentials')
    print('source Hessian <=',ceiling(hessian,1),'transient time factor <=',ceiling(time,1))


def slopes():
    n,g,s,w = Q('3.84'),Q('1.65'),Q('5.19'),13
    p = n*n*g
    forcing = (4*(p+s)+18000*n+(10*n*n*w+16*n**3+4*n**5)*g*n
               +((20*n*w+48*n*n+20*n**4)*g+12*s)/2+6*p+3*s
               +(3*445+7*w+12*n)*(2*g*n/3+s*n))
    check(forcing<150000 and 2*2*(p+s)*8<1200, 'slope forcing and log density')
    wsx = 18000 + 3*Q('1.6')*445 + 2*(p+s)*(2*w+3*n) + 2*p*n + (6*p+3*s)*(w+2*n)+4*p*n**3
    check(wsx < 10**5 and Q('1.723')+Q('.003')*7/Q('.21')<Q('1.845'), 'RT derivatives')
    foot = exp_above(Q('1.723'))*Q('.817')**2
    check(foot<4 and foot*Q('.817')<Q('3.1') and exp_above(Q('2.8')*Q('1.723'))<130,
          'homogeneous slope')
    conversion = 23+39+134+168
    check(38*105*Q('1.85e-17')*conversion < Q('3.3e-11') and
          (Q('2.35e-13')+30*Q('5.5e-14')+130*Q('1.723')*150000*Q('3.3e-11'))
          < (Q('100.15')-Q('3.1'))*Q('.000012'), 'eigenvector slope')
    coeff = 136000000+Q('4023.88')*(3800+136000000)/Q('1.87')
    check((105*Q('1.85e-17')*coeff+Q('.015')*132+Q('.014')*77)<4*(1-Q('1.12e-15'))
          and 152*conversion<10**5 and
          Q('3.1')*10**14 + 130*Q('1.723')*150000*10**5 < Q('100.15')*10**14*Q('.04'),
          'linear transient')


def section_row():
    r,t = Q('1e-9'),Q('3.63e-14')
    a,b = exp_above(2*r),exp_above(3*r)
    delta = 13*(b-1)+23*r
    check(18000*r+101*t*30+101**2*t**2*6<Q('2e-5'), 'slope variation')
    extra = 38*41*(23*(b-1)+2*delta+2*(a*(delta+445*r+Q('2e-5'))+630*(a-1)))
    row = (1410+extra)/(1-68*41*r)
    check(row<1412 and 23+30+15+168+446<700 and
          38*4*t+Q('24e-13')+Q('4e-13')*t<r and Q('4e-13')*t<Q('1e-17'),
          'displaced section')
    check(Q('52.732')+41*700*Q('5e-8')<53, 'quotient')
    print('displaced weighted response <=',ceiling(row,6))


def early():
    m,M = Q('100.15'),Q('100.16')
    t = Q('4e-44')
    check(Q('.0003624')/m**20<t and Q('3.09')+4+3*10**26*t<8 and
          8*38<456<Q('3.30')*140 and 140*t<Q('1e-13') and
          456+140*5<1200 and 456+140*24<4000, 'early domain')
    check(20/Q('.20')+9/(2*Q('.19')**2)+Q('5e-8')<300, 'log conversion')
    z = 1200
    H = (150+18000+445*6+170)*z*z+138*z*4000
    constant = 300+140*100+250*140**2//2
    varying = 198*10**16*456*152+140*10**18
    d,c = Q('.15'),Q('.04')
    check(1500<d*m*m and 41*(700*constant+Q(H,2)+M*z*30+M*M)<2*10**9*m*m
          and 41*(700*varying+M*z*10**14)<10**26*m*m, 'early recurrence')
    b = Q('.192')+2*10**9/(1-d)
    check(b+10**26*d/(d-c)<3*10**26, 'bootstrap')
    b += 10**26*d**23/(d-c)
    check(b<Q('2.455e9'), 'decaying remainder')
    seed = Q('2.455e9')+4*Q('.0288')**23*M**21/Q('.0003322')
    check(seed<Q('4.83e10'), 'relative index')
    print('E_(n-21) <=',ceiling(seed,3))
    return Q('4.83e10')


def window(low,high,seed):
    m = Q('100.15')
    a = 1412/m**2
    fixed = (53+m*m*Q('1e-20'))/(m*m-1412)
    e = lambda k: fixed+seed*a**k
    check(0<a<1<m*a and e(16)<Q('.00730'), 'geometric comparison')
    print('E_(n-5) <=',ceiling(e(16),12))
    for sign,outer,units,start,cap in (
            ('+',Q('3.11e-90'),22,Q(7,32),Q('1.018e-11')),
            ('-',Q('3.39e-90'),24,Q(15,64),Q('1.12e-11'))):
        U = units*Q('.0000151')
        err = Q('1.12e-15')
        margin = U-outer*(1+err)*high**43
        check(margin>0 and outer*(1-err)*low**44>U and units/high>start, 'exit and phase')
        r = lambda k: U*m**(k-20)
        check(r(15)<Q('3.63e-14') and (38*e(15)+Q('5e-8'))*r(15)<Q('2e-14'),
              'last small input')
        ratio = Q('3.0824')+Q('1.95e-15')+r(16)*(Q('.192')+e(16))
        check(ratio<Q('3.083') and ratio*r(16)<cap, 'launch size')
        # An independent check of the lattice recurrence against its envelope.
        x = seed
        for k in range(16):
            x = Q(-(-(53+1412*x)*10**20//m**2),10**20)
            check(x<=e(k+1), 'lattice envelope')
        print(sign,'last input <=',ceiling(ratio*r(16),21),
              'clock cost <=',ceiling((38*e(15)+Q('5e-8'))*r(15),22))
    d = Q('34.75')*Q('1.12e-11')
    check(d<Q('1e-9')<Q('.21')*(Q('.516')-Q('.513141')), 'matched edge clock')
    w = d*(exp_above(Q('.516')+Q('2.2')*(Q('1.723')+d)+3*d)+134+168)+13*(exp_above(3*d)-1)
    k = Q('1.65')*(exp_above((Q('3.84')+w/4)*w)-1)
    check(w<Q('1.616e-7') and k<Q('1.024e-6'), 'edge history')
    print('edge wave <=',ceiling(w,17),'edge lapse ratio error <=',ceiling(k,17))


if __name__ == '__main__':
    leb, omega = phase_caps()
    print('cardinal bound',leb,'max defect <=',ceiling(Q(max(omega),2**64),12))
    low,high = evidence(leb)
    ray_bounds()
    slopes()
    section_row()
    window(low,high,early())
    print('PASS given the pinned one-turn and spectral enclosures.')

