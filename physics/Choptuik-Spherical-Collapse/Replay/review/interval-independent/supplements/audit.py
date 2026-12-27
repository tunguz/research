"""Exact arithmetic checks for the supplementary verifiers, using synthetic inputs."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import factorial, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE.parent),str(ROOT/'review/chain-audit')]
import oracle, joins, cylinder, contour


def load(name):
    spec = spec_from_file_location(name, ROOT/'paper'/(name+'.py'))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


global_check = load('global_cauchy/check_bounds')
mass = load('stage4_mass/check_mass')
periodic = load('stage4_mass/check_periodic')
cuts = load('stage4_dispersion/check_cuts')
transfer = load('stage4_transfer/check_bounds')
shape = load('stage4_transfer/check_shape')
counts = Counter()


def check(ok,label):
    if not ok:
        raise AssertionError(label)
    counts[label] += 1


def exp(x):
    # Restrict the argument for the independent integer oracle, undo exactly.
    x = Q(x)/4
    bits = 3072 if 0 < abs(x) < Q(1,10000) else 512
    a,b = oracle.exp_bounds(x.numerator,x.denominator,bits)
    return Q(a,1<<bits)**4,Q(b,1<<bits)**4


def enclosed(pair,truth,label):
    a,b = pair
    l,h = truth
    check(a<=l<=h<=b,label)


def transcendental():
    for x in map(Q,['0','1e-11','0.000006','.125','.46','.75','1','2','5.99','6','8','10',
                    '12','16','24.12','36','48']):
        pair = exp(x)
        enclosed(mass.exp_pair(x),pair,'mass exponential')
        enclosed(mass.exp_pair(-x),exp(-x),'mass reciprocal exponential')
        for y in (x,-x):
            check(cylinder.positive_exp(y)>=exp(y)[1] and contour.expup(y)>=exp(y)[1],
                  'audit exponential')
        if x<6:
            check(transfer.exp_above(x)>=pair[1],'transfer exponential')
        if x<=16:
            enclosed(periodic.exp_interval(x),pair,'periodic exponential')
        if x<=12:
            enclosed(joins.exp(x),pair,'join exponential')
        for n in (1,6,24,26):
            if x<n+2:
                enclosed(global_check.exp_bounds(x,n),pair,'global Cauchy exponential')
    for x in map(Q,['.0000001','.125','.999999999','1','1.00000001','1.5','2','64.1',
                    '100.15346556405219474910905','127.999','128','5e16','6e20']):
        pairs = [mass.log_pair(x)]
        if x>1:
            pairs.append(joins.log(x))
        if 64<x<128:
            pairs.append(contour.log_range(x))
        for l,h in pairs:
            check(l<=h and exp(l)[1]<=x<=exp(h)[0],'log via inverse')
        for p,q in ((-2,3),(3,5),(-1,2),(0,1),(2,1)):
            y = Q(p,q)
            check(mass.power(x,y)**q>=x**p,'power via integer comparison')
            if x>1:
                check(cylinder.power(x,y)**q>=x**p,'cylinder power')
        for root in (mass.sqrt_hi,cylinder.sqrt,contour.root):
            z = root(x)
            check(z>=0 and z**2>=x,'square root')


def angles():
    # pi/4=atan(1/2)+atan(1/3), both alternating series truncated after an even count.
    lo = 4*sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for n in (2,3) for j in range(160))
    hi = lo+Q(8,2**321)
    a,b = periodic.pi_bounds()
    check(mass.pi_lower()<=lo<=hi and a<=lo<=hi<=b,'pi')
    table = periodic.cosine_table(a)
    check(len(table)==3072,'cosine length')
    # Approximate each true angle by a dyadic within 2^-190. Evaluate
    # cosine by one signed integer sum on a common denominator.
    scale = 1<<192
    den = factorial(100)*scale**100
    co = [(-1)**j*(factorial(100)//factorial(2*j))*scale**(100-2*j)
          for j in range(51)]
    check(4**102*scale<factorial(102) and (hi-lo)*scale<1,'cosine errors')
    for i,v in enumerate(table):
        m = min(i,3072-i)
        u = (lo*m*scale)//1536
        total = 0
        for c in reversed(co):
            total = total*u*u+c
        check(abs(total*10**36-v*den)+3*(den//scale)*10**36<=84*den,
              'cosine table')


def formatting():
    for p in (1,4,9,12,15,30):
        s = 10**p
        for x in map(Q,['0','1e-80','0.25','0.000183432','0.99999999999999999',
                        '1','12.075','542129.567633867','1e40']):
            for z in (x,-x):
                check(mass.down(z)<=z<=mass.up(z) and periodic.floor(z)<=z<=periodic.ceiling(z),
                      'signed decimal endpoints')
                check(z<=Q(transfer.ceiling(z,p))<z+Q(1,s) and
                      Q(joins.down(z,p))<=z<=Q(joins.up(z,p)),'signed scientific')
            check(x<=Q(mass.printed(x,p))<x+Q(1,s),'mass printing')
            check(Q(cuts.outward(x,True))<=x<=Q(cuts.outward(x)),'cut printing')
            check(Q(contour.decimal(x,p,False))<=x<=Q(contour.decimal(x,p)),'contour printing')
    for n in (-1022,-90,-1,0,1,80,1022):
        for m in (0,1,2,(1<<52)-2,(1<<52)-1):
            v = (2**52+m)*Q(2)**(n-52)
            check(cuts.hex_number(f'0x1.{m:013x}p{n:+}')==v,'hex dyadic')
            for sign in (-1,1):
                for k in (0,1,2,3):
                    w = v+k*Q(2)**(n-54)
                    expect = v + int(k>2 or k==2 and m%2)*Q(2)**(n-52)
                    check(cuts.binary(str(sign*w))==sign*expect,'nearest even')


def interpolation():
    for n in (64,128):
        for i in range(n):
            rows,d = transfer.cardinal_cell(i,n)
            for r in range(9):
                # Degree eight identities checked at nine distinct rational points.
                h = n
                t = 8*i+r
                for j,row in enumerate(rows):
                    left = sum(a*(8-r)**(8-k)*r**k for k,a in enumerate(row))
                    num = prod(t-l*h for l in range(9) if l!=j)
                    den = prod((j-l)*h for l in range(9) if l!=j)
                    check(left*den==num*d*8**8,'Bernstein cardinal')
    h = Q(1,1<<27)
    for j in range(-2,3):
        for k in range(-2,3):
            check(sum(x*k**i for i,x in enumerate(shape.cardinal(j)))==24*(k==j),'shape cardinal')
    a = [Q(1),0,0,0,0]
    for k in range(1,33):
        a = [0,a[0]-4*h**4*a[4],a[1],a[2]+5*h*h*a[4],a[3]]
        if k>=5:
            check(a==[row[k-5] for row in shape.ALIAS],'monomial alias')
    for j in range(1,16):
        coeff = [Q((i*j)%17,i+j) for i in range(33)]
        z = sum(x*Q('3.63e-6')**k for k,x in enumerate(coeff[2:]))
        for v,x in zip(shape.budget(coeff),[*coeff[:2],z],strict=True):
            check(v-1 < x*10**70 <= v,'shape ceilings')
        vals = [((i-j),i+1,(-1)**i*(i+2)) for i in range(5)]
        p = [Q(1)]
        for u,v,w in vals:
            out = [Q(0)]*(len(p)+2)
            for i,x in enumerate(p):
                for k,y in enumerate((u,v,Q(w,2))):
                    out[i+k] += x*y
            p = out
        check(transfer.prod(*vals)==(p[0],p[1],2*p[2]),'second differential')


def signed_products():
    # A single maximal mode cos(60 theta) * (-48 cos(34 s) + 32 sin(34 s)).
    field = [[0]*69 for _ in range(61)]
    field[60][34],field[60][68] = -48,32
    v = periodic.lift(field)
    w = v
    base = {(j,k):(-12,-8 if k>0 else 8) for j in (-60,60) for k in (-34,34)}
    expected = base
    for n in range(1,6):
        if n>1:
            w = periodic.mul(w,v)
            updated = {}
            for (i,j),(a,b) in expected.items():
                for (k,l),(c,d) in base.items():
                    x,y = updated.get((i+k,j+l),(0,0))
                    updated[i+k,j+l] = x+a*c-b*d,y+a*d+b*c
            expected = updated
        for (i,j),(a,b) in expected.items():
            pos = (60*n+i)*341+34*n+j
            check((int(w[0][pos]),int(w[1][pos]))==(a,b),'periodic signed convolution')
        norm = sum(abs(a)+abs(b) for a,b in expected.values())
        check(periodic.mass(w)==Q(norm,1<<(68*n)),'periodic coefficient mass')
    check(periodic.mass(periodic.linear((-2,w),(1,w),(1,w)))==0,'signed cancellation')
    derivative = periodic.phase_derivative(field)
    check(derivative[60][34]==34*32 and derivative[60][68]==34*48,'phase derivative')
    d = periodic.radial_derivative(field)
    for k in (34,68):
        a = field[60][k]
        check(sum(row[k] for row in d)==-a*60**2//4 and
              sum((-1)**j*row[k] for j,row in enumerate(d))==a*60**2//4,'radial endpoints')


if __name__=='__main__':
    transcendental()
    angles()
    formatting()
    interpolation()
    signed_products()
    print(json.dumps(dict(checks=counts,total=sum(counts.values())),indent=2,sort_keys=True))
