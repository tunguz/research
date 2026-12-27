"""Black-box tests of the shared ball layer. No FLINT in reference formulae."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import factorial
from pathlib import Path
import random

import flint
from flint import arb as R, acb as C, ctx
from gauss import ball, dyadic, need
from oracle import exp_bounds

BITS = (96,120,144,160,176,180,192,224,256,320,352,360,384,416,448,512,640,768,896)
counts = Counter()


def verify(key,ok,*data):
    need(ok,key,ctx.prec,*data)
    counts[key] += 1


def covers(key,result,lo,hi=None):
    l,h = ball(result)
    if hi is None:
        hi = lo
    verify(key, l<=lo<=hi<=h, (lo,hi), (l,h))


def rat(q):
    return R(flint.fmpq(q.numerator,q.denominator))


def basic(rng):
    examples = [R(a) for a in (-2,-1,0,1,2)]
    for s in (-1,1):
        for e in [-1074,-277,-53,0,53,137]:
            x = R((s,e))
            covers('dyad',x,Q(s)*Q(2)**e)
            examples.extend([x,R(x,R((1,e-4))),R(x,R((3,e)))])
    for s in ['.1','-0.3333333333333333333333333333333333333333','1.85e-17',
              '6.206e-16','-8.2e-38','2.2e-105','542129.58','0.02510366']:
        covers('decimal',R(s),Q(s))
        examples.append(R(s))
    for _ in range(32):
        r = Q(rng.randint(-100000,100000),rng.randint(1,10000))
        a = rat(r)
        covers('fmpq',a,r)
        examples.append(R(a, R((rng.randint(1,20),-rng.randrange(2,ctx.prec+6)))))
    for i,x in enumerate(examples):
        l,h = ball(x)
        near,far = max(0,l,-h),max(-l,h)
        verify('lower_upper',dyadic(x.lower())<=l<=h<=dyadic(x.upper()))
        verify('abs_ends',dyadic(x.abs_lower())<=near<=far<=dyadic(x.abs_upper()))
        covers('abs',abs(x),near,far)
        covers('neg',-x,-h,-l)
        for a in (-2,-(1<<63),0,1,3):
            lo,hi = sorted([a*l,a*h])
            covers('left_scalar',a*x,lo,hi)
            covers('right_scalar',x*a,lo,hi)
        for j in (i,0,1,2,rng.randrange(len(examples)),rng.randrange(len(examples))):
            y = R(examples[j])
            a,b = ball(y)
            covers('add',x+y,l+a,h+b)
            covers('sub',x-y,l-b,h-a)
            vals = [u*v for u,v in product((l,h),(a,b))]
            covers('product',x*y,min(vals),max(vals))
            if a>0 or b<0:
                vals = [u/v for u,v in product((l,h),(a,b))]
                covers('quotient',x/y,min(vals),max(vals))
            covers('union',x.union(y),min(l,a),max(h,b))
            verify('overlaps',x.overlaps(y)==(max(l,a)<=min(h,b)))
            verify('contains',not x.contains(y) or (l<=a and b<=h))
            verify('compares',(not x<y or h<a) and (not x<=y or h<=a) and
                   (not x>y or l>b) and (not x>=y or l>=b))
            if max(l,a)<=min(h,b):
                covers('intersection',x.intersection(y),max(l,a),min(h,b))
            else:
                try:
                    x.intersection(y)
                except ValueError:
                    counts['disjoint_rejected'] += 1
                else:
                    raise ArithmeticError("disjoint intersection accepted")
    for x in [(R(1)/R(0)), R(-2).log(), R(-1).sqrt()]:
        verify('domain_nonfinite',not x.is_finite())


def ref_exp(v,s):
    l,h = exp_bounds(v.numerator,v.denominator,s.bit_length()-1)
    return Q(l,s),Q(h,s)


def log10_ref(s):
    # 2 atanh(9/11) = log(10). Round each term separately then
    # charge the rest by a geometric series with ratio (9/11)^2.
    a,b,j,l,h = 9,11,1,0,0
    while 2*s*a*121 > j*b*40:
        l += 2*s*a//(j*b)
        h -= (-2*s*a)//(j*b)
        a,b,j = a*81,b*121,j+2
    return Q(l,s),Q(h+1,s)


def real_functions(rng):
    s = 1 << (ctx.prec+160)
    ln10 = log10_ref(s)
    for j in range(45):
        x = R((rng.randint(-8192,8192),-10),R((1,-rng.randrange(3,ctx.prec+4))))
        if j==0:
            x = R(0)
        l,h = ball(x)
        lo,hi = ref_exp(l,s)[0],ref_exp(h,s)[1]
        covers('exp',x.exp(),lo,hi)
        covers('expm1',x.expm1(),lo-1,hi-1)
        a,b = max(0,l,-h),max(-l,h)
        a,b = Q(a),Q(b)
        covers('cosh',x.cosh(),(ref_exp(a,s)[0]+ref_exp(-a,s)[0])/2,
               (ref_exp(b,s)[1]+ref_exp(-b,s)[1])/2)
        x = R((rng.randint(1024,2047),rng.randint(-20,0)),R((1,-rng.randrange(19,ctx.prec+20))))
        if j==0:
            x = R(1)
        l,h = ball(x)
        p,q = ball(x.log())
        verify('log',ref_exp(p,s)[1]<=l and h<=ref_exp(q,s)[0])
        p,q = ball(x.log_base(10))
        verify('log10',ref_exp(max(p*z for z in ln10),s)[1]<=l and
               h<=ref_exp(min(q*z for z in ln10),s)[0])
        for deg,out in [(2,x.sqrt()),(32,x.root(32))]:
            p,q = ball(out)
            verify('root_'+str(deg),max(0,p)**deg<=l and q>=0 and h<=q**deg)
        p,q = ball(x.rsqrt())
        verify('rsqrt',max(0,p)**2*h<=1<=q*q*l and q>=0)


def arctan_inverse(s,n):
    a,j,l,h,sign = n,1,0,0,1
    while j*a<=s:
        l += (sign*s)//(j*a)
        h -= (-sign*s)//(j*a)
        j,a,sign = j+2,a*n*n,-sign
    return l-1,h+1


def trig(v,s,cosine):
    # Alternating series at an exact dyadic 0 <= v <= 1. Each term
    # is bounded independently of FLINT in units 1/s.
    need(0<=v<=1,'Taylor domain')
    j = 0 if cosine else 1
    lo = hi = 0
    p,q = v.numerator,v.denominator
    u = w = s if not j else s*p//q
    if j:
        w = -((-s*p)//q)
    sign = 1
    while True:
        if sign>0:
            lo,hi = lo+u,hi+w
        else:
            lo,hi = lo-w,hi-u
        j += 2
        sign = -sign
        den = q*q*(j-1)*j
        u,w = u*p*p//den,-((-w*p*p)//den)
        if w<=1:
            return Q(lo-1,s),Q(hi+1,s)


def angles(rng):
    s = 1 << (ctx.prec+128)
    a,b = arctan_inverse(s,5)
    c,d = arctan_inverse(s,239)
    pi = Q(16*a-4*d,s),Q(16*b-4*c,s)
    covers('pi',R.pi(),*pi)
    for j in range(25):
        v = Q(rng.randint(1,255),1024)
        x = rat(v)
        sinx,cosx = trig(v,s,False),trig(v,s,True)
        sin,cos = x.sin_cos()
        covers('sin',sin,*sinx)
        covers('cos',cos,*cosx)
        for sign in (-1,1):
            z = C(0,sign*x).exp()
            covers('acb_exp_real',z.real,*cosx)
            covers('acb_exp_imag',z.imag,*sorted(sign*t for t in sinx))
        lo,hi = (t*v for t in pi)
        sn = trig(lo,s,False)[0],trig(hi,s,False)[1]
        cs = trig(hi,s,True)[0],trig(lo,s,True)[1]
        for k in range(4):
            z = x+R(2*k)/4
            w = C(z).exp_pi_i()
            for key,u,exact in [('sin_pi',z.sin_pi(),sn),('cos_pi',z.cos_pi(),cs),
                                ('exp_pi_i_real',w.real,cs),('exp_pi_i_imag',w.imag,sn)]:
                covers(key,u,*exact)
            sn,cs = cs,(-sn[1],-sn[0])
    for j in range(-4,5):
        v = R(R(j)/2,R((1,-8)))
        y = v.sin_pi() if j%2 else v.cos_pi()
        covers('interior_extremum',y,1 if j%4 in (0,1) else -1)


def structures(rng):
    # Exact rational input points, including non-dyadics. Test both
    # components of products, convolution and matrix arithmetic.
    n = 81 if ctx.prec==352 else 9
    real = [Q(rng.randint(-100,100),rng.randint(1,99)) for _ in range(2*n)]
    imag = [Q(rng.randint(-100,100),rng.randint(1,99)) for _ in range(2*n)]
    z = [C(rat(a),rat(b)) for a,b in zip(real,imag)]
    for i in range(n):
        a,b,c,d = real[i],imag[i],real[i+n],imag[i+n]
        w = z[i]/z[i+n]
        covers('complex_div_re',w.real,(a*c+b*d)/(c*c+d*d))
        covers('complex_div_im',w.imag,(b*c-a*d)/(c*c+d*d))
        lo,hi = ball(abs(z[i]))
        verify('complex_abs',max(0,lo)**2<=a*a+b*b<=hi*hi and hi>=0)
    rr = list(map(rat,real))
    poly = flint.arb_poly(rr[:n])*flint.arb_poly(rr[n:])
    cpoly = flint.acb_poly(z[:n])*flint.acb_poly(z[n:])
    for k in range(2*n-1):
        a=b=c=Q(0)
        for i in range(max(0,k-n+1),min(n,k+1)):
            j = n+k-i
            a += real[i]*real[j]
            b += imag[i]*imag[j]
            c += real[i]*imag[j]+real[j]*imag[i]
        covers('arb_poly',poly[k],a)
        covers('acb_poly_re',cpoly[k].real,a-b)
        covers('acb_poly_im',cpoly[k].imag,c)
    old = ctx.cap
    ctx.cap = 33
    try:
        t = Q(-7,11)
        p = flint.arb_series([1,rat(t)])
        a,b,c = p.inv(),p.log(),flint.arb_series([0,rat(t)]).exp()
        for k in range(33):
            covers('series_inv',a[k],(-t)**k)
            covers('series_log',b[k],-(-t)**k/k if k else Q(0))
            covers('series_exp',c[k],t**k/factorial(k))
    finally:
        ctx.cap=old
    # Real Gram and complex Hermitian product on full rows.
    mat = flint.arb_mat([rr[:n],rr[n:]])
    cm = flint.acb_mat([z[:n],z[n:]])
    g = mat*mat.transpose()
    h = cm*cm.conjugate().transpose()
    for i,j in product(range(2),repeat=2):
        a=b=c=Q(0)
        for k in range(n):
            u,v = i*n+k,j*n+k
            a += real[u]*real[v]
            b += imag[u]*imag[v]
            c += imag[u]*real[v]-imag[v]*real[u]
        covers('gram_real',g[i,j],a)
        covers('hermitian_re',h[i,j].real,a+b)
        covers('hermitian_im',h[i,j].imag,c)
    # B = (1+i)(I+uv^T). det(B) and every inverse entry by the
    # determinant lemma and Sherman-Morrison, without solving via FLINT.
    r = 81 if n==81 else 5
    u,v = [Q((-1)**i*(i+2),2*r+1) for i in range(r)], [Q(i+1,3*r+1) for i in range(r)]
    s = 1+sum(a*b for a,b in zip(u,v))
    need(s!=0,'singular fixture')
    B = flint.acb_mat([[C(1,1)*rat((i==j)+u[i]*v[j]) for j in range(r)] for i in range(r)])
    inv,det = B.inv(),B.det()
    a,b = s,Q(0)
    for _ in range(r):
        a,b=a-b,a+b
    covers('det_real',det.real,a)
    covers('det_imag',det.imag,b)
    for i,j in product(range(r),repeat=2):
        val = ((i==j)-u[i]*v[j]/s)/2
        covers('inv_real',inv[i,j].real,val)
        covers('inv_imag',inv[i,j].imag,-val)


def fourier(n,inverse):
    # Impulse at position 1. Propagate the exact root of unity by
    # interval recurrence, resetting each quadrant at an exact axis.
    need(n%4==0 and n>=8,'DFT length')
    s = 1 << (ctx.prec+128)
    a,b = arctan_inverse(s,5)
    c,d = arctan_inverse(s,239)
    lo,hi = Q(2*(16*a-4*d),s*n),Q(2*(16*b-4*c),s*n)
    sin = trig(lo,s,False)[0],trig(hi,s,False)[1]
    cos = trig(hi,s,True)[0],trig(lo,s,True)[1]
    step_c,step_s = (tuple(int(q*s) for q in p) for p in (cos,sin))
    def mul(x,y):
        v = [i*j for i in x for j in y]
        return min(v)//s,-((-max(v))//s)
    def add(x,y):
        return x[0]+y[0],x[1]+y[1]
    def neg(x):
        return -x[1],-x[0]
    z = C.dft([0,-2]+[0]*(n-2),inverse=inverse)
    need(len(z)==n,'DFT shape')
    for j,w in enumerate(z):
        if j%(n//4)==0:
            a,b = [(s,0),(0,s),(-s,0),(0,-s)][4*j//n]
            x,y = (a,a),(b,b)
        # At 30 and 60 degrees (and reflections) a component can be
        # returned exactly. Use the exact half, also checking the recurrence.
        if (12*j)%n==0:
            k = 12*j//n
            if k in (1,5,7,11):
                a = s//2 if k<6 else -(s//2)
                need(y[0]<=a<=y[1],'sin half')
                y = (a,a)
            if k in (2,4,8,10):
                a = s//2 if k in (2,10) else -(s//2)
                need(x[0]<=a<=x[1],'cos half')
                x = (a,a)
        den = s*(n if inverse else 1)
        for key,res,p in [('dft_re',w.real,x),('dft_im',w.imag,y if inverse else neg(y))]:
            covers(key,res,Q(-2*p[1],den),Q(-2*p[0],den))
        x,y = add(mul(x,step_c),neg(mul(y,step_s))),add(mul(y,step_c),mul(x,step_s))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path)
    args = ap.parse_args()
    seed = 13
    rng = random.Random(seed)
    for bits in BITS:
        with ctx.workprec(bits):
            basic(rng)
            real_functions(rng)
            angles(rng)
            structures(random.Random(bits))
    dfts = [(192,352,False),(1024,192,False),(8192,352,False),
            (16384,160,True),(32768,320,False)]
    for n,bits,inverse in dfts:
        with ctx.workprec(bits):
            fourier(n,inverse)
    here = Path(__file__).resolve().parent
    report = dict(status='PASS_SCOPED',checks=counts,total=sum(counts.values()),bits=BITS,
                  dft_length_bits_inverse=dfts,seed=seed,flint=flint.__FLINT_VERSION__,
                  python_flint=flint.__version__,tests={p:sha256((here/p).read_bytes()).hexdigest()
                           for p in ('balls.py','gauss.py','oracle.py')})
    payload = json.dumps(report,indent=2,sort_keys=True)+'\n'
    if args.out:
        args.out.write_text(payload)
    print(report['status'],report['total'])


if __name__=='__main__':
    main()
