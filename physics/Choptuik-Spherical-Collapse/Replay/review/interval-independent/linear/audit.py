"""Arithmetic audit for the independent trial, spectral and retention verifiers."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil, comb, factorial, floor, lcm
from pathlib import Path
from random import Random
from types import SimpleNamespace
import json
import sys

import numpy as np
from flint import arb as R, ctx

REVIEW = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(REVIEW / (s + '-independent')) for s in ('trial','spectral','retention')]
import boxes, chart, defects, phase, transport
import evolution, finite, high, spatial, strip, temporal
import axis, propagate, return_bounds

checks = Counter()
rng = Random(771621)


def check(test, label):
    if not test:
        raise AssertionError(label)
    checks[label] += 1


def rejected(fn, error=ValueError):
    try:
        fn()
    except error:
        checks['expected refusals'] += 1
        return
    raise AssertionError('missing refusal')


def dy(x):
    a, b = map(int, x.man_exp())
    return a * Q(2)**b


def edges(x):
    m, r = dy(x.mid()), dy(x.rad())
    return m-r, m+r


def contains(x, y, label, z=None):
    a,b = edges(x)
    check(a <= y <= (y if z is None else z) <= b, label)


def ball(q):
    return R(q.numerator) / q.denominator


def conversions():
    # Convert the *actual stored balls* back to exact rationals, without
    # treating lower(), upper(), or decimal formatting as an oracle.
    for precision in (144,192,384):
        with ctx.workprec(precision):
            for i in range(384):
                m = rng.randrange(-(1<<138),1<<138)
                r = rng.getrandbits(54)
                if i < 12:
                    m,r = ((0,0),(0,1),(1,1),(-1,1),(1,2),(-1,2))[i//2]
                x = R((m,-128),(r,-128))
                a,b = edges(x)
                data = evolution.encode(x)
                # Little-endian signed midpoint interpreted via unsigned arithmetic.
                bits = int.from_bytes(data[:18],'little')
                v = bits - (bits >> 143)*(1<<144)
                t = int.from_bytes(data[18:],'little')
                c,d = Q(v-t,1<<128), Q(v+t,1<<128)
                check(len(data)==26 and c <= a <= b <= d, 'block encoding')
                contains(evolution.decode(data), c, 'block decoding', d)
                x *= R((1,rng.randrange(-440,440)))
                a,b = edges(x)
                check(Q(chart.ub(x)) >= max(abs(a),abs(b)), 'absolute decimal')
                check(Q(strip.up(x)) >= b, 'spectral decimal')
                check(high.outint(x,False) <= a*10**9 <= b*10**9 <= high.outint(x,True),
                      'signed nanounits')
                c,d = map(Q, axis.bounds(x))
                check(c <= a <= b <= d, 'signed axis endpoints')
                check(Q(propagate.decimal(a,down=True)) <= a <= b <= Q(propagate.decimal(b)),
                      'rational endpoints')
                if a>0:
                    check(0 <= Q(finite.down(x)) <= a, 'positive floor')
                    check(return_bounds.outward(x) >= b*10**18, 'positive price')
                    check(dy(return_bounds.root(x))**2 >= b, 'upper square root')
    for x in (R(32768),R(-32769),R(0,1)):
        rejected(lambda: evolution.encode(x),OverflowError)
    rejected(lambda: evolution.unpack(bytes(evolution.SIZE-1)))
    rejected(lambda: finite.down(R(0,1)))
    rejected(lambda: return_bounds.outward(R(0,1)), ArithmeticError)
    rejected(lambda: high.outint(R('nan'),True),ArithmeticError)


def product(a,b):
    z = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    while z and not z[-1]:
        z.pop()
    return z


def cheb_product(a,b):
    # Sparse bivariate series in ordinary T_j, time powers indexed first.
    c = defaultdict(int)
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            c[i+k, j+l] += Q(x*y,2)
            c[i+k, abs(j-l)] += Q(x*y,2)
    return c


def ordinary(s):
    return {(i,j): (2 if j else 1)*x
            for i,row in enumerate(s.rows) for j,x in enumerate(row) if x}


def residual(a,b):
    return sum(abs(a.get(k,0)-b.get(k,0)) for k in a.keys() | b.keys())


def cheb_der(a):
    out = defaultdict(int)
    for (i,j),x in a.items():
        for l in range(j-1,-1,-2):
            out[i,l] += (4 if l else 2)*j*x
    return out


def trial_series():
    u = 3<<222
    vectors = [[], [0], [0,0], [-2], [-1,1], [1,-1,0], [0,-u,u//2], [u+1,0,-1]]
    for k in (1,7,67,128):
        vectors.append([10**k-1, 1-10**k, -10**k, 1+10**k])
    for backend in ('decimal','flint'):
        defects.set_backend(backend)
        for a in vectors:
            for b in vectors:
                check(defects.convolution(a[:],b[:]) == product(a,b), 'convolution '+backend)
        for n in (1,3,27,273):
            x,y = ([rng.randrange(-u,u) for _ in range(n)] for j in range(2))
            check(defects.convolution(x[:],y[:]) == product(x,y), 'convolution '+backend)
        for h,w in ((0,0),(1,1),(4,7),(24,273)):
            def series(e):
                rows = []
                for i in range(h):
                    r = [0]*w
                    if i%3 != 1 or i==h-1:
                        for j in (0,w//2,w-1):
                            r[j] = rng.randrange(-u,u)
                    rows.append(r)
                return defects.Series(rows,e)
            a,b = series(0),series(113)
            x,y = ordinary(a), ordinary(b)
            c = a*b
            exact = {k: v/u for k,v in cheb_product(x,y).items()}
            check(residual(exact,ordinary(c)) + Q(113*sum(map(abs,x.values())),u) <= c.err,
                  'Laurent truncation '+backend)
            check(c.bound() >= (sum(map(abs,exact.values()))*10**70/u), 'defect bound')
            check(residual(ordinary(a.dy()),cheb_der(x))==0, 'Laurent derivative')
            check(residual(ordinary(a.dt()),{(i-1,j):500*i*v for (i,j),v in x.items() if i})==0,
                  'time derivative')
            z = cheb_product(x,{(0,0):Q(1,2),(0,1):Q(1,2)})
            check(residual(ordinary(a.y()),z)<=a.y().err,'multiplication by y')
            for m in (-7,-2,-1,0,1,3):
                f = m*b
                check(f.err == abs(m)*113 and
                      residual(ordinary(f), {k:m*v for k,v in y.items()})==0, 'signed Laurent')
            rejected(lambda: b.dt())
    defects.set_backend('decimal')


def exponential(x, count=110):
    # Signed rational Taylor enclosure on |x| <= 8.
    if abs(x)>8:
        raise ValueError('argument')
    t = s = Q(1)
    for k in range(1,count+1):
        t *= x/k
        s += t
    radius = abs(t*x)/(count+1)/(1-abs(x)/(count+2))
    return s-radius,s+radius


def transport_bounds():
    u = 1<<212
    vals = [0,1,u-1,u,u+1,2*u+1,8*u] + [rng.randrange(8*u) for _ in range(21)]
    a = np.array(vals,dtype=object)
    for v,w in zip(vals, transport.exp_upper(a),strict=True):
        check(Q(w,u)>=exponential(Q(v,u))[1], 'integer exponential')
    rejected(lambda: transport.exp_upper(65536*u))
    for x in vals:
        for y in vals[1:]:
            check(transport.mul(x,y)==ceil(Q(x*y,u)) and transport.div(x,y)==ceil(Q(x*u,y)),
                  'fixed comparison')
            e,f = x//4,(y-1)//3
            p,q = transport.Pair(x,e), transport.Pair(y,f)
            c,d = p*q,q.inv(y)
            check(c.v*u>=x*y and c.e*u>=(x+e)*(y+f)-x*y and
                  d.v*y>=u*u and d.e*y*(y-f)>=f*u*u, 'unsigned product and inverse')
    for n in (32,1024,8192):
        mesh = transport.Mesh(n)
        x = np.array([rng.randrange(u) for i in range(n)],dtype=object)
        for j in (1,2,3):
            total = previous = 0
            for i,cost in enumerate(mesh.avg(j-1,x),1):
                total += x[i-1]*(i**j-(i-1)**j)
                current = Q(total,j*i**j)
                check(cost == ceil(max(current,previous)),'transport mean')
                previous = current
        for end in (True,False):
            for i,cost in enumerate(mesh.cover(x,end)):
                left = i + (floor(Q((n-i)*499,125000)) if end else 0)
                right = i + ceil(Q(n-i-1,250))
                check(cost == max(x[left:right+1]), 'characteristic cover')


def boxes_grid():
    # cos(j theta) via (x + i sqrt(1-x^2))**j. Integer numerator pairs
    # use the quadratic extension sqrt(-(n*n-a*a)), avoiding interval calls.
    n = 1024
    table = boxes.table(n)
    u = (1<<39)-1
    vectors = [[u]+[0]*272,[0]*272+[-u],[u//2,1-u//2]+[0]*271,
               [(-1)**j*(u//273) for j in range(273)]]
    dots = table @ np.array(vectors,dtype=np.int64).T
    for i in range(n+1):
        a = 2*i-n
        p,q,d = 1,0,1
        row = []
        for _ in range(273):
            row.append((p<<23)//d)
            p,q,d = p*a-q*(n*n-a*a),p+q*a,d*n
        check(row == table[i].tolist(), 'all 273 Chebyshev samples in row')
        for v,result in zip(vectors,dots[i],strict=True):
            check(int(result) == sum(x*y for x,y in zip(row,v,strict=True)),
                  'int64 dot near guard')
    for v in vectors:
        exact = cheb_der({(0,j):x for j,x in enumerate(v) if x})
        for values in (boxes.diff(v),spatial.der(v)):
            check(residual(exact,{(0,j):x for j,x in enumerate(values)})==0,
                  'ordinary Chebyshev derivative')


def polyval(c,x):
    return sum(y*x**j for j,y in enumerate(c) if y)


def shifted(c):
    # Expand T_j(1+2z) in powers of z, with z=x-1.
    total = [Q(0)]*len(c)
    p,q = [1],[1,2]
    for a in c:
        for j,t in enumerate(p):
            total[j] += a*t
        nxt = product([2,4],q)
        for i,t in enumerate(p):
            nxt[i] -= t
        p,q = q,nxt
    return total


def derivative(c):
    return [j*x for j,x in enumerate(c) if j]


def integrated(c,start):
    h = [Q(0)] + [Q(t,j+1) for j,t in enumerate(c)]
    h[0] -= polyval(h,start-1)
    return h


POINTS = [Q(i,4) for i in range(-4,1)]


def check_spatial(q,expected):
    center = shifted([Q(t,1<<192) for t in q.v])
    for e in q.e:
        for z in POINTS:
            check(abs(polyval(center,z)-polyval(expected,z))*(1<<192)<=e,'spatial jet')
        center,expected = derivative(center),derivative(expected)


def check_band(q,expected):
    coeff,error = q.split()
    center = list(map(dy,coeff))
    for z in POINTS:
        a,b = 1,1+2*z
        value = 0
        for t in center:
            value += t*a
            a,b = b,2*(1+2*z)*b-a
        l,h = expected(z)
        check(value-dy(error)<=l<=h<=value+dy(error), 'chart split error')


def polynomials():
    for coeff in ([Q(-3,7),Q(1,8),Q(2,11),Q(-1,15)],
                  [Q(3,4),Q(-1,6),Q(1,11),Q(1,99),Q(-5,71)]):
        v = list(map(ball,coeff))
        p = shifted(coeff)
        f = spatial.Poly.balls(v,3)
        g = chart.Band(v)
        def both(a,b,target):
            check_spatial(a,target)
            check_band(b, lambda z:(polyval(target,z),)*2)
        both(f,g,p)
        for m in (-7,-2,-1,0,1,2):
            both(m*f,m*g,[m*x for x in p])
        both(f*f,g*g,product(p,p))
        both(f.diff(),chart.Band(chart.diff(v)),derivative(p))
        for i in (0,1):
            both(f.integral(i),g.integral(i),integrated(p,i))
        for i in (0,1,2,7):
            both(f.mean(i),g.mean(i),[x/(i+j+1) for j,x in enumerate(p)])
        check_band(g.inv(),lambda z:(1/polyval(p,z),)*2)
        check_band(g.exp(),lambda z:exponential(polyval(p,z)))
        # For inverse and exp, test jets directly at rational nodes.
        for inv,bound in ((True,f.inv()),(False,f.exp())):
            c = shifted([Q(t,1<<192) for t in bound.v])
            for z in POINTS:
                values = [polyval(p,z)]
                pp = p
                for _ in range(3):
                    pp = derivative(pp)
                    values.append(polyval(pp,z))
                m,d,h,t = values
                if inv:
                    fac = [1/m,-d/m**2,2*d**2/m**3-h/m**2,
                           -6*d**3/m**4+6*d*h/m**3-t/m**2]
                    lo = hi = 1
                else:
                    fac = [1,d,d*d+h,d**3+3*d*h+t]
                    lo,hi = exponential(m)
                center = c
                for k,scale in enumerate(fac):
                    avg = polyval(center,z)
                    check(max(abs(avg-scale*x) for x in (lo,hi))*(1<<192)<=bound.e[k],
                          'spatial reciprocal and exponential jets')
                    center = derivative(center)

    # Deliberately cross both degree cutoffs. Compare all Chebyshev coefficients
    # before/after truncation, then differentiate the exact residual.
    for degree in (255,256,257,512):
        w = [Q(0)]*(degree+1)
        w[0],w[7],w[-1] = Q(-5,3),Q(2,7),Q(-1,11)
        a = spatial.Poly.balls(list(map(ball,w)),3)
        exact = {(0,j):x for j,x in enumerate(w) if x}
        for approx,target in ((a,exact),(-2*a*a,cheb_product(exact,{k:-2*v for k,v in exact.items()}))):
            m = {(0,j):Q(x,1<<192) for j,x in enumerate(approx.v) if x}
            for e in approx.e:
                check(residual(target,m)*(1<<192)<=e,'spatial truncation')
                target,m = cheb_der(target),cheb_der(m)
    w = [R(-1)]+[R(0)]*1023+[R(3)]
    a = chart.Band(w)
    coeff,error = (-2*a*a).split()
    # -2 (-1+3 T_1024)^2 = -11 + 12 T_1024 - 9 T_2048.
    check(sum(abs(dy(x)-{0:-11,1024:12}.get(j,0)) for j,x in enumerate(coeff))+9<=dy(error),
          'chart Nyquist truncation')
    for n in (6,12,256,1024):
        v = [rng.randrange(-11,12) for _ in range(n+1)]
        samples = chart.samples(list(map(R,v)),n)
        for j,t in ((0,1),(n//2,0),(n,-1)):
            a,b,total = 1,t,0
            for c in v:
                total += c*a
                a,b = b,2*t*b-a
            contains(samples[j],total,'Lobatto evaluations')
        for z,x in zip(chart.dct(samples),v,strict=True):
            contains(z,x,'DCT round trip')
    rejected(lambda: chart.Band([R(0)]).inv(),ArithmeticError)


def temporal_integers():
    u = 1<<42
    # Exercise every admitted exponent including all signed subnormal classes.
    bits = [(s<<63)+(e<<52)+m for s in (0,1) for e in range(1031)
            for m in (0,1,(1<<52)-1,rng.getrandbits(52))]
    raw = np.array(bits,dtype='<u8').view('<f8')
    exact = [Q(float(x))*u for x in raw]
    check(temporal.fixed(raw).tolist()==list(map(int,exact)), '8248 binary64 truncations')
    yes = np.array([x.denominator==1 for x in exact])
    check(temporal.fixed(raw[yes],True).tolist()==[int(x) for x in exact if x.denominator==1],
          'exact fixed-point mask')
    for v in (raw[~yes],raw[1:2],np.array([256.]),np.array([-256.]),
              np.array([np.nan]),np.array([-np.inf]),np.array([np.inf])):
        rejected(lambda: temporal.fixed(v,True))
    for h in (0,1):
        weights = temporal.stencil(h)
        for i in range(6):
            for j in range(6):
                check(sum(row[i]*(2*(j-2)-h)**k for k,row in enumerate(weights))
                      ==3840*int(i==j), 'quintic cardinal identity')
    n = 11
    data = [[rng.randrange(-u,u) for _ in range(9)] for i in range(n)]
    x = np.array(data,dtype=np.int64).reshape(n,3,3)
    coeff = temporal.interpolate(x).reshape(n,2,6,9)
    for i in range(n):
        for h in (0,1):
            for k,row in enumerate(temporal.stencil(h)):
                for j in range(9):
                    true = Q(sum(w*data[(i+l-2)%n][j] for l,w in enumerate(row)),3840)
                    check(Q(float(coeff[i,h,k,j]))*u == floor(true), 'int64 quintic floor')
    for order in (0,2,4,6):
        y = temporal.difference(x,order)
        for i in range(n):
            sq = 0
            for j,v in enumerate(y[i].flat):
                actual = sum((-1)**(order-k)*comb(order,k)*data[(i+k)%n][j]
                             for k in range(order+1))
                check(int(v)==actual, 'int64 cyclic differences')
                sq += actual**2
            check((edges(temporal.peak(y))[1]*u)**2>=sq, 'Frobenius upper')
    too_big = np.full((3,2,2),1<<61,dtype=np.int64)
    rejected(lambda: temporal.difference(too_big,2))
    rejected(lambda: temporal.interpolate(too_big))


def constants():
    n = 320
    # pi/4 = atan(1/2)+atan(1/3). log(2) = 2*(atanh(1/5)+atanh(1/7)).
    pi = 4*sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n) for d in (2,3))
    err = Q(8,2**(2*n+1))
    log = 2*sum(Q(1,(2*k+1)*d**(2*k+1)) for k in range(n) for d in (5,7))
    tail = Q(5,5**(2*n+1))
    (p,q),(a,b) = phase.constants()
    r,s = propagate.pi()
    check(max(p,r)<=pi<=pi+err<=min(q,s) and a<=log<=log+tail<=b,'independent constants')
    u = 1<<384
    for arg in (0,1,2,3,4,5,6,7,8,Q(1,4),Q(3,8),Q(1671,2048)):
        t = total = Q(1)
        v = Q(0)
        x = Q(arg,2)
        for k in range(1,161):
            t *= x/k
            if k%2:
                v += (-1)**(k//2)*t
            else:
                total += (-1)**(k//2)*t
        error = x**161/factorial(161)
        i,j = phase.exponential(int(arg*u))
        check(abs(i-u*total)+abs(j-u*v)+2*u*error <= 1<<14, 'complex Taylor enclosure')

    # T_j(z) = sum a_k z^k. Integrate (T_j(z)-1)/(1-z) exactly.
    d = lcm(*range(1,1350))
    harmonic = [0]
    for j in range(1,1350):
        harmonic.append(harmonic[-1]+(-1)**(j-1)*(d//j))
    p,q = [1],[0,1]
    for v in axis.moment_table(1349):
        shift = Q(sum(a*h for a,h in zip(p,harmonic) if a),d)
        contains(v,log-shift,'axial moments',log+tail-shift)
        nxt = [0]+[2*x for x in q]
        for j,x in enumerate(p):
            nxt[j] -= x
        p,q = q,nxt


def spectral_bounds():
    # Monomial polynomial coefficients of the high-mode Hardy remainder.
    # Each shifted Legendre polynomial comes from Rodrigues' formula.
    target = [Q(1,4),Q(-1,5)]+[Q(0)]*159
    for j in range(80):
        p = [int(j==0)*Q(1,2)]
        for k in range(j+1):
            c = (-1)**k*comb(j,k)*factorial(j+k)//(factorial(k)*factorial(j))
            p.append(-Q(c,(k+1)*(k+3)))
        for k,x in enumerate(product(p,p)):
            target[k] -= (2*j+1)*x
    poly,scale = high.hardy_square(80)
    check([Q(int(x),scale) for x in poly.coeffs()]==target,'Hardy remainder coefficients')
    for j in range(7):
        for w,u in ((65,64),(5,4)):
            peak = max(i**j * Q(u,w)**i for i in range(513))
            contains(strip.max_moment(j,w,u),peak,'strip moment maximum')

    for _ in range(24):
        a = [Q(rng.randrange(-50,50),11) for _ in range(8)]
        b = [Q(rng.choice((-4,-2,3)),7)] + [Q(rng.randrange(-10,10),13) for _ in range(7)]
        out = high.divide(list(map(ball,a)),list(map(ball,b)))
        # Reconstruct the formal inverse as a finite geometric series.
        q = [Q(1)]
        p = [0]+[-x/b[0] for x in b[1:]]
        series = [Q(1)]+[Q(0)]*7
        for k in range(1,8):
            q = product(q,p)[:8]
            for j,x in enumerate(q):
                series[j] += x
        for x,y in zip(out,product(a,series)):
            contains(x,y/b[0],'signed ray quotient')

    for zeros in ((-3,0,2,2),(-5,2,3),(-1,1,1,1,1),(-5,-5,2,-1)):
        # Factors 4z-r. Avoid roots of modulus one here.
        roots = [Q(v,4) for v in zeros]
        v = [1]
        for x in roots:
            v = product(v,[-x,1])
        inside,steps,gap = finite.schur(list(map(ball,v)))
        check(inside==sum(abs(x)<1 for x in roots) and dy(gap)>0,'strict Schur comparisons')
    for x in (R(1),R(-1),R(1,(1,-80))):
        rejected(lambda: finite.schur([x,R(1)]),ArithmeticError)


def radial():
    n = 32
    grid = []
    for i in range(n):
        a,b = Q(i,n),Q(i+1,n)
        grid.append(SimpleNamespace(a=ball(a), b=ball(b), E=R(1), J=R(1),
                                    value=R(rng.randrange(-12,12),(1,-3))))
    values = [v.value for v in grid]
    for k in range(4):
        ray = high.means(grid,values,k+1)
        physical = list(return_bounds.physical_mean(grid,k,lambda v:v.value))
        for side in (0,1):
            total = 0
            for i,x in enumerate(values):
                v = edges(x)[side]
                for r in (Q(i),Q(2*i+1,2),Q(i+1)):
                    if r:
                        avg = (total+v*(r**(k+1)-i**(k+1)))/r**(k+1)
                    else:
                        avg = v
                    contains(ray[i],avg,'signed radial mean')
                    contains(physical[i],avg/(k+1),'signed physical mean')
                total += v*((i+1)**(k+1)-i**(k+1))
    for side in (0,1):
        total = 0
        for a,v in zip(high.primitive(grid,values),values,strict=True):
            contains(a,total,'partial primitive')
            total += edges(v)[side]
            contains(a,total,'partial primitive')
    for _ in range(16):
        slopes = [Q(rng.randrange(64),128) for v in grid]
        total = peak = 0
        for i in reversed(range(n)):
            v = grid[i]
            v.y = v.a.union(v.b)
            v.dy = R((1,-5),(1,-12))
            v.by = ball(slopes[i])
            top = ball(1-Q(total,n))
            total += slopes[i]
            v.beta = top.union(ball(1-Q(total,n)))
            peak = max(peak,total/(n-i))
        check(dy(return_bounds.suffix_bound(grid))>=peak,'physical suffix bound')


def positive_step():
    u = 1<<144
    for _ in range(32):
        A = [[rng.randrange(1,u//20) for j in range(5)] for i in range(5)]
        v = [rng.randrange(1,u) for i in range(5)]
        bound = propagate.step(A,v)
        # Exact matrix powers with a scalar infinity-norm remainder.
        r = Q(max(map(sum,A)),u)
        w = v
        total = v[:]
        for k in range(1,33):
            w = [sum(x*y for x,y in zip(row,w,strict=True)) for row in A]
            total = [a+Q(b,u**k*factorial(k)) for a,b in zip(total,w,strict=True)]
        tail = max(v)*r**33/factorial(33)/(1-r/34)
        for a,b in zip(bound,total,strict=True):
            check(a>=b+tail,'positive exponential action')
    rejected(lambda: propagate.step(A,[-1]*5))
    rejected(lambda: propagate.step([[-1]*5]*5,v))
    rejected(lambda: propagate.step([[10*u]*5]*5,v))


def signed_radius():
    # Preserve the entire image of a deliberately inexact constant under
    # negative scaling, including its reversed endpoints.
    for m in (-11,-2,-1,0,1,3):
        for center in (-19,0,7):
            for radius in (1,29):
                left,right = sorted((m*(center-radius),m*(center+radius)))
                p = spatial.Poly([center],[radius])
                for q in (m*p,p*m):
                    check(q.v[0]-q.e[0]<=left<=right<=q.v[0]+q.e[0],
                          'spatial signed radius')
                b = chart.Band([R(center,radius)])
                for q in (m*b,b*m):
                    contains(q.val(0),left,'chart signed radius',right)
                s = m*defects.Series([[center]],radius)
                check(s.rows[0][0]-s.err<=left<=right<=s.rows[0][0]+s.err,
                      'Laurent signed radius')


def projection():
    # Coefficients come from factoring the Legendre generating function
    # into (1-t exp(i theta))^(-1/2) and its conjugate.
    d = lcm(*(k*k-1 for k in range(2,511,2)))
    integral = [d//(1-k*k) if k%2==0 else 0 for k in range(511)]
    central = [comb(2*k,k) for k in range(256)]
    proposed = spatial.moments().tolist()
    for j in range(256):
        weights = [central[k]*central[j-k] for k in range(j+1)]
        den = d << (2*j)
        for k in range(256):
            n = 0 if j%2!=k%2 else sum(w*integral[abs(k+2*h-j)]
                                       for h,w in enumerate(weights))
            q = (2*j+1)*(n*n)<<240
            z = (-1 if n<0 else 1)*int(proposed[k][j])
            check((z-2<0 or ((z-2)*den)**2 < q) and z+2>0 and q<((z+2)*den)**2,
                  'normalized Legendre moments')


def scalar_evolution():
    from flint import arb_mat
    def scalar(v):
        return arb_mat(1,1,[ball(v)])
    for _ in range(16):
        values = [Q(rng.randrange(-100,101),100) for i in range(6)]
        d,h = Q(-2,7),Q(1,8)
        H = evolution.centered(list(map(scalar,values)),scalar(d),ball(h))
        for z in POINTS + [Q(1)]:
            actual = sum(A[0,0]*ball(z**j) for j,A in enumerate(H))
            contains(actual,h*(d+polyval(values,(z+1)/2)),'centered panel')
        p,err,_ = evolution.solve(H,scalar(Q(1)),[evolution.frobenius(m) for m in H],22)
        for sign in (-1,1):
            exponent = h*(sign*d+2*sum(v*(Q(1+sign,2)**(j+1)
                                              -Q(1,2)**(j+1))/(j+1)
                                       for j,v in enumerate(values)))
            low,upper = exponential(exponent)
            contains(evolution.endpoint(p,err,sign)[0,0],low,'scalar panel tail',upper)
    rejected(lambda: evolution.solve([scalar(Q(10))],scalar(Q(1)),[R(10)],2))


def main():
    with ctx.workprec(384):
        conversions()
        signed_radius()
        projection()
        trial_series()
        transport_bounds()
        boxes_grid()
        polynomials()
        constants()
    with ctx.workprec(192):
        temporal_integers()
        spectral_bounds()
    with ctx.workprec(144):
        radial()
        positive_step()
        scalar_evolution()
    print(json.dumps({'checks':checks,'total':sum(checks.values())},sort_keys=True,indent=2))


if __name__=='__main__':
    main()
