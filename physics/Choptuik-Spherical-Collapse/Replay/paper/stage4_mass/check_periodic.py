"""Independent periodic transport check for the Stage 4 mass supplement.

Dependencies: Python 3.10+ and python-flint for exact integer polynomial
and matrix products. All transcendental enclosures and comparisons below
use integer or rational arithmetic. Inputs are the four raw trial arrays
and the certified T interval. The actual-versus-trial edge discrepancies
are hypotheses in the radial comparison.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import gzip
import json

from flint import fmpz_mat, fmpz_poly

ROOT = Path(__file__).resolve().parents[2]
TRIAL = 'plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz'
PERIOD = 'review/spectral-independent/certificate.json'
SCALE = 1 << 68
RAD, TIME = 60, 34
NR, NT, STEPS = 1536, 256, 6144
R0, R1 = Q('1.02e-11'), Q('5.1e-12')
UNIT = 10**36


def require(ok, label):
    if not ok:
        raise ValueError(label)


def ceiling(x, units=UNIT):
    return Q(-(-x*units//1), units)


def floor(x):
    return Q(x*UNIT//1, UNIT)


def show(values):
    return ' '.join(f'{-(-v*10**20//1)}e-20' for v in values)


def parameters():
    def pinned(name, digest):
        data = (ROOT/name).read_bytes()
        require(sha256(data).hexdigest() == digest, name)
        return data

    data = pinned(TRIAL, '97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8')
    record = pinned(PERIOD, 'ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1')
    lo, hi = map(Q, json.loads(record)['T'])
    require(0 < lo < hi, 'T interval')
    raw = json.loads(gzip.decompress(data))
    require(len(raw)==5, 'trial count')
    fields = []
    for a, parity in zip(raw[1:], (1,1,0,0), strict=True):
        require(len(a)==61, 'radial dimension')
        for row in a:
            require(len(row)==69 and all(type(t) is int for t in row), 'temporal coefficients')
            require(not any(row[1-parity::2]), 'parity')
        # The input scale is 2^-64. Reserve two additional binary digits
        # for taking the radial derivative and two for Fourier splitting.
        fields.append([[16*v for v in row] for row in a])
    return fields, lo, hi


def pi_bounds():
    # Machin's identity, alternating sums ending on negative terms.
    def arctan(n):
        u = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(36))
        return u,u+Q(1,73*n**73)
    a,b = arctan(5)
    c,d = arctan(239)
    lo,hi = 16*a-4*d,16*b-4*c
    require(3<lo<hi<4 and hi-lo<Q(1,UNIT), 'pi interval')
    return lo,hi


def radial_derivative(a):
    # d/dxi = -1/4 d/dx, x=1-xi/4. In T'_j, frequencies j-1,
    # j-3, ... have coefficient 2j, except for j at frequency zero.
    result = [[0]*69 for _ in a]
    for j,row in enumerate(a):
        for k in range(j-1,-1,-2):
            factor = -2*j if k else -j
            for h,v in enumerate(row):
                result[k][h] += factor*(v//4)
    return result


def phase_derivative(a):
    return [[0]+[k*row[34+k] for k in range(1,35)]+
            [-k*row[k] for k in range(1,35)] for row in a]


# Signed frequency pair (radial j, temporal k) is coded by 341*j+k.
# Each product has at most 5 factors, hence |k| <= 170. The code is
# injective including both endpoints. Degree offsets add under products.
ORIGIN = 341*RAD+TIME


def lift(a):
    real = [0]*(2*ORIGIN+1)
    imag = [0]*len(real)
    for j,row in enumerate(a):
        for k in range(35):
            for u in ((j,-j) if j else (0,)):
                for v in ((k,-k) if k else (0,)):
                    index = ORIGIN+341*u+v
                    den = (2 if j else 1)*(2 if k else 1)
                    real[index] = row[k]//den
                    if k:
                        imag[index] = (-1 if v>0 else 1)*row[34+k]//den
    return fmpz_poly(real),fmpz_poly(imag),1


def mul(a,b):
    u,v,i = a
    x,y,j = b
    require(i+j<=5,'product support')
    return u*x-v*y,u*y+v*x,i+j


def linear(*terms):
    degree = max(a[2] for c,a in terms)
    # All shift and rescaling factors are integers. Combine signed
    # terms at coefficient level before taking the absolute mass.
    def component(k):
        return sum(a[k].left_shift((degree-a[2])*ORIGIN)*(c*SCALE**(degree-a[2]))
                   for c,a in terms)
    return component(0),component(1),degree


def mass(a):
    return Q(sum(abs(int(v)) for part in a[:2] for v in part), SCALE**a[2])


def residuals(fields, derivatives, frequency):
    w,q,k,a = map(lift,fields)
    dw,dq,dk,da = map(lift,derivatives)
    dt = lift(phase_derivative(fields[0]))
    q2 = mul(q,q)
    q3 = mul(q,q2)
    # Expand each equation independently as a sum of monomials.
    r_q = linear((1,dq),(1,q),(-1,w))
    r_k = linear((1,dk),(1,k),(1,mul(k,k)),(-2,q2),(-2,mul(q2,k)))
    r_a = linear((1,da),(1,a),(-1,mul(a,k)))
    adv = linear((1,dw),(-1,mul(a,dw)),(1,mul(a,w)),(-2,mul(mul(a,k),w)),
                 (-2,mul(a,q3)),(-2,mul(mul(a,k),q3)),(3,mul(mul(a,k),q)))
    # Bound the whole frequency interval by convexity of the l1 norm.
    vals = [mass(x) for x in (r_q,r_k,r_a)]
    ends = []
    for freq in frequency:
        value = linear((freq.numerator,dt),(freq.denominator,adv))
        ends.append(mass(value)/freq.denominator)
    vals.append(max(ends))
    require(max(vals[:3])<R0 and vals[-1]<R1, 'trial residuals')
    print('Radial and transport residuals <=',show(vals),flush=True)


def cosine_table(pi):
    # All required temporal and radial angles are integer multiples of
    # pi/1536. For x=floor(UNIT*j*pi_lower/NR)/UNIT evaluated by the
    # degree-80 polynomial, each integer division costs <1 unit. Previous
    # errors contribute at most sum_{k>=0} 4^(2k)/(2k)! < exp(4) < 81
    # units. The omitted Taylor tail costs <1 unit, phase rounding <2.
    require(4**82*UNIT < factorial(82), 'cosine remainder')
    table = []
    for j in range(NR+1):
        t = (j*pi*UNIT//NR)**2
        s = UNIT
        for k in range(80,1,-2):
            s = UNIT-s*t//(UNIT*UNIT*k*(k-1))
        table.append(s)
    return table+table[-2:0:-1]


def angular(fields, pi):
    # The matrices have signed integer entries. Each entry of their
    # product is an exact dot product of the approximating cosines.
    cos = cosine_table(pi[0])
    period = len(cos)
    radial = fmpz_mat([[cos[(i*j)%period] for j in range(RAD+1)] for i in range(NR+1)])
    temporal = fmpz_mat([[cos[((j if j<=34 else j-34)*i*(NR//NT)
                      -(NR//2 if j>34 else 0))%period] for i in range(NT)] for j in range(69)])
    edges = []
    for c in cos[:NR+1]:
        edges.append((Q(4*(UNIT-c-84),UNIT),Q(4*(UNIT-c+84),UNIT)))
    require(all(x[1]<y[0] for x,y in zip(edges,edges[1:])), 'angle ordering')
    require(edges[0][0]<=0<=edges[0][1] and edges[-1][0]<=8<=edges[-1][1], 'angle endpoints')
    cols = []
    for a in fields:
        values = radial*(fmpz_mat(a)*temporal)
        mx = [max(abs(int(values[i,k])) for k in range(NT)) for i in range(NR+1)]
        # A product of two cosines incurs at most 2d+d^2 < 253/UNIT.
        # Half-period parity controls the omitted last temporal edge.
        total = sum(abs(v) for row in a for v in row)
        mr = sum(i*i*abs(v) for i,row in enumerate(a) for v in row)
        mt = sum((k if k<=34 else k-34)**2*abs(v)
                 for row in a for k,v in enumerate(row))
        allowance = ceiling((pi[1]**2*(Q(mr,NR*NR)+Q(mt,NT*NT))/8+Q(253*total,UNIT))/SCALE)
        cols.append([ceiling(Q(max(x,y),UNIT*UNIT*SCALE))+allowance
                     for x,y in zip(mx,mx[1:])])
    maxima = list(map(max,cols))
    require(all(t<Q(cap) for t,cap in zip(maxima,('.19','.35','.51','.52'))), 'cell bounds')
    print('Angular bounds <=',show(maxima),flush=True)
    return edges,list(zip(*cols))


def exp_interval(x):
    """Positive exponential via Taylor on [0,1], then four squarings."""
    require(0<=x<=16 and factorial(41)>2*UNIT, 'exp domain or tail')
    d = x.denominator*16
    y = x.numerator
    lo = hi = UNIT
    for k in range(40,0,-1):
        lo = UNIT + lo*y//(d*k)
        hi = UNIT - (-hi*y//(d*k))
    hi += 1  # sum of terms starting at degree 41 is <= 2/41!
    for _ in range(4):
        lo = lo*lo//UNIT
        hi = -(-hi*hi//UNIT)
    return Q(lo,UNIT),Q(hi,UNIT)


def mesh(start):
    # The decimal here is only a proposal for the common ratio. The
    # defining inequalities are tested by exact integer exponentiation.
    base = Q('1.00229807805167439544739471958653155')
    top = base+Q(1,10**35)
    require(start*base**STEPS < 8 < start*top**STEPS, 'mesh ratio')
    lines = [(start,start)]
    for i in range(1,STEPS):
        lo,hi = lines[-1]
        lines.append((floor(lo*base),ceiling(hi*top)))
    lines.append((Q(8),Q(8)))
    require(all(x[1]<y[0] for x,y in zip(lines,lines[1:])), 'mesh order')
    return lines


def radial(edges,table):
    start = Q('6e-6')
    face = Q('2e-14')
    # Trial positivity uses the edge bounds in the supplement.
    require(Q('.25')/exp_interval(Q('1.51')*8)[1] > 8*R0
            and (1-face)/exp_interval(Q(8))[1] > 8*R0, 'trial positivity')
    w = Q('1.7e-7')+face+Q('1.901')*start
    z = Q('8.5e-8')+face+start*(w+R0)
    p = Q('1.1e-6')+2*face+start*(Q('1.4')*z+R0*(1+exp_interval(start)[1]))
    prefix, minimum = max(z,p),Q(1)
    grid = mesh(start)
    j = 0
    for (l,L),(r,R) in zip(grid,grid[1:]):
        # Every angular cell with possible nonempty closed intersection.
        while edges[j+1][1] < l:
            j += 1
        k = j
        while k+1 < NR and edges[k+1][0] <= R:
            k += 1
        Qm,q,k0,slope = map(max, zip(*table[j:k+1]))
        q = min(Q('.35'), q+Q('.001'))
        K = min(Q('.51'), k0+Q('.002'))
        A = max(0,2*K-1)
        B = max(3*K,6*(1+K)*q*q)
        G = max((1+K)*(2*Qm+3*q),Q('1.1')*(Qm+slope+2*(1+K)*q**3+3*K*q))
        h = R-l
        e = exp_interval(R)[1]
        speed = max(exp_interval(Q('.49')*l)[0],exp_interval(Q('.75')*l)[0]/Q('1.23'))-1
        require(speed>0 and h>=r-L>0,'radial cell')
        # Eliminate the affine cell inequalities by carrying the constant
        # and linear response to the as-yet unknown upper bound on w.
        z0,z1 = z+h*R0,h
        p0,p1 = p+h*(R0*(1+e)+4*q*z0),h*4*q*z1
        loss = h*(A+B*z1+G*p1)/speed
        minimum = min(minimum, 1-loss)
        require(loss < Q('.0002'), 'Volterra denominator')
        w = ceiling((speed*w+h*(B*z0+G*p0+R1*e))/(speed*(1-loss)))
        p = ceiling(p0+p1*w)
        prefix = max(prefix,p,z0+z1*w)
        # The unknown width lies in [r-L,R-l]. Use opposite endpoints
        # for damping and forcing. This keeps all terms nonnegative.
        damp = 1/exp_interval(r-L)[0]
        gain = 1-1/exp_interval(h)[1]
        z = ceiling(damp*z+gain*(w+R0))
    require(w<Q('.000298') and prefix<Q('.00035') and minimum>Q('.9998'),
            'endpoint or bootstrap')
    print('Transport w, z, P, prefix, denominator loss <=',show((w,z,p,prefix,1-minimum)))
    return w,z,p


def harmonic(fields,frequency,errs):
    # At xi=8 the Chebyshev argument is -1. Use a separate Euclidean
    # bound on each real cosine/sine pair using only integer square roots.
    def amplitudes(a):
        row = [sum(col[::2])-sum(col[1::2]) for col in zip(*a)]
        upper = [Q(abs(row[0]),SCALE)]
        for k in range(1,35):
            square = row[k]**2 + row[34+k]**2
            root = isqrt(square*UNIT*UNIT)
            upper.append(Q(root+int(root*root<square*UNIT*UNIT),UNIT*SCALE))
        return upper

    w,z,p = errs
    a,b,c,d = map(amplitudes, fields)
    g,gp = a[1],a[1]*frequency[1]
    rest = sum(a)-g
    require(g<Q('.00253') and gp<Q('.0047') and rest<Q('3.7e-8'), 'harmonic')
    require(1-Q('1.1')*p>0, 'metric denominator')
    q = z+sum(b)
    k = (1+sum(c))*exp_interval(p)[1]-1
    speed = sum(d)/(1-Q('1.1')*p)
    require(q<Q('.002') and k<Q('.00032') and speed<Q('.00055'), 'cut at eight')
    print('Harmonic, derivative, remainder, actual q, k, a <=',show((g,gp,rest,q,k,speed)))


def main():
    fields,t0,t1 = parameters()
    pi = pi_bounds()
    frequency = floor(pi[0]/t1),ceiling(pi[1]/t0)
    derivatives = [radial_derivative(a) for a in fields]
    residuals(fields, derivatives, frequency)
    edges,table = angular(fields[:3]+derivatives[:1], pi)
    harmonic(fields,frequency,radial(edges,table))
    print('PASS conditional on T, the actual edge and face hypotheses and the analytical comparison.')


if __name__ == '__main__':
    main()
