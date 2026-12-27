"""Exact alternative RT line solve using ordinary Chebyshev coefficients.

No verifier imports. Input to the mathematical oracle is the coarse table.
The matrix and its radii are read only to compare against this calculation.
"""
import argparse
import ast
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from struct import iter_unpack


ROOT = Path(__file__).resolve().parents[3]
REF = ROOT / 'output/verification/inputs/rt/RefA.dat'
HASH = '5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
T, R = Q(65, 64), Q(5, 4)
NU = Q(722873400, 2**32)
SCALAR = 4, 1, 0, 0
CONFIG = {'primary': (58, 174, (20, 60, 6, 25), 34887, 93297),
          'sharp': (26, 78, (1, 1), 2925, 17355)}
UNIT = 2**72
OUT = 2**50
FINE = 2**40


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def c(k):
    return 2 if k else 1


def ref(path):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == HASH, 'wrong input digest')
    x = raw.decode('ascii').splitlines()
    require(len(x) == 34 and x[:6] == ['mu_MultiField', 'DyadicQ', 'TwoExp -32',
           'coeff 722873400', 'MultiField', 'num_comp 4'], 'header')
    rows = {}
    for j in range(4):
        h = 6 + 7*j
        require(x[h:h+6] == ['Field', 'TwoExp -70', 'off_m 0', 'off_n 0',
                              'num_m 41', 'num_n 101'], 'size')
        data = ast.literal_eval(x[h+6])
        require(len(data) == 41 and all(len(row) == 101 for row in data), 'dimensions')
        for m, row in enumerate(data):
            for n, (a, b) in enumerate(row):
                require(type(a) is type(b) is int, 'integer')
                if a or b:
                    require((m % 2 == (j == 3)) and (j or n % 2), 'parity')
                    require(m or not b, 'complex time axis')
                    require((j+1, m, n, 0) != SCALAR or not a, 'gauge')
                    rows[j+1, m, n] = a, b
                    if m:
                        rows[j+1, -m, n] = a, -b
    return rows


def sector(f, n):
    return 0 if f == 1 else 2*f-3+n % 2


def basis(i):
    return tuple(int(j == i) for j in range(7))


def omega(v):
    """Selected quadratic terms, evaluated BEFORE the reflection reduction."""
    a, b, u, d, e, f, g = v

    def branch(s):
        bp, Bp, cp = u-s*b, u+s*b, e-s*d
        fp, Fp = g-s*f, g+s*f
        H = Q((a-bp-Bp)**2, 4)
        return (H-bp*(a+Bp)+cp*(a+bp-Bp)-fp**2,
                H-2*bp*Bp, bp*Bp-H-fp*Fp, -fp*Bp-Fp*bp)

    plus = branch(1)
    return ((plus[0]-branch(-1)[0])/2, *plus[1:])


def sharp(background, direction):
    a, b, u, d, e, f, g = background
    z, he, ho = direction[:3]
    return ((b-d)*z-(Q(a,2)+e)*he+(b+d)*ho,
            (Q(a,2)-u)*z+(2*b-u-Q(a,2))*(he+ho))


@cache
def doubled(system, i, j):
    v, w = basis(i), basis(j)
    if system == 'sharp':
        values = sharp(w, v)
    else:
        plus = omega(tuple(a+b for a,b in zip(v,w)))
        values = tuple(a-b-c0 for a,b,c0 in zip(plus, omega(v), omega(w)))
    require(all((2*q).denominator == 1 for q in values), 'non-dyadic multiplier')
    return tuple(int(2*q) for q in values)


@cache
def division(system, i):
    a, b, u, d, e, f, g = basis(i)
    return (0, a) if system == 'sharp' else (0, a+(u-b)+(u+b), -a, (g-f)+(g+f))


def divide_x(numerator):
    """Long division of a single T_d by xi, highest degree first."""
    degree, coef = numerator
    require(degree % 2, 'non-odd numerator')
    while degree > 1:
        yield degree-1, 2*coef
        degree -= 2
        coef = -coef
    yield 0, coef


def forcing(table, system, index):
    """Return sparse unscaled Chebyshev coefficients in units of 2^-72."""
    data = defaultdict(lambda: [0,0])
    if index == SCALAR:
        for (f,s,k), pair in table.items():
            if s < 0:
                continue
            for part, val in enumerate(pair):
                if not val:
                    continue
                v = 4*c(k)*val
                # Project the derivative onto odd degrees only on row 1.
                data[f,s,k][part] += (k+1)*v
                for j in range(1 if f == 1 else 0, k, 2 if f == 1 else 1):
                    data[f,s,j][part] += k*c(j)*v
                for row, b in enumerate(division(system, sector(f,k)), 1):
                    if b:
                        for j, u in divide_x((k,b*v)):
                            data[row,s,j][part] += u
        return data

    f, m, n, part = index
    i = sector(f,n)
    for row, b in enumerate(division(system,i), 1):
        if b:
            for j, u in divide_x((n,b*c(n))):
                data[row,m,j][part] += u * NU.numerator * (UNIT//NU.denominator)
    for sign in ((1,-1) if m else (1,)):
        for (g,a,k), (vr,vi) in table.items():
            s = a+sign*m
            if s < 0:
                continue
            if part:
                vr,vi = -sign*vi,sign*vr
            for row, mult in enumerate(doubled(system,i,sector(g,k)),1):
                if not mult:
                    continue
                d = mult*c(n)*c(k)
                # Both terms survive even if the two target degrees coincide.
                for j in (k+n,abs(k-n)):
                    v = data[row,s,j]
                    v[0] += d*vr
                    v[1] += d*vi
    return data


def line(row, s, a):
    """Solve the ORIGINAL triangular system. Return (j, real, imag, den)."""
    A, B = NU.numerator, NU.denominator
    b = s*(B//2)
    d, real, imag = 1, 0, 0
    for j in range(max(a), -1, -2 if row == 1 else -1):
        u,v = a.get(j,(0,0))
        x,y = u*B*d-A*c(j)*real, v*B*d-A*c(j)*imag
        p = A*(j+1)
        z,w = p*x+b*y, p*y-b*x
        h = p*p+b*b
        real = h*real+j*z
        imag = h*imag+j*w
        d *= h
        yield j,z,w,d


@cache
def scale(m,n):
    r = T**m*R**n/UNIT
    return r.numerator,r.denominator


def layout(system):
    M,N,H,L,K = CONFIG[system]
    low, high = [], []
    for f in range(1,len(H)+1):
        for m in range(int(f == 4), M+40, 2):
            for n in (range(1,N+100,2) if f == 1 else range(N+100)):
                dest = low if m<M and n<N else high
                dest.extend((f,m,n,part) for part in range(c(m)))
    require(len(low) == L and len(low)+len(high) == K, 'bad layout')
    return low,low+high


def coefficients(table, system, index):
    """Nonzero entries of the exact column, WITHOUT the identity part."""
    M,N,H,L,K = CONFIG[system]
    src = forcing(table,system,index)
    lines = defaultdict(dict)
    for (row,s,k), (x,y) in src.items():
        if not (x or y):
            continue
        require(s<M+40 and k<N+100, 'support')
        require((row != 1 or k%2) and (row == 4) == s%2, 'forcing parity')
        require(s or not y, 'imaginary zero-frequency source')
        lines[row,s][k] = x,y
    m,n = (0,0) if index==SCALAR else index[1:3]
    w0 = c(m)*c(n)
    for (row,s), vec in lines.items():
        for j,x,y,d in line(row,s,vec):
            num,den = scale(s-m,j-n)
            num *= c(s)
            den *= w0
            for part, u in enumerate((x,y)):
                if u:
                    require(s or part==0,'imaginary zero output')
                    yield (row,s,j,part),u*num,d*den


def discrepancy(table, system, index, rows, slots, candidate):
    H = CONFIG[system][2]
    shifted = list(candidate)
    if index != SCALAR:
        shifted[slots[index]] -= OUT
    total, peak = 0,0
    for coord, n, d in coefficients(table,system,index):
        k = slots[coord]
        error = (abs(n*OUT-d*shifted[k])*FINE+d-1)//d
        peak = max(peak,error)
        total += H[coord[0]-1]*error
        shifted[k] = 0
    for k,val in enumerate(shifted):
        if val:
            peak = max(peak,abs(val)*FINE)
            total += H[rows[k][0]-1]*abs(val)*FINE
    return total,peak


def selection(system):
    M,N,H,_,_ = CONFIG[system]
    for f in range(1,len(H)+1):
        for parity in ((1,) if f==1 else (0,1)):
            a = int(f==4)
            cases = [(a,0,0), (a,1,0), (a+2,0,1), (a+4,8,1),
                     (M-2+a,0,0), (M-2+a,N//2-1,0), (M-2+a,N//2-1,1),
                     (a,N//2-1,0), (a+8,N//4,0)]
            for s,k,b in cases:
                yield f,s,2*k+parity,b
    if system=='primary':
        yield 4,1,0,1


def audit(path, system, table):
    low,rows = layout(system)
    slots = {v:k for k,v in enumerate(rows)}
    L,K = len(low),len(rows)
    matrix = path/system/'operator.i64'
    budgets = path/system/'error.i64'
    require(matrix.stat().st_size == L*K*8 and budgets.stat().st_size == L*8,'file size')
    eta = [z for z, in iter_unpack('<q',budgets.read_bytes())]
    digest = sha256()
    results = []
    with matrix.open('rb') as f:
        for index in selection(system):
            k = slots[index]
            require(k<L and eta[k]>=0,'invalid radius')
            f.seek(k*K*8)
            raw = f.read(K*8)
            require(len(raw)==K*8,'short column')
            digest.update(raw)
            candidate = [z for z, in iter_unpack('<q',raw)]
            total,peak = discrepancy(table,system,index,rows,slots,candidate)
            require(total <= eta[k]*FINE,(index,'column miss',total,eta[k]*FINE,peak))
            results.append([k,*index,total,eta[k]*FINE,peak])
    return dict(system=system, checks=results, rows=K, columns=len(results),
                sampled_matrix_sha256=digest.hexdigest(), error_sha256=sha256(budgets.read_bytes()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, default=ROOT/'tmp/rt-reconstruction')
    parser.add_argument('--only', choices=CONFIG)
    args = parser.parse_args()
    table = ref(REF)
    reports = [audit(args.work,name,table) for name in CONFIG if not args.only or args.only==name]
    print(json.dumps(dict(status='PASS_SAMPLED', ref_sha256=HASH, reports=reports),indent=2))
