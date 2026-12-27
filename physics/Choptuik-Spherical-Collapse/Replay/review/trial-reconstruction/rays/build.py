"""True-turn RT rays, using only directed integer operations from raw dyadics."""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from multiprocessing import get_context
from pathlib import Path
import argparse
import json
import lzma

ROOT = Path(__file__).resolve().parents[3]
TABLE = ROOT/'output/verification/inputs/rt/RefAplusB.dat.xz'
PIN = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
BITS, EXPORT, DEG = 400, 320, 1024
Q, S = 1 << BITS, 1 << EXPORT
D, EPS = 1 << 650, F(1, 1 << 277)
ONE, ZERO = (Q, Q), (0, 0)


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def ceil(a, b):
    require(b > 0, 'denominator')
    return -((-a)//b)


def box(x, y=None):
    y = x if y is None else y
    require(x <= y, 'reversed')
    return x*Q//1, -((-y*Q)//1)


def enlarge(x, r):
    return x[0]-r, x[1]+r


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def times(x, n):
    return (n*x[0], n*x[1]) if n >= 0 else (n*x[1], n*x[0])


def mul(x, y):
    z = (x[0]*y[0], x[1]*y[1], x[0]*y[1], x[1]*y[0])
    return min(z) >> BITS, -((-max(z)) >> BITS)


def inv(x):
    require(x[0] > 0, 'inverse at zero')
    return Q*Q//x[1], ceil(Q*Q, x[0])


def divn(x, n):
    return x[0]//n, ceil(x[1], n)


def mag(x):
    return max(-x[0], x[1])


def pi():
    def arc(n):
        s = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(100))
        return box(s, s+F(1, 201*n**201))
    return sub(times(arc(5), 16), times(arc(239), 4))


def log_one_plus(x):
    require(0 <= x[0] <= x[1] <= Q, 'log argument')
    z = mul(x, inv(add(times(ONE, 2), x)))
    zz = mul(z, z)
    y = z
    s = ZERO
    for j in range(145):
        s = add(s, divn(y, 2*j+1))
        y = mul(y, zz)
    # 2*z^291/(291*(1-z*z)), z <= 1/3.
    return add(times(s, 2), (0, ceil(9*Q, 4*291*3**291)))


def series(x, imag):
    require(mag(x) <= 4*Q, 'series range')
    real, y, t = ONE, ZERO, ONE
    for j in range(1, 161):
        t = divn(mul(t, x), j)
        if not imag or j%4 == 0:
            real = add(real, t)
        elif j%4 == 2:
            real = sub(real, t)
        elif j%4 == 1:
            y = add(y, t)
        else:
            y = sub(y, t)
    # The scalar exp case uses a factor 81 > exp(4).
    r = ceil(81*Q*4**161, factorial(161))
    return enlarge(real, r), enlarge(y, r)


def exponential(x):
    return series(x, False)[0]


def harmonics(angle):
    powers = [(ONE, ZERO), series(angle, True)]
    for j in range(2, 450):
        a, b = powers[j//2]
        c, d = powers[j-j//2]
        powers.append((sub(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c))))
    return powers


def read():
    """Check the raw dimensions and reference symmetries, then scale the modes."""
    raw = lzma.decompress(TABLE.read_bytes())
    require(sha256(raw).hexdigest() == PIN, 'refined RT digest')
    lines = raw.splitlines()
    require(len(lines) == 34 and lines[:3] == [b'mu_MultiField', b'DyadicQ', b'TwoExp -650']
            and lines[3].startswith(b'coeff ') and lines[4:6] == [b'MultiField', b'num_comp 4'],
            'header')
    fields = {}
    for i in range(1, 5):
        j = 6+7*(i-1)
        require(lines[j:j+6] == [b'Field', b'TwoExp -650', b'off_m 0', b'off_n 0',
                                b'num_m 450', b'num_n 1350'], 'dimensions')
        val = lines[j+6]
        require(val.startswith(b'(((') and val.endswith(b')))'), 'shape')
        rows = val[3:-3].split(b')),((')
        require(len(rows) == 450, 'time width')
        keep = {}
        for m, row in enumerate(rows):
            pairs = row.split(b'),(')
            require(len(pairs) == 1350, 'space width')
            if m%2 != (i == 4):
                require(all(p == b'0,0' for p in pairs), 'Fourier parity')
                continue
            if m == 0:
                require(all(p.endswith(b',0') for p in pairs), 'real Fourier mean')
            if i == 1:
                require(all(p == b'0,0' for p in pairs[::2]), 'radial parity')
            if i == 3 or i == 1:
                continue
            t = []
            for n, pair in enumerate(pairs):
                a, b = map(int, pair.split(b','))
                require(m > 0 or b == 0, 'imaginary mean')
                if i == 4 and m == 1 and n == 0:
                    require(a == 0 and 8*b > D, 'gauge')
                scale = (1+(m != 0))*(1+(n != 0))
                t.append((a*scale, b*scale))
            keep[m] = t
        if keep:
            fields[i] = keep
    return F(int(lines[3][6:]), D), fields


def traces(fields):
    out = []
    for i in (2, 4):
        z = {}
        for m, row in fields[i].items():
            if i == 2:
                a, b = map(sum, zip(*row))
            else:
                a, b = (sum(v[0::4])-sum(v[2::4]) for v in zip(*row))
            z[m] = (a, b)
        out.append(z)
    return out


def axis(z, t, derivative=False):
    pt = harmonics(divn((t, t), 2))
    s = ZERO
    for m, (a, b) in z.items():
        c, d = pt[m]
        if derivative:
            s = add(s, times(add(times(d, a), times(c, b)), -m))
        else:
            s = add(s, sub(times(c, a), times(d, b)))
    return divn(s, D*(1+derivative))


def phase(nu0, fields):
    """Cap the clock, exclude extra zeros, and isolate the decreasing trace."""
    B, A = traces(fields)
    nu = box(nu0-EPS, nu0+EPS)
    mean = nu0-F(B[0][0], D)
    floor = mean-2*EPS-F(sum(abs(a)+abs(b) for m, (a, b) in B.items() if m), D)
    require(floor > F('.240788'), 'clock lower')
    length = times(pi(), 2)
    T = mul(length, box(mean-2*EPS, mean+2*EPS))
    rho = exponential(times(mul(length, nu), -1))
    m1 = ceil(sum((abs(a)+abs(b))*m for m, (a, b) in A.items())*Q, 2*D)
    m2 = ceil(sum((abs(a)+abs(b))*m*m for m, (a, b) in A.items())*Q, 4*D)
    u, v = Q//4, 3*Q//8
    e = Q >> 277
    slope = axis(A, (u+v)//2, True)[1]+ceil(m2, 16)+64*e
    require(F(slope, Q) < F('-.978767'), 'axis slope')
    require(axis(A, u)[0] > e and axis(A, v)[1] < -e, 'axis signs')
    count = ceil(32*(u+length[1]-v), Q)
    before = max(axis(A, v+(2*i+1)*(Q//64))[1] for i in range(count))+ceil(m1, 64)+e
    require(F(before, Q) < F('-.022374'), 'other half-period zeros')
    while v-u > 1:
        t = (u+v)//2
        x = enlarge(axis(A, t), e)
        if x[0] > 0:
            u = t
        elif x[1] < 0:
            v = t
        else:
            err = ceil(mag(x)*Q, -slope)
            u, v = max(u, t-err), min(v, t+err)
            break
    phi = add((u, v), mul(log_one_plus(ONE), inv(nu)))
    require(0 <= v-u and phi[1]-phi[0] < (Q >> 270), 'launch resolution')
    check = dict(axis=[u, v], slope=slope, clock_floor=str(floor),
                 complementary_cells=count, negative_ceiling=before)
    return dict(nu=nu, T=T, rho=rho, phi=phi), check


def ellipse(r, nu, t, b):
    d = (r+1/r-2)/4
    p = 1-d
    arg = (r-1/r)/(8*p*F(nu[0], Q))
    require(p > 0 and F(exponential(box(arg))[1], Q) < t, 'ellipse time')
    require(4*d/p**2 < ((b-1/b)/2)**2, 'ellipse radial')
    return d


def weighted(fields, nu):
    """Ellipse bounds for finite-table interpolation and the RT correction."""
    d = ellipse(F(201, 200), nu, F(65, 64), F(5, 4))
    r = F(13, 10)
    ellipse(r, nu, F(3, 2), F(131, 100))
    wm = [ceil(3**j, 2**j) for j in range(450)]
    wn = [ceil(131**j, 100**j) for j in range(1350)]
    out = {}
    for i, z in fields.items():
        total = sum(wm[m]*sum(w*(abs(a)+abs(b)) for w, (a, b) in zip(wn, row, strict=True))
                    for m, row in z.items())
        M = F(total, D)
        h = DEG+1
        charges = []
        for k in range(4):
            q = F(h+1, h)**(2*k)/r
            require(0 < q < 1, 'tail ratio')
            cost = 4*M*(2*h*h)**k/(r**h*(1-q))+factorial(k)*EPS/d**k
            charges.append(-((-cost*S)//1))
        out[i] = dict(cap=str(M), charges=charges)
    return out


def compress(fields):
    """Round the coefficients to 320 bits and charge the exact lost L1 mass."""
    data = []
    for i in (2, 4):
        rows = []
        error = 0
        for m, row in fields[i].items():
            x, y = [], []
            for a, b in row:
                u, v = (a*S+D//2)//D, (b*S+D//2)//D
                error += abs(a*S-u*D)+abs(b*S-v*D)
                x.append(u)
                y.append(v)
            while x and not (x[-1] or y[-1]):
                x.pop()
                y.pop()
            if x:
                rows.append((m, x, y, sum(map(abs, x))+sum(map(abs, y))))
        data.append((rows, ceil(error*Q, D*S)))
    return data


def cosines():
    P = pi()
    table = [series(divn(times(P, j), DEG), True)[0] for j in range(DEG+1)]
    return [(max(-Q, a), min(Q, b)) for a, b in table]


def expand(x, n):
    v = [ONE, x]
    for i in range(2, n):
        a, b = divmod(i, 2)
        v.append(sub(times(mul(v[a], v[a+b]), 2), v[b]))
    return v


def worker(j):
    """Evaluate only the finite reference at the jth node, at true nu and phi."""
    nu, phi, cos, rows = SHARED
    x = divn(add(ONE, cos[j]), 2)
    t = sub(phi, mul(log_one_plus(x), inv(nu)))
    y = mul(sub(x, ONE), inv(add(x, ONE)))
    harmon = harmonics(divn(t, 2))
    P = expand(y, 1350)
    midpoint = [(a+b)//2 for a, b in P]
    radius = max(b-c for (a, b), c in zip(P, midpoint, strict=True))
    result = []
    for records, e in rows:
        total = ZERO
        radial_mass = 0
        for m, aa, bb, mass in records:
            c, d = harmon[m]
            require(len(aa) == len(bb) <= len(midpoint), 'radial truncation')
            a = sum(map(int.__mul__, aa, midpoint))
            b = sum(map(int.__mul__, bb, midpoint))
            total = add(total, sub(times(c, a), times(d, b)))
            radial_mass += mass
        # The true sine and cosine factors each have absolute value <= 1.
        r = radius*radial_mass
        result.append(enlarge(divn(total, Q*S), ceil(r, S)+e))
    return result


def package(samples, cos, init):
    """Integer DCT-I, paying node, cosine and rounding charges in C^0 to C^3."""
    require(len(samples) == len(cos) == DEG+1, 'incomplete DCT')
    mid = [(a+b)//2 for a, b in samples]
    r = sum((b-z)*(1 if j in (0, DEG) else 2)
            for j, ((a, b), z) in enumerate(zip(samples, mid, strict=True)))
    cosmid = [(a+b)//2 for a, b in cos]
    rad = max(b-z for (a, b), z in zip(cos, cosmid, strict=True))
    r += ceil(rad*sum(abs(t)*(1 if j in (0, DEG) else 2) for j, t in enumerate(mid)), Q)
    v = [(1 if j in (0, DEG) else 2)*t for j, t in enumerate(mid)]
    wave = cosmid+cosmid[-2:0:-1]
    p = []
    errors = list(init)
    for k in range(DEG+1):
        q = sum(y*wave[(k*j)%(2*DEG)] for j, y in enumerate(v))
        d = DEG*(2 if k in (0, DEG) else 1)
        a = (q*S+d*Q*Q//2)//(d*Q*Q)
        charge = ceil(abs(q*S-a*d*Q*Q)+r*Q*S, d*Q*Q)
        p.append(a)
        for i in range(4):
            errors[i] += charge*(2*k*k)**i
    return [p, errors]


def encode(t):
    a, b = t
    c = (a+b)*S//(2*Q)
    return [c, ceil(max(c*Q-a*S, b*S-c*Q), Q)]


def build(out, jobs):
    global SHARED
    require(jobs > 0, 'worker count')
    out.mkdir(exist_ok=True, parents=True)
    nu0, fields = read()
    params, check = phase(nu0, fields)
    print('phase enclosed', check['complementary_cells'], flush=True)
    tail = weighted(fields, params['nu'])
    rows = compress(fields)
    cos = cosines()
    SHARED = params['nu'], params['phi'], cos, rows
    print('synthesizing', list(len(x) for x, y in rows), flush=True)
    if jobs == 1:
        samples = list(map(worker, range(DEG+1)))
    else:
        with get_context('fork').Pool(jobs) as workers:
            samples = workers.map(worker, range(DEG+1), chunksize=8)
    result = {k: encode(v) for k, v in params.items()}
    for i, s in zip((2, 4), zip(*samples), strict=True):
        result['q'+str(i)] = packet = package(s, cos, tail[i]['charges'])
        print(i, [v/S for v in packet[1]], flush=True)
    raw = (json.dumps(result, sort_keys=True, separators=(',', ':'))+'\n').encode()
    (out/'rays.json').write_bytes(raw)
    certificate = dict(reference=PIN, bits=BITS, export=EXPORT, degree=DEG, phase=check,
                       weights=tail, sha256=sha256(raw).hexdigest(),
                       scalars={k: result[k] for k in params},
                       max_errors=[max(a, b) for a, b in zip(result['q2'][1], result['q4'][1])])
    (out/'certificate.json').write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--out', type=Path, required=True)
    build(**vars(p.parse_args()))
