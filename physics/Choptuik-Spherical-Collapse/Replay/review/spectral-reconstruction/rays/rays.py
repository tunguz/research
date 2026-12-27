"""Independent RT to optical-ray enclosures. Input is only RefAplusB.dat.xz."""

import argparse
import hashlib
import json
import lzma
import math
from pathlib import Path

import flint
from flint import acb, acb_poly, arb, arb_mat, ctx

ROOT = Path(__file__).resolve().parents[3]
TABLE = ROOT / 'output/verification/inputs/rt/RefAplusB.dat.xz'
PIN = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
M, R = 450, 1350
K, N = 1024, 768
BITS = 224
PREC = 320


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def parse(blob):
    lines = blob.splitlines()
    require(len(lines) == 34 and lines[:3] == [b'mu_MultiField', b'DyadicQ', b'TwoExp -650']
            and lines[3].startswith(b'coeff ') and lines[4:6] == [b'MultiField', b'num_comp 4'],
            'RT file header')
    fields = {}
    for field in range(1, 5):
        off = 6 + (field - 1)*7
        require(lines[off:off+6] == [b'Field', b'TwoExp -650', b'off_m 0', b'off_n 0',
                                     b'num_m 450', b'num_n 1350'], 'field header')
        body = lines[off+6]
        require(body.startswith(b'(((') and body.endswith(b')))'), 'tuples')
        rows = body[3:-3].split(b')),((')
        require(len(rows) == M, 'Fourier modes')
        values = []
        for m, row in enumerate(rows):
            terms = row.split(b'),(')
            require(len(terms) == R, 'radial modes')
            if (m & 1) != (field == 4):
                require(terms.count(b'0,0') == R, 'Fourier parity')
                continue
            coeff = []
            for n, term in enumerate(terms):
                a, b = map(int, term.split(b','))
                if m == 0:
                    require(b == 0, 'complex mean')
                if field == 1 and not n % 2:
                    require(a == b == 0, 'radial parity')
                if field == 4 and m == 1 and n == 0:
                    require(a == 0 and b > 1 << (650-3), 'gauge')
                d = (1 if m == 0 else 2) * (1 if n == 0 else 2)
                coeff.append((a*d, b*d))
            if field in [2, 4]:
                values.append(coeff)
        if values:
            fields[field] = values
    return int(lines[3][6:]), fields


def dyad(a):
    return arb((a, -650))


def trace(field, coeff):
    p = field == 4
    signs = (1, 0, -1, 0) if p else (1, 1, 1, 1)
    z = [acb(0)] * M
    for h, row in enumerate(coeff):
        u, v = zip(*row)
        z[2*h+p] = acb(*(dyad(sum(signs[n % 4]*a for n, a in enumerate(axis))) for axis in (u, v)))
    return z


def phase(ref, fields):
    eps = arb((1, -277))
    nu = dyad(ref) + arb(0, eps)
    a, b = (trace(i, fields[i]) for i in (4, 2))
    clock = nu - b[0].real + arb(0, eps)
    lower = clock - sum(abs(v) for v in b[1:])
    require(lower > arb(24)/100, 'positive time orientation')
    A = acb_poly(a)
    amp1, amp2 = [sum(abs(z)*(arb(m)/2)**k for m, z in enumerate(a)) for k in (1, 2)]

    def axis(t):
        return A(acb(0, t/2).exp()).real + arb(0, eps)

    left, right = arb(1)/4, arb(3)/8
    z = acb(0, (left+right)/4).exp()
    slope = (A.derivative()(z)*z*acb(0, arb(1)/2)).real + amp2/16 + 64*eps
    require(slope < -arb(9)/10 and axis(left) > 0 and axis(right) < 0, 'axis orientation')
    require(right + arb(198)/32 > left + 2*arb.pi(), 'cell coverage')
    for j in range(198):
        require(axis(right + arb(2*j+1)/64) + amp1/64 < 0, 'extra zero')
    for _ in range(278):
        mid = (left + right)/2
        v = axis(mid)
        if v > 0:
            left = mid
        elif v < 0:
            right = mid
        else:
            delta = abs(v) / (-slope)
            left, right = mid - delta, mid + delta
            break
    u = left.union(right)
    phi = u + arb(2).log()/nu
    require(phi.rad() < arb((1, -269)), 'phase resolution')
    c = [nu - acb_poly(b)(acb(0, phi/2 + arb.pi()*i/K).exp()).real + arb(0, eps)
         for i in range(K)]
    require(all(v > lower for v in c), 'clock check')
    return nu, phi, c, dict(root=str(u), phase=str(phi), nu=str(nu), period=str(2*arb.pi()*clock),
                            clock_lower=str(lower.lower()), axis_slope_upper=str(slope.upper()))


def weights(r, nu):
    d = (r + 1/r - 2)/4
    p = 1 - d
    require(p > 0, 'logarithm domain')
    z = 4*d/p**2
    return d, ((r-1/r)/(8*p*nu)).exp(), (1+z).sqrt() + z.sqrt()


def ceil_powers(a, b, count):
    return [-(-a**k // b**k) for k in range(count)]


def budget(nu, fields):
    d, t, b = weights(arb(201)/200, nu)
    require(t < arb(65)/64 and b < arb(5)/4, 'RT ellipse')
    corr = [math.factorial(k)*arb((1, -277))/d**k for k in range(4)]
    r = arb(13)/10
    _, t, b = weights(r, nu)
    require(t < arb(3)/2 and b < arb(131)/100, 'reference ellipse')
    wt, wb = ceil_powers(3, 2, M), ceil_powers(131, 100, R)
    h = N+1
    err, masses = {}, {}
    for field, rows in fields.items():
        cap = dyad(sum(wt[2*j+(field == 4)]*sum((abs(x)+abs(y))*w for (x,y), w in zip(row, wb))
                        for j, row in enumerate(rows)))
        masses[field] = str(cap)
        err[field] = []
        for k in range(4):
            ratio = (1+arb(1)/h)**(2*k)/r
            require(ratio < 1, 'tail ratio')
            interpolation = 4*cap*(2*h*h)**k/r**h/(1-ratio)
            err[field].append(upper_units(corr[k] + interpolation))
    return err, masses


def upper_units(ball):
    m, e = map(int, ball.upper().man_exp())
    return m << (e+BITS) if e+BITS >= 0 else -((-m) >> (-e-BITS))


def box(ball):
    m, e = map(int, ball.mid().man_exp())
    a = m << (e+BITS) if e+BITS >= 0 else m >> (-e-BITS)
    radius = upper_units(abs(ball - arb((a, -BITS))))
    require(radius >= 0, 'negative export radius')
    return a, radius


def pack_scalar(ball):
    a, e = box(ball)
    return [[a], [e]]


def pack_series(matrix, i, err):
    midpoint, errors = [], list(err)
    for j in range(N+1):
        a, u = box(matrix[i,j])
        midpoint.append(a)
        for k in range(4):
            errors[k] += u
            u *= 2*j*j
    return [midpoint, errors]


def cheb(z):
    a = [arb(1), z]
    for n in range(2, R):
        j, p = divmod(n, 2)
        a.append(2*a[j]*a[j+p] - a[p])
    return a


def projection():
    # C_lj = e_l e_j cos(pi*l*j/N)/(2N), e_0=e_N=1, other e=2.
    cosines = [(arb(i)/N).cos_pi() for i in range(2*N)]
    factors = [1]+[2]*(N-1)+[1]
    return arb_mat([[cosines[(i*j)%(2*N)]*(a*b)/(2*N)
                     for j,b in enumerate(factors)] for i,a in enumerate(factors)])


def reconstruct(fields, nu, phi):
    xs = [(1 + (arb(i)/N).cos_pi())/2 for i in range(N+1)]
    basis = arb_mat([cheb((x-1)/(x+1)) for x in xs])
    angles = [(phi-(1+x).log()/nu)/2 for x in xs]
    shifts = [(arb(i)/K).sin_cos_pi() for i in range(2*K)]
    project = projection()
    out = {}
    for field, rows in fields.items():
        parity = int(field == 4)
        modes = list(range(parity, M, 2))
        table = arb_mat([[dyad(z[d]) for z in row] for row in rows for d in [0, 1]])
        radial = basis * table.transpose()
        print('radial', field, flush=True)
        for i, angle in enumerate(angles):
            for m in modes:
                j = m - parity
                s, c = (m*angle).sin_cos()
                a, b = radial[i,j], radial[i,j+1]
                radial[i,j], radial[i,j+1] = c*a - s*b, s*a + c*b
        temporal = arb_mat([[v for m in modes for s,c in [shifts[i*m%(2*K)]] for v in [c,-s]]
                            for i in range(K)])
        sampled = temporal * radial.transpose()
        print('sampled', field, flush=True)
        out[field] = sampled * project
        print('projected', field, flush=True)
    return out


def run(out, jobs):
    ctx.prec, ctx.threads = PREC, jobs
    out.mkdir(parents=True, exist_ok=True)
    blob = lzma.decompress(TABLE.read_bytes())
    require(hashlib.sha256(blob).hexdigest() == PIN, 'raw RT hash')
    ref, fields = parse(blob)
    nu, phi, c, diag = phase(ref, fields)
    print(diag, flush=True)
    err, masses = budget(nu, fields)
    print('analytic charges', err, masses, flush=True)
    matrices = reconstruct(fields, nu, phi)
    digest = hashlib.sha256()
    maximum = {2:[0]*4, 4:[0]*4}
    for i in range(K):
        data = dict(i=i, c=pack_scalar(c[i]), nu=pack_scalar(nu))
        require(data['c'][1] == data['nu'][1] == [1], 'scalar budgets')
        for field in (2,4):
            data['q'+str(field)] = series = pack_series(matrices[field], i, err[field])
            e = series[1]
            require(all(u < 1 << power for u, power in zip(e, [11,30,49,69])), 'ray budgets')
            maximum[field] = list(map(max, maximum[field], e))
        payload = (json.dumps(data, separators=(',',':'))+'\n').encode()
        digest.update(payload)
        (out/f'{i:04d}.json').write_bytes(payload)
        if i == 0:
            print('first knot', maximum, flush=True)
    certificate = dict(table=PIN, precision=PREC, bits=BITS, degree=N, knots=K, c_units=1, nu_units=1,
                       python_flint=flint.__version__, **diag, mass_caps=masses,
                       analytic_units=err, max_units=maximum, sha256=digest.hexdigest())
    print(certificate)
    (out/'certificate.json').write_text(json.dumps(certificate, indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--jobs', type=int, choices=range(1,9), default=1)
    options = parser.parse_args()
    run(options.out, options.jobs)
