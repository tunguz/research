"""Independent optical turn from the RT dyadics. Only the run() adapter uses Arb."""
from __future__ import annotations

import hashlib
import json
import lzma
import math
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / "output/verification/inputs/rt/RefAplusB.dat.xz"
RAW_SHA256 = "db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9"
DEN = 1 << 650
EPS = Q(1, 1 << 277)
GRID = 1 << 384


def need(condition, label):
    if not condition:
        raise ValueError(label)


def parse(data):
    rows = data.splitlines()
    need(len(rows) == 34 and rows[:3] == [b'mu_MultiField', b'DyadicQ', b'TwoExp -650']
         and rows[3].startswith(b'coeff ') and rows[4:6] == [b'MultiField', b'num_comp 4'],
         'not the RT dyadic table')
    result = {(0, 0, 0): (int(rows[3][6:]), 0)}
    for field in range(1, 5):
        last = 5 + 7 * field
        need(rows[last-6:last] == [b'Field', b'TwoExp -650', b'off_m 0', b'off_n 0',
                                   b'num_m 450', b'num_n 1350'], 'field header')
        block = rows[last]
        need(block.startswith(b'(((') and block.endswith(b')))'), 'field framing')
        modes = block[3:-3].split(b')),((')
        need(len(modes) == 450, 'time modes')
        for m, row in enumerate(modes):
            radial = row.split(b'),(')
            need(len(radial) == 1350, 'radial modes')
            for j, term in enumerate(radial):
                if term == b'0,0':
                    continue
                a, b = map(int, term.split(b','))
                need(m % 2 == int(field == 4) and (field != 1 or j % 2 == 1)
                     and (m != 0 or b == 0), 'RT parity or reality')
                if field in (2, 4):
                    result[field, m, j] = (a, b)
    need(result[4, 1, 0][0] == 0, 'RT Fourier gauge')
    return result


def read(path=REFERENCE):
    p = Path(path)
    data = lzma.decompress(p.read_bytes()) if p.suffix == '.xz' else p.read_bytes()
    need(hashlib.sha256(data).hexdigest() == RAW_SHA256, 'RT table identity')
    return parse(data)


def traces(raw):
    # Exact radial reduction: xi = +1 for the cone, xi = 0 on the axis.
    axis, cone = {}, {}
    for (field, m, j), (a, b) in raw.items():
        if not field:
            continue
        fac = (1 + bool(j)) * (1 + bool(m))
        if field == 4:
            fac *= (1, 0, -1, 0)[j % 4]
        acc = axis if field == 4 else cone
        r, i = acc.get(m, (0, 0))
        acc[m] = r + fac*a, i + fac*b
    return axis, cone


def exponential(u):
    """u is an integer in units of GRID^-1. Return fixed-point exp(i*u/2)."""
    need(0 <= u <= 8*GRID, 'argument out of range')
    a = t = GRID
    b = 0
    # Quantise the magnitude of each Taylor term downwards. See phase.md.
    for k in range(1, 129):
        t = t*u // (2*GRID*k)
        signed = -t if k & 2 else t
        if k & 1:
            b += signed
        else:
            a += signed
    return a, b


def trig_point(modes, u):
    """Exact rational centers before charging quantisation and RT errors."""
    a, b = exponential(u)
    c, s = GRID, 0
    total = deriv = 0
    for m in range(450):
        if m in modes:
            p, q = modes[m]
            total += c*p - s*q
            deriv -= m*(s*p + c*q)
        c, s = (c*a - s*b)//GRID, (c*b + s*a)//GRID
    return Q(total, DEN*GRID), Q(deriv, 2*DEN*GRID)


def mass(modes, order):
    return Q(sum((abs(a)+abs(b))*m**order for m, (a,b) in modes.items()), DEN << order)


def constants():
    # Alternating sums for Machin, positive atanh series for log(2).
    def atan(n):
        hi = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(91))
        return hi - Q(1, 183*n**183), hi
    a, b = atan(5)
    c, d = atan(239)
    log2 = sum(Q(2, (2*k+1)*3**(2*k+1)) for k in range(140))
    return (16*a - 4*d, 16*b - 4*c), (log2, log2 + Q(9, 4*281*3**281))


def certify(raw):
    axis, cone = traces(raw)
    need(4**129 * GRID < math.factorial(129), 'Taylor tail')
    # At all m <= 449 the complex power error is <2^24/GRID.
    need(128*3**4 + 1 < (1 << 14) and (1 << 24) * 2 < GRID
         and 450*((1 << 14)*2 + 2) < (1 << 24),
         'power error budget')
    cost = Q(1 << 24, GRID)
    m0, m1, m2 = (mass(axis, k) for k in range(3))
    e0, e1 = EPS + m0*cost, 64*EPS + m1*cost
    pi, log2 = constants()
    center = Q(raw[0, 0, 0][0], DEN)
    nu = center - EPS, center + EPS
    mean = Q(cone[0][0], DEN)
    speed_min = nu[0] - mean - (mass(cone, 0) - abs(mean)) - EPS
    need(speed_min > 0, 'cone clock not increasing')
    T = (2*pi[0]*(nu[0]-mean-EPS), 2*pi[1]*(nu[1]-mean+EPS))

    left, right = GRID//4, 3*GRID//8
    derivative = trig_point(axis, (left+right)//2)[1] + e1 + m2*Q(right-left, 2*GRID)
    need(derivative < 0, 'non-degeneracy')
    need(trig_point(axis, left)[0] > e0 and trig_point(axis, right)[0] < -e0,
         'bracket signs')
    # Exclude all other zeroes in this optical half-turn. At the far endpoint
    # round the number of cells up, including the cell containing 1/4 + 2*pi.
    cells = math.ceil(16*(Q(1, 4) + 2*pi[1]))
    remainder = max(trig_point(axis, (2*i+1)*GRID//32)[0] for i in range(6, cells))
    remainder += e0 + m1/32
    need(remainder < 0, 'sign after the axis zero')
    # An unresolved sign gives an enclosure via the derivative bound.
    for _ in range(280):
        mid = (left+right)//2
        f = trig_point(axis, mid)[0]
        if f > e0:
            left = mid
        elif f < -e0:
            right = mid
        else:
            radius = math.ceil(GRID*(abs(f)+e0)/(-derivative))
            left, right = max(left, mid-radius), min(right, mid+radius)
            break
    u = Q(left, GRID), Q(right, GRID)
    phase = u[0] + log2[0]/nu[1], u[1] + log2[1]/nu[0]
    need(0 < phase[1] - phase[0] < Q(1, 1 << 270), 'phase enclosure')
    return dict(nu=nu, T=T, phi=phase, axis_turn=u, clock_floor=speed_min,
                axis_derivative_upper=derivative, post_bracket_upper=remainder)


def run(raw=None):
    """Return Arb balls for (nu, T, phi) at the caller's working precision."""
    from flint import arb, ctx
    need(ctx.prec >= 320, 'please set flint.ctx.prec >= 320')
    result = certify(read() if raw is None else raw)

    def ball(bounds):
        x, y = (arb(q.numerator) / q.denominator for q in bounds)
        return x.union(y)
    return tuple(ball(result[k]) for k in ('nu', 'T', 'phi'))


def display(result, digits=90):
    def dec(q, up):
        a = q*10**digits
        n = math.ceil(a) if up else math.floor(a)
        return ('-' if n < 0 else '') + str(abs(n)//10**digits) + '.' + str(abs(n)%10**digits).zfill(digits)
    return {key: [dec(v[0], False), dec(v[1], True)] if isinstance(v, tuple)
            else dec(v, key.endswith('_upper')) for key, v in result.items()}


if __name__ == '__main__':
    print(json.dumps(display(certify(read())), indent=2))
