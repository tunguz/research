"""Second evaluation of both RT jets at x=0,1/2,1 and synthetic controls."""
import argparse
import hashlib
import json
import lzma
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import random
import re

import build as b

UNIT = 1 << 380
RAY = 1 << 320


def check(test, message):
    if not test:
        raise AssertionError(message)


def angular(x, nu, phi):
    """Approximate exp(i*m*t/2) independently by sequential complex powers."""
    z = x/(2+x)
    logpart = 2*sum(z**k/k for k in range(1, 330, 2))
    check(0 <= z <= F(1, 3) and nu >= F(1, 10), 'log range')
    check(2*z**331/(331*(1-z*z)) < F(1, 1 << 400), 'log tail')
    # The angle has error < 2/UNIT. The Taylor remainder is < 1/UNIT.
    u = (phi-logpart/nu)*UNIT//2
    check(abs(u) <= 4*UNIT and UNIT*4**161 < factorial(161), 'trig tail')
    terms = [u**k * UNIT // (factorial(k) * UNIT**k) for k in range(161)]
    a = sum(terms[::4]) - sum(terms[2::4])
    d = sum(terms[1::4]) - sum(terms[3::4])
    # Absolute complex error <= 256/UNIT. Each new power adds <= 514/UNIT.
    c, s = UNIT, 0
    powers = []
    for m in range(450):
        check(c*c+s*s <= 4*UNIT**2, 'power overflow')
        powers.append((c, s))
        c, s = (c*a-s*d)//UNIT, (s*a+c*d)//UNIT
    return powers


def basis(x, n):
    """Columns j carry b^j T_j and its first three ordinary y derivatives."""
    a, d = x.as_integer_ratio()
    p = [[1, a], [0, d], [0, 0], [0, 0]]
    for j in range(2, n):
        for k in range(4):
            t = 2*a*p[k][j-1] - d*d*p[k][j-2]
            if k:
                t += 2*k*d*p[k-1][j-1]
            p[k].append(t)
    for j in range(n):
        for col in p:
            col[j] *= d**(n-1-j)
    return p, d**(n-1)


def chain(row, vectors, denom, x):
    f, g, h, l = [F(sum(ai*bi for ai, bi in zip(row, v, strict=True)), denom)
                  for v in vectors]
    v, w, y = (2/(1+x)**2, -4/(1+x)**3, 12/(1+x)**4)
    return [f, v*g, v*v*h+w*g, v**3*l+3*v*w*h+y*g]


def recompute(x, fields, payload):
    nu, phi = (F(payload[key][0], RAY) for key in ('nu', 'phi'))
    powers = angular(x, nu, phi)
    vectors, denom = basis((x-1)/(x+1), 1350)
    probe, _ = basis(2*x-1, 1025)
    for key, modes in fields.items():
        result = [0]*4
        mass = [0]*4
        for m, (a, b_imag) in modes.items():
            row = chain(a, vectors, denom, x)
            imag = chain(b_imag, vectors, denom, x)
            c, s = powers[m]
            # The kth derivative of the pure time factor is its value times
            # the falling factorial of -i*m/(2*nu) divided by (1+x)^k.
            w = -m/(2*nu)
            r, t = F(1), F(0)
            for j in range(4):
                for k in range(j, 4):
                    u, v = row[k-j], imag[k-j]
                    re = comb(k, j)*(r*u-t*v)
                    im = comb(k, j)*(r*v+t*u)
                    result[k] += re*c-im*s
                    mass[k] += abs(re)+abs(im)
                r, t = (-j*r-w*t)/(1+x), (w*r-j*t)/(1+x)
        values, errors = payload[key]
        for k in range(4):
            mid = (1 << k)*sum(q*v for q, v in zip(probe[k], values, strict=True))
            gap = abs(result[k]*RAY/(UNIT << 650)-mid)
            upper = gap + mass[k]*RAY*450*514/(UNIT << 650)
            check(upper <= errors[k], f'jet mismatch at {x}, {key}, {k}')


def independent_rows():
    lines = lzma.decompress(b.TABLE.read_bytes()).splitlines()
    data = {}
    for which, line in [('q2', lines[19]), ('q4', lines[33])]:
        pairs = re.findall(rb'\((-?\d+),(-?\d+)\)', line)
        check(len(pairs) == 450*1350, 'shape')
        modes = {}
        for m in range(450):
            row = pairs[1350*m:1350*(m+1)]
            if all(t == (b'0', b'0') for t in row):
                continue
            modes[m] = [[(2 if m else 1)*(2 if j else 1)*int(val[index])
                         for j, val in enumerate(row)] for index in [0, 1]]
        data[which] = modes
    return data


def synthetic():
    gen = random.Random(6223)
    for _ in range(1024):
        l, h = sorted(gen.randrange(-3*b.Q, 3*b.Q) for _ in range(2))
        p, q = sorted(gen.randrange(-3*b.Q, 3*b.Q) for _ in range(2))
        w = gen.randrange(-100000, 0)
        check(b.times((l, h), w) == (w*h, w*l), 'signed scalar')
        corners = [F(i*j, b.Q) for i in (l, h) for j in (p, q)]
        low, high = b.mul((l, h), (p, q))
        check(low <= min(corners) < low+1 and high-1 < max(corners) <= high,
              'corner extrema')
    for bad in (lambda: b.inv((-1, 2)), lambda: b.box(2, 1),
                lambda: b.log_one_plus((0, b.Q+1)),
                lambda: b.series((0, 4*b.Q+1), True),
                lambda: b.package([], [], [0]*4)):
        try:
            bad()
        except ArithmeticError:
            continue
        raise AssertionError('invalid input accepted')
    # Manufactured single modes include both endpoint normalizations.
    deg = b.DEG
    try:
        b.DEG = n = 32
        cosine = b.cosines()
        mirror = cosine + cosine[-2:0:-1]
        for m in range(n+1):
            samples = [b.times(mirror[(m*j) % (2*n)], -3) for j in range(n+1)]
            p, _ = b.package(samples, cosine, [0]*4)
            check(p == [-3*RAY if i == m else 0 for i in range(n+1)], 'DCT-I')
    finally:
        b.DEG = deg


def main(directory):
    synthetic()
    cert = (directory/'certificate.json').read_bytes()
    check(cert == Path(__file__).with_name('certificate.json').read_bytes(), 'rerun')
    raw = (directory/'rays.json').read_bytes()
    check(hashlib.sha256(raw).hexdigest() == json.loads(cert)['sha256'], 'rays pin')
    payload = json.loads(raw)
    # Check every 40-place decimal endpoint in the proof supplement.
    lower = {
        'T':   '1.7227262011139106749857559727881918622210',
        'nu':  '0.1683070789634499695101349790428574207210',
        'phi': '4.4219874778161759380075709027270345634930',
        'rho': '0.3473214476856493752735204234824907549412',
    }
    for key, lo in lower.items():
        c, e = payload[key]
        check(F(lo) <= F(c-e, RAY) <= F(c+e, RAY) <= F(lo)+F(1, 10**40), key)
    bounds = ['4.489e-79', '3.138e-73', '3.949e-67', '5.915e-61']
    for key in ('q2', 'q4'):
        for e, cap in zip(payload[key][1], bounds, strict=True):
            check(0 <= F(e, RAY) <= F(cap), key)
    data = independent_rows()
    for x in (F(0), F(1, 2), F(1)):
        recompute(x, data, payload)
    print('PASS rays, 24 jet enclosures, 33 DCT modes, 1024 signed products and 5 rejections')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    main(parser.parse_args().out)
