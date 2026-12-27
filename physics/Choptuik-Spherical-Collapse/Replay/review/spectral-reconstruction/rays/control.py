"""Check delivered rays at x=0,1/2,1 by direct synthesis of third-order jets."""

import argparse
import hashlib
import json
import lzma
import math
import re
from pathlib import Path

from flint import acb, arb, ctx

DATA = Path(__file__).resolve().parents[3] / 'output/verification/inputs/rt/RefAplusB.dat.xz'
INPUT_SHA = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
KNOTS = 1024
DEGREE = 768


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def read():
    src = lzma.decompress(DATA.read_bytes())
    check(hashlib.sha256(src).hexdigest() == INPUT_SHA, 'raw hash')
    nu = arb((int(re.search(rb'coeff (\d+)\n', src)[1]), -650))
    fine = src.split(b'num_n 1350\n')
    check(len(fine) == 5, 'field count')
    fields = {}
    for key, pos in [('q2', 2), ('q4', 4)]:
        it = re.finditer(rb'\((-?\d+),(-?\d+)\)', fine[pos])
        rows = {}
        for m in range(450):
            row = [(int(a), int(b)) for a,b in (next(it).groups() for _ in range(1350))]
            if m % 2 == (pos == 4):
                rows[m] = row
            else:
                check(all(a == b == 0 for a,b in row), 'forbidden mode')
        check(next(it, None) is None, 'tuple count')
        fields[key] = rows
    return nu + arb(0, (1,-277)), fields


def contraction(rows, weights, denom=1):
    """Trace real and imaginary components separately, before time synthesis."""
    out = {}
    for m, row in rows.items():
        w = 2 if m else 1
        a, b = zip(*row)
        out[m] = acb(*(arb((sum(x*y for x,y in zip(v, weights))*w,-650))/denom
                       for v in (a,b)))
    return out


def clock(nu, fields):
    center = contraction(fields['q4'], [1]+[2*((1,0,-1,0)[n%4]) for n in range(1,1350)])
    cone = contraction(fields['q2'], [1]+[2]*1349)

    def axis(x, k):
        total = arb(0)
        for m, a in center.items():
            s, c = (x*m/2).sin_cos()
            total += (a.real*c-a.imag*s if k == 0 else -(a.real*s+a.imag*c)*m/2)
        return total

    u = arb(5)/16
    for _ in range(8):
        u = (u-axis(u,0)/axis(u,1)).mid()
    h = arb((1,-266))
    check(u-h > arb(1)/4 and u+h < arb(3)/8, 'root outside bracket')
    check(axis(u-h,0) > arb((1,-277)) and axis(u+h,0) < -arb((1,-277)), 'root orientation')
    slope_cap = sum(abs(a)*m**2 for m,a in center.items()) / 4
    check(axis(arb(5)/16,1) + slope_cap/16 + arb((64,-277)) < 0, 'ambiguous phase')
    phase = u + arb(0,h) + arb(2).log()/nu
    times = [phase + arb.pi()*j/512 for j in range(KNOTS)]
    c = []
    for t in times:
        value = nu + arb(0,(1,-277))
        for m, a in cone.items():
            s, co = (m*t/2).sin_cos()
            value -= a.real*co - a.imag*s
        c.append(value)
    return times, c


def rt_basis(q, b):
    # q^n times the first Taylor coefficients of T_n(1-b/(q*(1+z))).
    u, v = (1,0,0,0), (q-b,b,-b,b)
    table = [u, v]
    raw = v
    for _ in range(2,1350):
        u, v = v, tuple(2*sum(raw[r]*v[k-r] for r in range(k+1))-q*q*u[k] for k in range(4))
        table.append(v)
    powers = [q**(1349-j)*(2 if j else 1) for j in range(1350)]
    return [[row[k]*weight for row,weight in zip(table,powers)] for k in range(4)]


def output_basis(t):
    a, b = (1,0,0,0), (t,2,0,0)
    table = [a,b]
    for _ in range(2, DEGREE+1):
        a,b = b,tuple(2*t*b[k]+4*k*b[k-1]-a[k] for k in range(4))
        table.append(b)
    return list(zip(*table))


def jets(nu, rows, q, b):
    radial = [contraction(rows, w, q**1349) for w in rt_basis(q,b)]
    out = {}
    for m in rows:
        alpha = acb(0,-arb(m)/(2*nu))
        f = [acb(1)]
        for k in range(1,4):
            f.append(f[-1]*(alpha-k+1)/k)
        out[m] = [sum(f[k-j]*radial[j][m] for j in range(k+1))
                  * math.factorial(k)*(arb(b)/(2*q))**k for k in range(4)]
    return out


def compare(name, exported, weights, direct, corr):
    a, e = exported
    check(len(a) == len(weights[0]) and len(e) == len(weights), 'shape')
    for k, row in enumerate(weights):
        estimate = arb((sum(c*w for c,w in zip(a,row)), -224))
        check(abs(direct[k] - estimate)+corr[k] < arb((e[k],-224)), f'{name} order {k}')


def run(out):
    ctx.prec = 384
    nu, fields = read()
    times, c = clock(nu, fields)
    print('independent phase',times[0],flush=True)
    digest = hashlib.sha256()
    data = []
    for i in range(KNOTS):
        payload = (out/f'{i:04d}.json').read_bytes()
        digest.update(payload)
        item = json.loads(payload)
        check(item['i'] == i, 'knot number')
        for key in ('nu','c','q2','q4'):
            a, e = item[key]
            check(all(type(x) is int for x in a+e), 'integer format')
            if key in ('nu','c'):
                check(e == [1], 'scalar radius')
                compare(key, item[key], [[1]], [nu if key == 'nu' else c[i]], [0])
            else:
                check(len(a) == 769 and len(e) == 4, 'ray shape')
                check(all(0 < u < 2**r for u,r in zip(e, [11,30,49,69])), 'published budget')
        data.append(item)
    corr = [math.factorial(k)*arb((1,-277))*200000**k for k in range(4)]
    count = 0
    for t, q, b in [(-1,1,2), (0,3,4), (1,1,1)]:
        weights = output_basis(t)
        lag = (arb(2*q)/b).log()/nu
        for name, rows in fields.items():
            coeff = jets(nu, rows, q,b)
            for i, time in enumerate(times):
                direct = [arb(0)]*4
                tau = (time-lag)/2
                for m, v in coeff.items():
                    s, co = (tau*m).sin_cos()
                    for k in range(4):
                        direct[k] += v[k].real*co - v[k].imag*s
                compare(f'{name} knot {i} point {t}',data[i][name],weights,direct,corr)
                count += 4
            print('direct control',name,'at x =',(t+1)/2,'passed',flush=True)
    check(count == 24576, 'derivative count')
    result = dict(table=INPUT_SHA, precision=ctx.prec, knots=KNOTS, scalar_checks=2*KNOTS,
                  phase=str(times[0]), derivative_checks=count, sha256=digest.hexdigest())
    print(result)
    (out/'control.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    run(p.parse_args().out)
