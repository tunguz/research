"""Audit the Stage 4 packed kernels with unrounded integer power polynomials."""
import argparse
from fractions import Fraction
from functools import cache
from math import comb
import hashlib
import json
import os
from pathlib import Path
from random import Random
import subprocess

ROOT = Path(__file__).resolve().parents[3]
FLOW = ROOT / 'review/escape-independent/flow'
NEG = ROOT / 'review/negative-independent'


def require(ok, details):
    if not ok:
        raise RuntimeError(details)


@cache
def cheb(j):
    if j < 2:
        return (1,) if not j else (0, 1)
    a = [0] + [2*x for x in cheb(j-1)]
    for i, b in enumerate(cheb(j-2)):
        a[i] -= b
    return tuple(a)


class Power:
    """Integer coefficients times 2^-bits in the variables time and x=2y-1."""
    def __init__(self, terms, bits):
        z = {}
        for key, v in terms:
            z[key] = z.get(key, 0) + v
        self.a = {k: v for k, v in z.items() if v}
        self.bits = bits

    def __mul__(self, b):
        if isinstance(b, int):
            return Power(((key, b*v) for key, v in self.a.items()), self.bits)
        return Power((((t+u, i+j), x*y) for (t, i), x in self.a.items()
                      for (u, j), y in b.a.items()), self.bits + b.bits)

    def __add__(self, b):
        p = max(self.bits, b.bits)
        return Power(((key, v << (p-f.bits)) for f in (self, b)
                      for key, v in f.a.items()), p)

    def __sub__(self, b):
        return self + b*(-1)

    def diff(self, coord):
        return Power((((t-(coord == 0), j-(coord == 1)), x*(t, 2*j)[coord])
                      for (t, j), x in self.a.items() if (t, j)[coord]), self.bits)

    def axis(self):
        return Power((((t, 0), (-1)**j*x) for (t, j), x in self.a.items()), self.bits)

    def mass(self):
        # Expand x^j = 2^-j sum binom(j,i) cos((j-2i) theta) at x=cos(theta).
        n = max((j for t, j in self.a), default=0)
        out = {}
        for (t, j), a in self.a.items():
            for i in range(j//2 + 1):
                key = t, j - 2*i
                term = (a * comb(j, i)) << (n-j+(j != 2*i))
                out[key] = out.get(key, 0) + term
        return Fraction(sum(map(abs, out.values())), 1 << (self.bits+n))


def exact(inputs, bits, step, num, den):
    l, m, w, k, n, g, d = [
        Power((((t, i), x*c) for t, row in enumerate(field)
               for j, x in enumerate(row) if x
               for i, c in enumerate(cheb(j)) if c), bits)
        for field in inputs]
    y = Power([((0, 0), 1), ((0, 1), 1)], 1)
    one = Power([((0, 0), 1)], 0)
    r = y*k
    H = g*n*n*r*l*2

    def flux(q, source):
        # Cancel one known factor y after differentiating (yk)^2 q.
        return ((r*k*q).diff(1) + k*k*q - k*source).mass()/2

    def transport(v, source):
        drift = (y-one)*v.diff(1)+source
        return (v.diff(0)*(2*step*den)+drift*num).mass()/den

    return [(r.diff(1)-l).mass(), (m-l*w).mass(), flux(n, w),
            (one-g.axis()).mass()+(g.diff(1)-H).mass(), flux(d, H),
            transport(l, l.axis()*l*d),
            transport(m, m+l.axis()*l*n*(l*d*3-H))]


MAIN = r"""
#include <iostream>
int main() {
    static_assert(sizeof(long) >= 8);
    long h,n,d;
    string data;
    char buf[8192];
    while (cin >> h >> n >> d >> data) {
        if (compute(data.c_str(),h,n,d,buf,sizeof(buf))) return 3;
        cout << p+1 << " " << buf << "\n";
    }
    return 0;
}
"""


def build(folder, flags, shape, mutant=False):
    src = (FLOW/'products.cpp').read_text()
    edits = []
    if shape:
        edits += [('p-104','p-164'), ('f.size()<193','f.size()<273'),
                  ('q-x<=46','q-x<=76'), ('a.v.size()<17','a.v.size()<24'),
                  ('R<=1600 && h<140','R<=2300 && h<200')]
        template = (FLOW/'shape_nodes.py').read_text().replace(' ', '')
        for a, b in edits:
            require(("('%s','%s')" % (a, b)).replace(' ', '') in template,
                    'stencil build recipe changed')
    if mutant:
        edits += [('if(prod<0)x=-x;', '')]
    for a, b in edits:
        require(src.count(a) == 1, a)
        src = src.replace(a, b)
    path = folder/('mutated' if mutant else 'shape' if shape else 'ordinary')
    source = path.with_suffix('.cpp')
    source.write_text(src + MAIN)
    subprocess.run([*flags, '-DPRECISION='+str(194 if shape else 140),
                    str(source), '-lgmp', '-o', str(path)], check=True)
    return path


def vectors(bits):
    u = 1 << bits
    yield [[[0]]] * 7
    # Products with sign cancellation and nonzero overlap in high/low digits.
    for sign in (-1, 1):
        yield [[[v*u]] for v in [sign, -1, -sign, 1, -1, 1, -1]]
        yield [[[sign*u+1, -u+1, sign, u-1], [-1], [1, -1]]] * 7
    # Sparse highest time and spatial modes. Include trailing and interior zeros.
    for h in range(7):
        data = [[[(-1)**i*(u-1)]] for i in range(7)]
        data[h] = [[0]] * (23 if bits == 164 else 16) + [
            [0] * (272 if bits == 164 else 192) + [-u+1]]
        yield data
    # Target half-grid ties, tiny row omission boundaries and full-width carries.
    for p in ([194, 211] if bits == 164 else [132, 140, 154]):
        for sign in (-1, 1):
            for eps in (-1, 0, 1):
                a = (1 << (2*bits-p-1)) + eps
                yield [[[u+1], [sign]], [[sign]], [[1], [a]], [[0]],
                       [[a]], [[-u+1]], [[-a]]]
    rng = Random(14327 + bits)
    for i in range(80):
        def entry():
            r = rng.randrange(1, bits+5)
            k = [rng.randrange(-2*u, 2*u), rng.randrange(-8, 9),
                 (1 << r) + rng.randrange(-1, 2), u // (1 << rng.randrange(7)),
                 0][rng.randrange(5)]
            return rng.choice([-k, k])
        yield [[[entry() for _ in range(rng.randrange(1, 5))]
                for _ in range(rng.randrange(1, 4))] for _ in range(7)]


def exercise(exe, cases, bits, negative, mutant=False):
    requests = bytearray()
    for data, step, n, d, _ in cases:
        row = json.dumps(data, separators=(',', ':')).encode()
        if negative:
            requests += f'{len(row)} {step} {n} {int(bits==164)}\n'.encode()+row+b'\n'
        else:
            requests += f'{step} {n} {d} '.encode()+row+b'\n'
    buf = subprocess.run([str(exe)], input=requests, capture_output=True)
    require(buf.returncode == 0 and not buf.stderr, (exe, buf.stderr[:2000]))
    under = 0
    for i, (line, (_, step, _, d, ref)) in enumerate(zip(buf.stdout.splitlines(), cases, strict=True)):
        p, *charges = map(int, line.split())
        want = (211 if bits == 164 else 154 if step == 250 else 132) if negative else (
            194 if bits == 164 else 140)
        require(p == want+1, p)
        for j, (z, q) in enumerate(zip(charges, ref, strict=True)):
            if z*q.denominator < q.numerator*(d << p):
                under += 1
                require(mutant, (exe.name, i, j, step, d, Fraction(z, d << p), q))
    require(bool(under) == mutant, ('control', exe.name, under))
    return dict(records=len(cases), comparisons=7*len(cases), undercharges=under)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gmp', default=os.environ.get('GMP_PREFIX'), type=Path)
    ap.add_argument('--scratch', type=Path, default=ROOT/'tmp/interval-independent/calls')
    ap.add_argument('--ubsan', action='store_true')
    args = ap.parse_args()
    folder = args.scratch.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    flags = [os.environ.get('CXX', 'c++'), '-std=c++20', '-O3']
    if args.gmp:
        g = args.gmp.resolve()
        flags += ['-isystem', str(g/'include'), '-L'+str(g/'lib'), '-Wl,-rpath,'+str(g/'lib')]
    if args.ubsan:
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    negative = folder/'negative'
    subprocess.run([*flags, str(NEG/'node_costs.cpp'), '-lgmpxx', '-lgmp', '-o', str(negative)], check=True)
    unsigned = folder/'sign_lost'
    src = (NEG/'node_costs.cpp').read_text()
    require(src.count('neg!=(word<0)')==2, 'negative mutation sites')
    unsigned.with_suffix('.cpp').write_text(src.replace('neg!=(word<0)', 'neg'))
    subprocess.run([*flags, str(unsigned.with_suffix('.cpp')), '-lgmpxx', '-lgmp',
                    '-o', str(unsigned)], check=True)
    result = {'ubsan': args.ubsan, 'source_sha256': {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in
        (FLOW/'products.cpp', FLOW/'shape_nodes.py', NEG/'node_costs.cpp')}}
    for bits in (104, 164):
        shape = bits == 164
        positive = build(folder, flags, shape)
        cases = []
        for i, fields in enumerate(vectors(bits)):
            step, beta = (250, 1) if shape else [(250, 1), (500, 1), (500, 4)][i%3]
            cases.append((fields, step, beta, 1, exact(fields, bits, step, beta, 1)))
        result['negative_'+str(bits)] = exercise(negative, cases, bits, True)
        if not shape:
            result['negative_deliberate_sign_loss'] = exercise(unsigned, cases, bits, True, True)
            for fields, step, *_ in cases[::5]:
                n, d = (1 << 34) - 1, 1 << 34
                cases.append((fields, step, n, d, exact(fields, bits, step, n, d)))
        result['flow_'+str(bits)] = exercise(positive, cases, bits, False)
        if not shape:
            mutant = build(folder, flags, False, True)
            result['deliberate_sign_loss'] = exercise(mutant, cases, bits, False, True)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
