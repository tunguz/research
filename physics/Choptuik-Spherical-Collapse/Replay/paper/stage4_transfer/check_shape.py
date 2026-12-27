"""Reconstruct the five-node coefficients on all 129 Stage 4 slabs.

Python 3.9+, standard library only. Supply the fresh stage4 directory
under tmp/new-review. The 4,515 nodal residual bounds are premises.
All amplitude masses, alias costs, face differences and final ceilings
are computed before reading the comparison target coeff.json.
"""

import argparse
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import zip_longest
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'
NODES = range(-2, 3)
DEN = 24 << 200  # physical t coefficients, including the initial RT wave
RADIUS = Q('3.63e-6')
GRID = 10**70


def require(ok, name):
    if not ok:
        raise ValueError(name)


def checked(root, name, hashes):
    payload = (root/name).read_bytes()
    require(sha256(payload).hexdigest() == hashes[name], name)
    return payload


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def cardinal(j):
    """24 times the Lagrange cardinal at j in the variable t/h."""
    p, d = [1], 1
    for k in NODES:
        if k != j:
            p = mul(p, [-k, 1])
            d *= j-k
    require(24 % d == 0, 'cardinal denominator')
    return [v*(24//d) for v in p]


ROWS = list(zip(*(cardinal(j) for j in NODES)))
# Interpolate each monomial directly, without using a remainder recurrence.
ALIAS = [[Q(sum(a*j**k for j, a in zip(NODES, row)), 24*(1 << (27*(k-i))))
          for k in range(5, 33)] for i, row in enumerate(ROWS)]


def face():
    return [[[0]*273 for _ in ROWS] for _ in range(2)]


def launch(hashes):
    f, v, q = [json.loads(checked(ROOT, 'plan/centre_cone/results/bondi_stage4_'+s+'.json',
                                 hashes)) for s in ('ray_initial', 'refined_mode', 'quadratic_profile')]
    initial = face()
    initial[0][0][0] = DEN
    for j, x in enumerate(f['rt_w']):
        initial[1][0][j] = x*(DEN >> f['bits'])
    for k, src, scale in [(1, v, v['denominator']), (2, q, 1 << q['bits'])]:
        # Convert (2+(1+x)d/dx)n using T'_j = j U_{j-1}.
        require(DEN % (2*scale) == 0, 'profile lattice')
        w = initial[1][k]
        for j, x in enumerate(src['n_chebyshev']):
            c = x*(DEN//scale)
            w[j] += 2*c
            for i in range(j-1, -1, -2):
                derivative = j*c*(2 if i else 1)
                w[i] += derivative
                w[i+1] += derivative//2
                w[abs(i-1)] += derivative//2
    return initial


def reconstruct(fields):
    left, right = face(), face()
    masses = [[0]*5 for _ in range(8)]
    for f in range(7):
        for s in range(24):
            columns = list(zip_longest(*(node[f][s] for node in fields), fillvalue=0))
            for k, row in enumerate(ROWS):
                # Transform each Chebyshev coefficient into powers of t.
                factors = [x << (36+27*k) for x in row]
                a, b, c, d, e = factors
                line = [a*u+b*v+c*w+d*x+e*y for u, v, w, x, y in columns]
                masses[f][k] += sum(map(abs, line))
                if f == 0:
                    masses[7][k] += abs(sum(line[::2])-sum(line[1::2]))
                if f < 2:
                    lo, hi = left[f][k], right[f][k]
                    for j, value in enumerate(line):
                        lo[j] += -value if s % 2 else value
                        hi[j] += value
    return masses, left, right


def upper(x):
    require(x >= 0, 'negative charge')
    return -((-x*GRID)//1)


def budget(coeff):
    # Horner at T0 for the residual divided by t^2 after its low orders.
    total = Q(0)
    for c in reversed(coeff[2:]):
        total = c+RADIUS*total
    return [upper(x) for x in (coeff[0], coeff[1], total)]


def prices(masses, nodal):
    # Integer convolutions, restoring a DEN per letter. C is the axis trace.
    by_field = dict(zip('LMWKNGdC', masses))
    rows = [[], [(1, 'LW')], [(1, 'KKN'), (Q(1, 2), 'KW')],
            [(1, 'KLGNN')], [(1, 'KKd'), (Q(2, 3), 'KKLGNN')],
            [(1, 'CLd')], [(2, 'CLLKGNNN'), (3, 'CLLNd')]]
    errors = []
    for terms, samples in zip(rows, zip(*nodal)):
        coeff = [Q(0)]*33
        for factor, word in terms:
            p = [1]
            for letter in word:
                p = mul(p, by_field[letter])
            for j in range(5, len(p)):
                coeff[j] += factor*Q(p[j], DEN**len(word))
        for i, row in enumerate(ROWS):
            low = sum(abs(a)*b for a, b in zip(row, samples))
            coeff[i] = Q(low << (27*i), 24 << 195)
            coeff[i] += sum(abs(weight)*bound for weight, bound in zip(ALIAS[i], coeff[5:]))
        errors.append(budget(coeff))
    return errors


def main(folder):
    manifest = checked(ROOT, 'review/chain-audit/evidence.sha256',
                       {'review/chain-audit/evidence.sha256': PIN})
    hashes = {path: digest for digest, path in
              (line.split(maxsplit=1) for line in manifest.decode().splitlines())}
    build = json.loads(checked(ROOT, 'review/escape-independent/flow/receipt.json', hashes))['sha256']
    lines = checked(folder, 'stencil.ndjson', build).splitlines()
    require(len(lines) == 645, 'stencil coverage')
    records = []
    previous = launch(hashes)
    for j in range(129):
        fields, ids, costs = [], [], []
        for k in NODES:
            path = f'stage4-shape/lin/{k}/{j:03d}.gz'
            data = gzip.decompress((folder.parent.parent/path).read_bytes())
            digest = sha256(data).hexdigest()
            entry = json.loads(lines[5*j+k+2])
            require(len(entry) == 12 and entry[:5] == [path, 250, 1, 1, digest]
                    and all(type(x) is int and x >= 0 for x in entry[5:]), path)
            node = json.loads(data)
            require(len(node) == 7 and all(len(f) == 24 and all(len(r) <= 273 for r in f)
                                          for f in node), 'shape '+path)
            fields.append(node)
            ids.append(digest)
            costs.append(entry[5:])
        masses, left, right = reconstruct(fields)
        errors = prices(masses, costs)
        for old, new in zip(previous, left):
            errors.append(budget([Q(sum(abs(a-b) for a, b in zip(x, y)), DEN)
                                  for x, y in zip(old, new)]))
        previous = right
        records.append(dict(raw=ids, mass=[[upper(Q(x, DEN)) for x in row] for row in masses],
                            errors=errors))
    actual = (json.dumps(records, separators=(',', ':'))+'\n').encode()
    target = checked(folder, 'coeff.json', build)
    if actual != target:
        for j, (a, b) in enumerate(zip(records, json.loads(target))):
            for key in a:
                require(a[key] == b[key], f'slab {j} mismatch in {key}')
        raise ValueError('coefficient bytes')
    print('PASS given 4,515 nodal bounds. 645 raw files, 129 slabs, 5,160 masses, '
          '3,483 residual and jump entries.')
    print('Reconstructed coeff.json SHA-256', sha256(actual).hexdigest())


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('stage4', type=Path)
    main(cli.parse_args().stage4.resolve())
