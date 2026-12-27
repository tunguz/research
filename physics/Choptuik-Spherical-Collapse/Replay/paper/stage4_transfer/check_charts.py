"""Reprice every ordinary closed chart from nodal charges and supplied masses.

Python 3.9+, standard library. Supply a fresh Stage 4 build directory.
The mass and jump bounds in extension.ndjson are premises. The two initial
faces are identified here but their separate radial launch estimates and
the later transport inclusions remain separate obligations.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[2]
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'
RAW = 1 << 104
D = factorial(8)*RAW
GRID = 10**60


def check(ok, name):
    if not ok:
        raise ValueError(name)


def verified(folder, hashes, name):
    data = (folder/name).read_bytes()
    check(sha256(data).hexdigest() == hashes[name], name)
    return data


def chart_nodes(atlas, table):
    """Return filename, inverse step and speed in cardinal order."""
    for sign, tag in ((1, 'p'), (-1, 'm')):
        for segment, count, starts in [('cut', 129, 1), ('start', 240 if sign > 0 else 120,
                                                       3 if sign > 0 else 1)]:
            for g in range(starts):
                for step in range(count):
                    start = int(segment == 'start')
                    ids = [sign*(8*g+i)*453000000//starts for i in range(9)]
                    yield f'{tag}{segment}{g}:{step}', [
                        (f'stage4-late/{x}/{start}/{step:04d}.gz', 250*(1+start), Q(1))
                        for x in ids]
    for g, size in enumerate([320]*3 + [275]*2 + [230]*9):
        for step in range(size):
            yield f'm{g}:{step}', [(f'stage4-negative/{g}/{i}/{step:04d}.gz', 500, Q(4))
                                  for i in range(9)]
    for g, group in enumerate(atlas['groups']):
        a, b = group['speeds']
        root = f'stage4-clock/{g}/'
        parts = 1
        for step in range(group['N']):
            split = root+f'1_2/{step:04d}.gz' in table
            check(split or parts == 1, 'rejoined phase patch')
            parts = 2 if split else 1
            for half in range(parts):
                nodes = []
                for i in range(8*half, 8*half+9):
                    label = str(i//parts) if i % parts == 0 else f'{i}_2'
                    speed = Q(a*(8*parts-i)+b*i, 8*parts*atlas['speed_denominator'])
                    nodes.append((root+f'{label}/{step:04d}.gz', 500, speed))
                yield f'p{g}.{half}:{step}', nodes
        check(parts == group['patches'], 'positive patches')


def first_face(actual, profiles, sign):
    """Compute the two launch-face mass rows before their separate allocation."""
    base, linear, quadratic = profiles

    def wave(src, den):
        # (1+x) T'_j = j (T_j + 2 sum_{0<k<j} T_k + T_0), j>0.
        n = src['n_chebyshev']
        return [Q((k+2)*v + (2 if k else 1)*sum(j*n[j] for j in range(k+1,len(n))), den)
                for k, v in enumerate(n)]

    f = [Q(v, 1 << base['bits']) for v in base['rt_w']]
    w = wave(linear, linear['denominator'])
    q = wave(quadratic, 1 << quadratic['bits'])
    jumps = [[], []]
    for i in range(9):
        t = sign*Q('.0003624')*i/8
        target = f.copy()
        for poly, factor in ((w, t), (q, t*t)):
            for j, v in enumerate(poly):
                target[j] += factor*v
        for channel, ref in enumerate(([1], target)):
            row = actual[channel][i]
            check(len(row) == 193, 'first face')
            jumps[channel].append(sum(abs((row[k] if k < len(row) else 0) -
                RAW*(ref[k] if k < len(ref) else 0)) for k in range(max(len(ref),len(row)))))
    return jumps


def aliases(mass, a, b, caps):
    """Evaluate the high-order terms by carry-free integer substitution.

    Each input is a nonnegative coefficient vector divided by D. At most
    nine factors occur. A product's largest coefficient is at most the
    product of the input sums, strictly below the chosen radix.
    """
    check(len(mass) == 74 and min(mass) >= 0, 'phase masses')
    series = [mass[i:i+9] for i in range(0,72,9)]
    mid, tilt = D*(a+b)/2, D*abs(a-b)/2
    check(mid.denominator == tilt.denominator == 1, 'speed lattice')
    series.append([int(mid), int(tilt)])
    width = 9*max(sum(s).bit_length() for s in series)
    mask = (1 << width)-1
    l, _, w, k, n, g, d, c, speed = [
        sum(v << (j*width) for j, v in enumerate(row)) for row in series]

    def fee(encoded, factors):
        # Orders 0,...,8 have zero interpolation error.
        encoded >>= 9*width
        total = 0
        j = 9
        while encoded:
            total += caps[j]*(encoded & mask)
            encoded >>= width
            j += 1
        return Q(total, (D**factors) << 64)

    kk = k*k
    source = k*l*n*n*g
    velocity = speed*c*l
    linear = tilt*caps[9]/(D*D << 64)
    return [0, fee(l*w, 2), fee(kk*n, 3)+fee(k*w, 2)/2, fee(source, 5),
            fee(kk*d, 3)+2*fee(k*source, 6)/3,
            fee(velocity*d, 4)+linear*mass[72],
            2*fee(velocity*source*n, 9)+3*fee(velocity*l*n*d, 6)+linear*mass[73]]


def prices(name, nodes, entry, table, used, leb, caps, first):
    key, digests, mass, jumps = entry
    check(name == key and len(digests) == 9, name)
    columns = []
    for (path, h, speed), digest in zip(nodes, digests):
        step, num, den, actual, *values = table[path]
        check(step == h and Q(num,den) == speed > 0 and actual == digest, path)
        used.add(path)
        columns.append([Q(v, den << 141) for v in values])
    jump = [list(map(Q, row)) for row in jumps]
    check(len(jump) == 2 and all(len(r) == 9 and min(r) >= 0 for r in jump), name)
    a, b = nodes[0][2], nodes[-1][2]
    alias = aliases(mass, a, b, caps)
    fields = list(zip(*columns)) + [tuple(x/RAW for x in row) for row in jump]
    result = [Q(0)]*11
    split = 'cut' in name and int(name.split(':')[1]) < 3
    if name in first:
        check(first[name] == jump, 'delegated first face ' + name)
    for i, row in enumerate(fields):
        if i >= 7 and name in first:
            continue  # Supplied separately to the initial radial error.
        if split and i in (6,8):
            check(a == b == 1, 'normalized split speed')
            result[9 if i == 6 else 10] = 255*max(8*row[j]/j for j in range(1,9))
            result[i] = leb*row[0]
        else:
            result[i] = leb*max(row)
        if i < 7:
            result[i] += alias[i]
        if i in (5,6):
            result[i] /= min(a,b)
    return [-( (-v*GRID)//1 ) for v in result]


def main(folder):
    from check_bounds import phase_caps
    manifest = (ROOT/'review/chain-audit/evidence.sha256').read_bytes()
    check(sha256(manifest).hexdigest() == PIN, 'evidence manifest')
    hashes = {name: digest for digest,name in (s.split(maxsplit=1) for s in manifest.decode().splitlines())}
    receipt = json.loads(verified(ROOT, hashes, 'review/escape-independent/flow/receipt.json'))
    atlas = json.loads(verified(ROOT, hashes, 'review/escape-independent/trapping/atlas.json'))
    profiles = [json.loads(verified(ROOT, hashes, 'plan/centre_cone/results/bondi_stage4_'+s+'.json'))
                for s in ('ray_initial','refined_mode','quadratic_profile')]
    build = receipt['sha256']
    leb, caps = phase_caps()
    check([leb, 255] == list(map(Q, receipt['cardinal'])) and len(caps) == 66, 'caps')
    first = {tag+'cut0:0': first_face(json.loads(verified(folder,build,'extend/'+tag+'launch.json')),
                                     profiles, sign) for tag,sign in [('p',1),('m',-1)]}
    table = {}
    for line in verified(folder,build,'build1/nodes.ndjson').splitlines():
        path, *row = json.loads(line)
        check(path not in table and len(row) == 11 and min(row[4:]) >= 0, path)
        table[path] = row
    check(len(table) == 95020, 'node count')
    actual, used = {}, set()
    entries = iter(verified(folder,build,'extend/extension.ndjson').splitlines())
    for key, nodes in chart_nodes(atlas, table):
        check(key not in actual, 'duplicate chart')
        actual[key] = prices(key, nodes, json.loads(next(entries)), table, used, leb, caps, first)
    check(next(entries,None) is None and len(actual) == 10685 and used == table.keys(), 'coverage')
    expected = json.loads(verified(folder,build,'cost.json'))
    check(expected['scale'] == GRID and expected['count'] == len(actual)
          and not expected['partial'] and actual.keys() == expected['rows'].keys(), 'chart index')
    for name, row in actual.items():
        check(expected['rows'][name] == row, 'chart price ' + name)
    print('PASS given nodal charges, phase and jump masses. 10,685 charts, 117,535 exact prices.')
    print('Six signed splits, two first faces delegated to the separate launch estimates.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('stage4', type=Path)
    main(cli.parse_args().stage4)
