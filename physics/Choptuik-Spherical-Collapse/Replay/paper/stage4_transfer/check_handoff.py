"""Exact scalar handoff and phase coverage for the Stage 4 supplement.

Run with Python 3.9+ from any directory. The inputs are the pinned spectral,
profile, proposal, flow and physical gain enclosures. We do not recompute
those enclosures, assume the intermediate reset iterates, or rerun the PDE.
Only the seed inequality E_(n-5) <= .015 is used in the recurrence. All
decimals in strings are exact. Numeric path summaries encode binary64.
"""

from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PREFIX = 'review/escape-independent/'
MANIFEST = 'review/chain-audit/evidence.sha256'
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'
EPS, M, SHIFT = map(Q, ('.0000151', '100.15346556405219474910905', '5.5e-14'))
LOW, HIGH = M - SHIFT, M + SHIFT
BASE, GAP = 41 * Q('2e-39'), 105 * Q('1.85e-17')
CAP, OFFSET = Q('3.63e-6'), Q('2e-25')
INPUT, PAD = Q('1e-11'), Q('1e-9')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def binary64(token):
    """Recover the exact dyadic from a round-trip decimal, ties to even."""
    x = Q(token)
    if not x:
        return x
    e = abs(x.numerator).bit_length() - x.denominator.bit_length()
    e -= int(abs(x) < Q(2)**e)
    require(-1022 <= e < 1023, 'expected normal path statistic')
    unit = Q(2)**(e-52)
    return round(x/unit) * unit


def inputs():
    manifest = (ROOT / MANIFEST).read_bytes()
    require(sha256(manifest).hexdigest() == PIN, MANIFEST)
    hashes = {}
    for line in manifest.decode().splitlines():
        digest, path = line.split(maxsplit=1)
        require(path not in hashes, 'duplicate pin')
        hashes[path] = digest

    def read(path):
        raw = (ROOT / path).read_bytes()
        require(sha256(raw).hexdigest() == hashes[path], path)
        return json.loads(raw, parse_float=binary64)

    spectral = read('review/spectral-independent/certificate.json')
    data = {name: read(PREFIX + name + '.json') for name in (
        'weight', 'window/profiles', 'window/certificate', 'trapping/atlas',
        'reset/proposal', 'reset/transfer', 'flow/predecessor', 'flow/cut_positive',
        'flow/cut_negative', 'flow/launches', 'flow/paths')}
    for key in ('reset/proposal', 'reset/transfer'):
        for path, digest in data[key]['inputs'].items():
            if path.startswith('review/'):
                require(hashes[path] == digest, 'stale link ' + path)
    p = data['window/profiles']
    for name, suffix in [('base', 'ray_initial'), ('mode', 'refined_mode'),
                         ('quadratic', 'quadratic_profile')]:
        path = f'plan/centre_cone/results/bondi_stage4_{suffix}.json'
        require(data['reset/proposal']['inputs'][path] == p['hashes'][name],
                'inconsistent profile ' + name)
    knots = [Q(v, 10000) for v in data['weight']]
    require(p['hashes']['weight'] == hashes[PREFIX+'weight.json'] and
            len(knots) == 129 and min(knots) > Q(1, 41) and max(knots) < Q('.53')
            and all(128*abs(x-y) < 68 for x, y in zip(knots, knots[1:])), 'weight')
    dom = spectral['dominant']
    lo, hi = map(Q, dom['mu'])
    require(Q(dom['trial']) == M and LOW < lo <= hi < HIGH and
            Q(dom['mu_error']) < SHIFT and Q(dom['tangent']) < Q('1.85e-17'),
            'spectral premises')
    require(p['hashes']['trial'] == spectral['evidence']['trial/certificate.json']
            and Q(p['bounds']['embedding']) < 105 and 41*Q(p['bounds']['base']) < BASE,
            'profile premises')
    return data


def nonnegative(values):
    numbers = tuple(map(Q, values))
    require(numbers and min(numbers) >= 0, 'unsigned bounds')
    return numbers


def response(data, name):
    """Use raw trajectory maxima, recomputing the whole last slab maxima."""
    graph = name == 'graph'
    report = data['reset/proposal'][name]
    column = data['reset/transfer']['columns'][name]
    raw = data['flow/predecessor' if graph else 'flow/cut_' + name]
    names = ['constant', 'normalized'] + (['forcing'] if graph else []) + ['input']
    gain = nonnegative(column['gain'][k] for k in names)
    peaks = nonnegative(raw['peaks'])
    # The signed files pad the unused fourth column with two zeros.
    require(len(peaks) == 8 and not any(peaks[2*len(names):]), 'path columns')
    whole = tuple(max(peaks[2*i:2*i+2]) for i in range(len(names)))
    terminal = []
    for key in names:
        x, y = raw[key]
        require(len(x) == len(y) == 1024, 'terminal mesh')
        terminal.append(max(nonnegative(x+y)))
    if graph:
        require(Q(raw['d']) == OFFSET and Q(raw['radius']) == CAP and
                gain[:2] == (0, 0) and gain[2] < Q('2.949e-6') and
                gain[3] < Q('1412.895'), 'predecessor domain and gains')
    else:
        require(gain[0] < Q('9.55e-17') and gain[1] < Q('1.785e-11')
                and gain[2] < 1586, 'signed cut gains')
    if name != 'positive':
        # domain stores the statistics beginning at index 8. Statistic 17
        # is the joint edge-strip failure flag over the full comparison.
        require(Q(raw['domain'][9]) == 0, 'negative edge strips ' + name)

    guards = report['guards']
    speed = Q(guards['speed'])
    left, right = map(Q, guards['window'])
    first, last = map(Q, report['clock_interval'])
    margin = Q('1e-7' if graph else '9e-6')
    require(guards == column['guards'] and Q(guards['L_min']) > Q('.218')
            and Q(guards['E_min']) > Q('.298') and speed > Q('3.30')
            and Q('.512') <= left < left+margin < first <= last < right-margin
            and right <= Q('.516'), 'clock window ' + name)

    def cost(r, h, loss):
        require(0 <= r <= (CAP if graph else 1) and 0 <= h <= INPUT, 'input cap')
        weights = (1, r, r*r+OFFSET, h) if graph else (1, r, h)

        def dot(row):
            require(len(row) == len(weights), 'column count')
            return sum(x*y for x, y in zip(row, weights))

        require(dot(whole) < min(PAD, Q(raw['guard'])) and dot(terminal) < PAD,
                'flow guard ' + name)
        require(0 <= loss and loss+dot(terminal) < margin*speed, 'crossing ' + name)
        if graph:
            require(loss+dot(terminal) < margin, 'predecessor clock budget')
        else:
            require(loss+PAD < Q('3.03e-10')*speed, 'signed clock movement')
        return dot(gain)
    return cost


def recurrence(data):
    report = data['reset/proposal']
    g = report['graph']
    wave, clock = (nonnegative(g[key]) for key in ('wave', 'clock'))
    require(len(wave) == len(clock) == g['order'] == 10, 'series length')
    a, b = nonnegative(g['W'])
    j, tw, tc = nonnegative(g[key] for key in ('clock_gain', 'numerator_tail', 'clock_tail'))
    graph = response(data, 'graph')
    graph(CAP, INPUT, 0)  # Full flow domain, before adding the clock residual.
    refit = nonnegative(report['refit'])
    require(len(refit) == 3 and max(refit) < Q('2.20e-22'), 'refit')
    cuts = {}
    for side in ('positive', 'negative'):
        p = report[side]
        nominal, loss, secant = nonnegative(p[k] for k in ('wave', 'clock', 'clock_gain'))
        require(nominal < Q('2e-23') and loss < Q('1.43e-20'), 'nominal cut')
        cut = response(data, side)
        cut(1, INPUT, loss)
        cuts[side] = cut, loss, 41*nominal + secant*loss

    def launch(side, lo, hi):
        v = hi*EPS
        r = v/LOW**4
        h = BASE + GAP*r + Q('.015')*r*r
        for _ in range(4):
            require(0 < r < CAP and h+BASE < INPUT, 'strict predecessor caps')
            x = r/Q('.00075')
            tail = x**10/(1-x)
            jw = tw*tail + sum(c*r**i for i, c in enumerate(wave))
            jc = tc*tail + sum(c*r**i for i, c in enumerate(clock))
            h = graph(r, h+BASE, jc) + jw + j*jc
            r *= M
        drift = v*max((M/LOW)**4-1, 1-(M/HIGH)**4)
        h += BASE + drift*(a+(v+r)*b)
        require(h < INPUT, 'detuned signed input')
        cut, loss, nominal = cuts[side]
        price = cut(hi/24, h, loss) + nominal + 41*Q('1e-14')
        if side == 'positive':
            require(hi <= 8*(1+lo//8), 'single refit chart')
            price += refit[lo//8]
        return price
    return launch


def phase_groups(data):
    groups = data['trapping/atlas']['groups']
    positive = []
    for i, row in enumerate(groups):
        lo, hi = map(Q, row['x'])
        require(row['group'] == i and row['N'] > 0 and min(row['speeds']) > 0
                and row['patches'] in (1, 2), 'positive atlas')
        positive.append((lo, hi))
    # Ordered as in the signed negative schedule, including both endpoints.
    edge = [Q(i, 64) for i in (15, 20, 24, 32, 48, 64, 96, 128, 192, 256, 384,
                              512, 768, 1024, 1536)]
    negative = list(zip(edge, edge[1:]))
    for intervals, bound, start, count in ((positive, 22, Q(7, 32), 47),
                                           (negative, 24, Q(15, 64), 14)):
        require(len(intervals) == count and start < bound/HIGH, 'first exit range')
        cursor = start
        for lo, hi in sorted(intervals):
            require(cursor == lo < hi, 'closed phase partition')
            cursor = hi
        require(cursor == bound, 'last phase')
    return {'positive': positive, 'negative': negative}


def check_tiles(positive, i, lo, hi, bins, patches):
    # The first negative prefix uses an enlarged cell so it can be
    # addressed as an integral subdivision of the full [0,24] chart.
    left, right = (Q(3,16), Q(3,8)) if not positive and i == 0 else (lo, hi)
    base, span = (8*(lo//8), 8) if positive else (0, 24)
    require(base <= left <= lo < hi <= right <= base+span and
            (left-base) % (right-left) == 0 and span % (right-left) == 0,
            'prefix parameter restriction')
    require(bins % patches == 0, 'split face crosses a bin interior')


def path_check(row, side, budget, bins):
    require(row['bins'] == bins and row['launch'] == budget and row['sub'] == [2, 4]
            and row['status'] == 'PASS', 'path handoff')
    p, end, edge = row['peak'], row['final'], row['edge']
    require(len(p) == 22 and len(end) == 2 and len(edge) == 4 and
            min(p+end+edge) >= 0 and 0 < edge[2] <= edge[3], 'path summary')
    if side == 'positive':
        require(p[9] > Q(1, 61) and p[10] < 88 and p[11] < 979 and p[12] < 67
                and end[0] < Q('.000277') and end[1] < Q('.000262'), 'positive restart')
    else:
        require(p[9] > Q(1, 20) and p[10] < 35 and p[11] < 82 and p[12] < 7
                and p[14] < Q('.340') and p[15] < Q('.536') and p[16] >= 0
                and p[17] == 0 and row['miss'] is None and row['retries'] == 0,
                'negative strips and exit')
        n = 320 if row['group'] < 3 else 275 if row['group'] < 5 else 230
        # Horner form of the degree-11 lower bound on exp(-tau/8).
        t = Q(120 + 4*n, 500*8)
        lower = 1
        for j in range(11, 0, -1):
            lower = 1 - t*lower/j
        require(edge[0] < Q('.1087528') and Q('.01055762') < edge[2] and
                edge[3] < Q('.04865819') and lower > 0 and
                edge[3]*edge[1] < Q('.79316')*lower**8, 'negative terminal bounds')


def main():
    data = inputs()
    launch = recurrence(data)
    rows = data['flow/paths']
    paths = {(r['tag'], r['group'], r['bin']): r for r in rows}
    require(len(rows) == len(paths) == 400, 'duplicate or missing tile')
    for side, groups in phase_groups(data).items():
        positive = side == 'positive'
        tag = 'p' if positive else 'm'
        budgets = data['flow/launches'][side]
        require(0 <= Q(data['window/certificate'][side]['seed']) < Q('.00734'),
                'seed for ' + side)
        ratios = []
        count = 0
        require(len(budgets) == len(groups), 'budget count')
        for i, ((lo, hi), budget) in enumerate(zip(groups, budgets)):
            require(Q(budget) > 0, 'positive launch budget')
            ratios.append(launch(side, lo, hi)/Q(budget))
            bins = 4 if positive and i < 22 else 8
            patches = data['trapping/atlas']['groups'][i]['patches'] if positive else 1
            check_tiles(positive, i, lo, hi, bins, patches)
            for k in range(bins):
                # Closed bins [lo+k*d, lo+(k+1)*d], d=(hi-lo)/bins.
                path_check(paths.pop((tag, i, k)), side, budget, bins)
                count += 1
        require(count == (288 if positive else 112), 'tile count')
        maximum = max(ratios)
        require(maximum < Q('.727067' if positive else '.733103'), 'launch ratio')
        ceiling = -((-maximum*10**12)//1)
        print(f'{side}  {len(groups)} groups  {count} tiles  '
              f'maximum launch fraction <= 0.{ceiling:012d}  group {ratios.index(maximum)}')
    require(not paths, 'unused path')
    print('PASS given the pinned enclosures and the analytical transfer lemmas.')


if __name__ == '__main__':
    main()
