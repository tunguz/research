"""Independent exact checks of signed path coverage and positive stopping data.

Run with python3 review/chain-audit/leaves.py. Uses only saved inputs and
Python's standard library. Does not re-prove the input interval enclosures.
"""
from fractions import Fraction as Q
from math import factorial, isfinite
from pathlib import Path
import json


def read(name):
    source = Path(__file__).resolve().parents[1] / 'escape-independent'
    return json.loads((source / (name + '.json')).read_bytes())


def check(ok, at):
    if not ok:
        raise ValueError(at)


def attenuation(tau):
    # e^(-tau) = (e^(-tau/8))^8. Odd Taylor truncation is a lower bound.
    check(0 < tau < 3, 'clock')
    a = sum((-tau/8)**k / factorial(k) for k in range(12))
    check(0 < a < 1, 'Taylor sign')
    # Round down explicitly to keep the later 100th-power test small.
    return Q(int(a**8 * 10**24), 10**24)


def paths(atlas):
    raw = read('flow/paths')
    launch = read('flow/launches')
    transfer = read('reset/transfer')
    allowed = read('reset/groups')
    seen = {(r['tag'], r['group'], r['bin']): r for r in raw}
    check(len(seen) == len(raw) == 400, 'path count and uniqueness')
    floor, cap = (Q(1), None), (Q(0), None)
    for tag, sign, groups, lo, hi in [
            ('m', 'negative', 14, Q(15, 64), 24),
            ('p', 'positive', 47, Q(7, 32), 22)]:
        check(lo * Q('100.154') < hi, sign)
        edge = lo if tag == 'm' else hi
        steps = transfer['steps'][sign]
        check(len(steps) == groups, sign)
        for g, step in enumerate(steps):
            a, b = map(Q, step['x'])
            check(a < b and edge == (a if tag == 'm' else b), (sign, g))
            edge = b if tag == 'm' else a
            if tag == 'p':
                check((a, b) == tuple(map(Q, atlas[g]['x'])), ('atlas', g))
            budget = Q(launch[sign][g])
            check(0 < Q(transfer['computed'][sign][g]) <= Q(allowed[sign][g]) <= budget,
                  ('launch', sign, g))
            count = 4 if tag == 'p' and g < 22 else 8
            for j in range(count):
                key = tag, g, j
                r = seen.pop(key)
                check(r['status'] == 'PASS' and r['bins'] == count and Q(r['launch']) == budget, key)
                check(all(isfinite(t) for t in r['peak'] + r['edge'] + r['final']), key)
                # Q(float) preserves exact binary64 values of round-tripping endpoints.
                L, N, U, G = map(Q, r['peak'][9:13])
                if tag == 'p':
                    check(L > Q(1, 61) and 0 < N < 88 and 0 < U < 979 and 0 < G < 67, key)
                    z, m = map(Q, r['final'])
                    check(0 <= z < Q(1, 2000) and 0 <= m < Q(1, 2500), key)
                else:
                    check(L > Q(1, 20) and 0 < U < 83 and 0 < G < 7, key)
                    check(r['peak'][17] == 0 and r['miss'] is None, key)
                    wave, u, low, high = map(Q, r['edge'])
                    tau = Q(120 + 4*(320 if g < 3 else 275 if g < 5 else 230), 500)
                    charge = u*high/attenuation(tau)
                    check(0 < wave < Q('.1087528') and 0 < charge < Q('.79316'), key)
                    check(Q('.01055762') < low <= high < Q('.04865819'), key)
                    if low < floor[0]:
                        floor = low, key
                    if charge > cap[0]:
                        cap = charge, key
        check(edge == (hi if tag == 'm' else lo), sign)
    check(not seen, 'extra paths')
    print('400 paths, tightest negative radius floor and wave charge (approx.)')
    print(floor[1], float(floor[0]), cap[1], float(cap[0]))


def crossings(atlas):
    leaves = read('trapping/leaves')
    check(len(leaves) == len(atlas) == 47, 'groups')
    count = 0
    stop = 0
    minimum = None
    for g, (clock, group) in enumerate(zip(atlas, leaves)):
        a, b = map(Q, clock['x'])
        l, h = clock['speeds']
        check(clock['group'] == g and min(l, h, clock['N']) > 0, g)
        cursor = 0
        for leaf in group:
            j, n, grid, steps, retries = leaf[:5]
            key = g, j, n
            check(0 <= j < n and Q(j, n) == cursor, key)
            cursor = Q(j+1, n)
            check(steps == int(steps) and 0 < steps <= grid[2] and retries >= 0, key)
            stop = max(stop, Q(57*int(steps), 1000*grid[2]))
            E, alpha, gap, s, H, q, S, Shi, Jlo, Jhi = map(Q, leaf[5:15])
            check(E > 0 and 0 < alpha < 1 and gap > 0 and 0 < s <= S <= Shi, key)
            check(H > 0 and 0 < q < 8 and Jlo <= Jhi < 0, key)
            beta = max(l + (h-l)*v for v in [Q(j, n), cursor])
            tau = Q(12, 25) + beta*clock['N']/(500*2**24)
            restart = E*attenuation(tau)
            radius2 = S*restart**2
            check(restart > Q('.01107995') and radius2 > Q('.00340118')**2, key)
            base = (1-Q('1.12e-15'))/(Q('100.154')*Q('.0000151')*(a+(b-a)*cursor))
            check(base > 1, key)
            # Raise the target comparison to the 100th power. No rounded roots.
            ratio = (radius2/(2*Q('.02510'))**2)**50 * base**37
            check(ratio > 1, key)
            if minimum is None or ratio < minimum[0]:
                minimum = ratio, key
            count += 1
        check(cursor == 1, ('coverage', g))
    check(count == 994 and stop < Q(647, 12000), 'stopping envelope')
    print(count, 'leaves, last stop', stop, 'minimum 100th-power ratio (approx.)',
          float(minimum[0]), 'on', minimum[1])


if __name__ == '__main__':
    schedule = read('trapping/atlas')
    check(schedule['speed_denominator'] == 2**24, 'clock units')
    paths(schedule['groups'])
    crossings(schedule['groups'])
