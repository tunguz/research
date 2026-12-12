#!/usr/bin/env python3
"""Mutation controls for indep_check.py: each mutated certificate must be rejected."""
import copy
import json
import sys

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C1-logic')
import indep_check as IC  # noqa: E402

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C1-logic/certs/'


def run(c):
    try:
        byid = IC.check_facts(c)
        if c['method'] == 'combinatorial':
            IC.check_contra(c, byid)
        else:
            IC.check_algebraic(c, byid)
        return 'ACCEPTED'
    except (AssertionError, KeyError, ValueError, TypeError, ZeroDivisionError) as ex:
        return 'rejected: ' + str(ex)[:60]


def main():
    out = []
    a = json.load(open(D + 'X4_core000.json'))
    b = json.load(open(D + 'X4_core001.json'))
    out.append(('original X4_core000', run(a)))
    out.append(('original X4_core001', run(b)))
    m = copy.deepcopy(a); t = m['positivstellensatz']['terms'][0]; t['coef'] = str(2 * __import__('fractions').Fraction(t['coef']))
    out.append(('X4_0: double one PS coefficient', run(m)))
    m = copy.deepcopy(a); mm = m['positivstellensatz']['multipliers'][0]; mm['poly'][0][1] = '-' + mm['poly'][0][1] if not mm['poly'][0][1].startswith('-') else mm['poly'][0][1][1:]
    out.append(('X4_0: flip sign of one multiplier coefficient', run(m)))
    m = copy.deepcopy(a); m['mode'] = 'B'
    out.append(('X4_0: mode A -> B', run(m)))
    m = copy.deepcopy(a); m['phase_fix'] = False
    out.append(('X4_0: drop phase fix', run(m)))
    m = copy.deepcopy(a); r = m['residuals'][0]; r['poly'][0][1] = str(__import__('fractions').Fraction(r['poly'][0][1]) + 1)
    out.append(('X4_0: perturb residual coefficient', run(m)))
    m = copy.deepcopy(a); e = [s for s in m['expressions'] if s['rule'] == 'CROSS'][0]; e['m'] = [e['m'][0] + 1, e['m'][1]]
    out.append(('X4_0: change CROSS exponent', run(m)))
    m = copy.deepcopy(a); m['edges'] = m['edges'][:-1]
    out.append(('X4_0: drop an edge from the edge list', run(m)))
    m = copy.deepcopy(b); f = [x for x in m['facts'] if x['rule'] == 'perp'][0]; f['k'] = f['k'] + 1
    out.append(('X4_1: change a perp exponent', run(m)))
    m = copy.deepcopy(b); f = [x for x in m['facts'] if x['rule'] == 'transfer'][0]; f['m'] = f['m'] + 1
    out.append(('X4_1: change a transfer exponent', run(m)))
    m = copy.deepcopy(b); m['edges'] = [e for e in m['edges'] if e != [[2, 2], [3, 1]]]
    out.append(('X4_1: remove a used edge', run(m)))
    for k, v in out:
        print(f'{k}: {v}')
    bad = [k for k, v in out[2:] if v == 'ACCEPTED']
    print(json.dumps({'mutations': len(out) - 2, 'accepted_mutations': bad,
                      'originals_accepted': [out[0][1], out[1][1]]}))


if __name__ == '__main__':
    main()
