#!/usr/bin/env python3
"""Negative controls for check_certificates.py (standard library only).

Every certificate in certificates/ must pass unmodified, and every mutation below
must be rejected.  Prints a summary; exits non-zero if a mutation is accepted.
"""
import copy
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_certificates as C  # noqa: E402


def mutations(cert, rng):
    out = []
    if cert['method'] == 'algebraic':
        ps = cert['positivstellensatz']
        c = copy.deepcopy(cert)
        t = rng.choice(c['positivstellensatz']['terms'])
        t['coef'] = str(2 * __import__('fractions').Fraction(t['coef']) + 1)
        out.append(('term coefficient changed', c))
        c = copy.deepcopy(cert)
        t = rng.choice(c['positivstellensatz']['terms'])
        t['coef'] = '-' + t['coef'] if not t['coef'].startswith('-') else t['coef'][1:]
        out.append(('term coefficient negated', c))
        c = copy.deepcopy(cert)
        c['positivstellensatz']['terms'] = [t for t in c['positivstellensatz']['terms']
                                            if not all(not a.startswith('sq') for a in t['atoms'])]
        out.append(('strict terms removed', c))
        if ps['multipliers']:
            c = copy.deepcopy(cert)
            mlt = rng.choice(c['positivstellensatz']['multipliers'])
            mono, val = mlt['poly'][0]
            mlt['poly'][0] = [mono, str(__import__('fractions').Fraction(val) + 1)]
            out.append(('multiplier changed', c))
        c = copy.deepcopy(cert)
        r = rng.choice(c['residuals'])
        m, a, b = r['poly'][0]
        r['poly'][0] = [m, str(__import__('fractions').Fraction(a) + 1), b]
        out.append(('residual changed', c))
        nonref = [e for e in cert['expressions'] if e['rule'] != 'REF']
        if nonref:
            c = copy.deepcopy(cert)
            e = rng.choice([e for e in c['expressions'] if e['rule'] != 'REF'])
            comp = next(k for k in range(3) if e['expr'][k])
            m, a, b = e['expr'][comp][0]
            e['expr'][comp][0] = [m, str(__import__('fractions').Fraction(a) + 1), b]
            out.append(('expression changed', c))
        c = copy.deepcopy(cert)
        c['mode'] = 'A' if cert.get('mode', 'B') == 'B' else 'B'
        out.append(('mode flipped', c))
    else:
        c = copy.deepcopy(cert)
        f = rng.choice([f for f in c['facts'] if f['rule'] not in ('setting', 'edge')] or c['facts'])
        if 'm' in f:
            f['m'] += 1
        else:
            f['k'] += 1
        out.append(('derived exponent changed', c))
    # drop an edge that is used as a base fact
    used = [f for f in cert['facts'] if f['rule'] == 'edge']
    if used:
        c = copy.deepcopy(cert)
        f = rng.choice(used)
        pair = {tuple(f['a']), tuple(f['b'])}
        c['edges'] = [e for e in c['edges'] if {tuple(e[0]), tuple(e[1])} != pair]
        c.pop('source', None)
        out.append(('used edge removed', c))
    if cert['assumptions'].get('distinct_rays'):
        c = copy.deepcopy(cert)
        c['assumptions']['distinct_rays'] = False
        out.append(('distinct-ray flag cleared', c))
    return out


def main():
    rng = random.Random(1)
    d = os.path.join(HERE, 'certificates')
    files = sorted(f for f in os.listdir(d) if f.endswith('.json'))
    accepted = []
    total = 0
    for fn in files:
        cert = json.load(open(os.path.join(d, fn)))
        C.check_certificate(cert)
        for name, mut in mutations(cert, rng):
            total += 1
            try:
                C.check_certificate(mut)
                accepted.append((fn, name))
            except (C.Fail, KeyError, ValueError, TypeError, IndexError, StopIteration):
                pass
    print(json.dumps({'certificates': len(files), 'mutations': total, 'wrongly_accepted': accepted}))
    return 1 if accepted else 0


if __name__ == '__main__':
    sys.exit(main())
