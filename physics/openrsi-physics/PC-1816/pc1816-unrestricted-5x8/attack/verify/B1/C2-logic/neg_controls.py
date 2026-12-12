#!/usr/bin/env python3
"""Negative controls for indep_check.py: every mutated certificate must be rejected."""
import copy
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402

CDIR = sys.argv[1]
rng = random.Random(7)


def run(cert, npts=1):
    edges = {frozenset((IC.vt(u), IC.vt(v))) for u, v in cert['edges']}
    facts, _ = IC.check_facts(cert, edges)
    if cert['method'] == 'combinatorial':
        IC.check_contradiction(cert, facts)
    else:
        pf = bool(cert.get('phase_fix'))
        for _ in range(npts):
            IC.check_algebraic_at(cert, facts, IC.Point(IC.rand_point(rng, pf)))
    return True


def mutations(cert):
    out = []
    if cert['method'] == 'algebraic':
        ps = cert['positivstellensatz']
        c = copy.deepcopy(cert)
        t = rng.randrange(len(ps['terms']))
        c['positivstellensatz']['terms'][t]['coef'] = str(2 * __import__('fractions').Fraction(ps['terms'][t]['coef']) + 1)
        out.append(('term_coef', c))
        c = copy.deepcopy(cert)
        mlt = rng.randrange(len(ps['multipliers']))
        mono = c['positivstellensatz']['multipliers'][mlt]['poly'][0]
        mono[1] = str(__import__('fractions').Fraction(mono[1]) + 1)
        out.append(('mult_coef', c))
        c = copy.deepcopy(cert)
        r = rng.randrange(len(c['residuals']))
        c['residuals'][r]['poly'][0][1] = str(__import__('fractions').Fraction(c['residuals'][r]['poly'][0][1]) + 1)
        out.append(('residual_coef', c))
        nonref = [i for i, s in enumerate(cert['expressions']) if s['rule'] != 'REF']
        c = copy.deepcopy(cert)
        i = rng.choice(nonref)
        comp = [k for k in range(3) if c['expressions'][i]['expr'][k]]
        k = rng.choice(comp)
        c['expressions'][i]['expr'][k][0][1] = str(__import__('fractions').Fraction(c['expressions'][i]['expr'][k][0][1]) + 1)
        out.append(('expr_coef', c))
        c = copy.deepcopy(cert)
        c['mode'] = 'A' if cert.get('mode', 'B') == 'B' else 'B'
        out.append(('mode_swap', c))
        c = copy.deepcopy(cert)
        c['positivstellensatz']['terms'] = [t for t in c['positivstellensatz']['terms'] if t['atoms'] and any(a.startswith('sq') for a in t['atoms'])] or [{'atoms': ['sq3'], 'coef': '1'}]
        out.append(('drop_strict_terms', c))
        if cert.get('phase_fix'):
            c = copy.deepcopy(cert)
            c['phase_fix'] = False
            out.append(('drop_phase_fix', c))
    # fact mutation: change an exponent of a derived fact
    derived = [i for i, f in enumerate(cert['facts']) if f['rule'] not in ('setting', 'edge')]
    c = copy.deepcopy(cert)
    i = rng.choice(derived)
    f = c['facts'][i]
    if f['type'] == 'REL':
        f['m'] += 1
    else:
        f['k'] += 1
    out.append(('fact_exponent', c))
    # edge removal: drop one edge used by an edge fact
    c = copy.deepcopy(cert)
    c['edges'] = c['edges'][1:]
    out.append(('drop_edge', c))
    # distinct-ray flag must not be needed: setting the flag must not be required (sanity: still passes)
    return out


def main():
    total = rejected = 0
    passed_mut = []
    for fn in sorted(os.listdir(CDIR)):
        if not (fn.startswith('P4_core') and fn.endswith('.json')):
            continue
        cert = json.load(open(os.path.join(CDIR, fn)))
        run(cert)  # original passes
        for name, c in mutations(cert):
            total += 1
            try:
                run(c)
                passed_mut.append((fn, name))
            except Exception:  # noqa: BLE001
                rejected += 1
    print(json.dumps({'mutants': total, 'rejected': rejected, 'accepted': passed_mut}))


if __name__ == '__main__':
    main()
