#!/usr/bin/env python3
"""Mutation tests for indep_check.py: every mutated certificate must be rejected.
Mutations are applied in memory to copies of the 29 M1 certificates (nothing is written outside
this folder)."""
import copy
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
cores = {'M1': json.load(open(os.path.join(E, 'state_5x8_final.json')))['cores']}
rng = random.Random(20261207)


def accepts(cert):
    try:
        IC.check_one(cert, cores)
        return True
    except (IC.Bad, KeyError, ValueError, TypeError, IndexError):
        return False


def mutations(cert):
    out = []
    ps = cert['positivstellensatz']
    # 1. perturb a term coefficient
    c = copy.deepcopy(cert)
    t = rng.randrange(len(c['positivstellensatz']['terms']))
    from fractions import Fraction
    c['positivstellensatz']['terms'][t]['coef'] = str(Fraction(c['positivstellensatz']['terms'][t]['coef']) + Fraction(1, 7))
    out.append(('term coef +1/7', c))
    # 2. drop a term
    c = copy.deepcopy(cert)
    del c['positivstellensatz']['terms'][rng.randrange(len(ps['terms']))]
    out.append(('drop term', c))
    # 3. perturb a multiplier coefficient
    c = copy.deepcopy(cert)
    m = rng.randrange(len(ps['multipliers']))
    mon = c['positivstellensatz']['multipliers'][m]['poly'][0]
    mon[1] = str(Fraction(mon[1]) + Fraction(1, 3))
    out.append(('multiplier coef', c))
    # 4. flip multiplier part re<->im
    c = copy.deepcopy(cert)
    mm = c['positivstellensatz']['multipliers'][m]
    mm['part'] = 'im' if mm['part'] == 're' else 're'
    out.append(('multiplier part flip', c))
    # 5. perturb a residual polynomial
    c = copy.deepcopy(cert)
    r = rng.randrange(len(c['residuals']))
    item = c['residuals'][r]['poly'][0]
    item[1] = str(Fraction(item[1]) + 1)
    out.append(('residual poly', c))
    # 6. perturb a non-REF expression
    nonref = [i for i, s in enumerate(cert['expressions']) if s['rule'] != 'REF']
    if nonref:
        c = copy.deepcopy(cert)
        s = c['expressions'][rng.choice(nonref)]
        comp = [k for k in range(3) if s['expr'][k]]
        it = s['expr'][comp[0]][0]
        it[1] = str(Fraction(it[1]) + 3)
        out.append(('expression', c))
    # 7. switch mode
    c = copy.deepcopy(cert)
    c['mode'] = 'B' if cert.get('mode', 'B') == 'A' else 'A'
    out.append(('mode switch', c))
    # 8. remove phase fix where present
    if cert.get('phase_fix'):
        c = copy.deepcopy(cert)
        c['phase_fix'] = False
        out.append(('phase_fix off', c))
    # 9. delete one edge from the certificate edge list (edge facts must then fail, and core match fails)
    c = copy.deepcopy(cert)
    del c['edges'][rng.randrange(len(c['edges']))]
    out.append(('drop edge', c))
    # 10. drop edge but also skip core matching (pure soundness of fact checking)
    c = copy.deepcopy(cert)
    used = [f for f in c['facts'] if f['rule'] == 'edge']
    f = rng.choice(used)
    c['edges'] = [e for e in c['edges'] if {tuple(e[0]), tuple(e[1])} != {tuple(f['a']), tuple(f['b'])}]
    c.pop('source', None)
    out.append(('drop used edge, no core match', c))
    # 11. change a derived fact power
    der = [i for i, f in enumerate(cert['facts']) if f['rule'] in ('transfer', 'perp', 'chain')]
    if der:
        c = copy.deepcopy(cert)
        f = c['facts'][rng.choice(der)]
        if f['type'] == 'REL':
            f['m'] += 1
        else:
            f['k'] += 1
        out.append(('fact power +1', c))
    # 12. strict atom replaced by a square atom in all strict terms
    c = copy.deepcopy(cert)
    for t in c['positivstellensatz']['terms']:
        if all(a in IC.POS for a in t['atoms']):
            t['atoms'] = t['atoms'][:-1] + ['sq3']
    out.append(('no strict term', c))
    # 13. negative coefficient
    c = copy.deepcopy(cert)
    t = c['positivstellensatz']['terms'][0]
    t['coef'] = str(-Fraction(t['coef']) - 1)
    out.append(('negative coefficient', c))
    # 14. change reference setting
    c = copy.deepcopy(cert)
    c['reference'] = (cert['reference'] + 1) % cert['P']
    out.append(('reference shift', c))
    # 15. perp independence via distinct rays
    perps = [i for i, f in enumerate(cert['facts']) if f['rule'] == 'perp']
    if perps:
        c = copy.deepcopy(cert)
        c['facts'][perps[0]]['indep'] = {'kind': 'distinct_rays'}
        out.append(('perp distinct-ray indep', c))
    # 16. edge from saved core relabelled wrongly
    c = copy.deepcopy(cert)
    c['edges'][0] = [c['edges'][0][0], [c['edges'][0][1][0], (c['edges'][0][1][1] + 1) % 3]]
    out.append(('edge endpoint changed', c))
    return out


def main():
    certdir = os.path.join(E, 'certificates')
    tot = rej = 0
    accepted = []
    base_ok = 0
    for fn in sorted(os.listdir(certdir)):
        if not fn.endswith('.json'):
            continue
        cert = json.load(open(os.path.join(certdir, fn)))
        base_ok += accepts(cert)
        for name, c in mutations(cert):
            tot += 1
            if accepts(c):
                accepted.append((fn, name))
            else:
                rej += 1
    res = {'genuine_accepted': base_ok, 'mutants': tot, 'rejected': rej, 'accepted_mutants': accepted}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'mutation_test.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
