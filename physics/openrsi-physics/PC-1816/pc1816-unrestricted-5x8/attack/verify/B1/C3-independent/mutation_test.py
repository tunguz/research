#!/usr/bin/env python3
"""Mutation tests for indep_check.py: every mutated certificate must be rejected."""
import copy
import glob
import json
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic  # noqa: E402


def verify(cert, saved_edges):
    have = {frozenset((ic.V(u), ic.V(v))) for u, v in cert['edges']}
    ic.req(have == saved_edges, 'edges differ')
    facts, rel, prop, used = ic.check_facts(cert, have)
    if cert['method'] == 'combinatorial':
        ic.check_contradiction(cert, facts)
    else:
        ic.check_algebraic(cert, facts)
    return True


def mutations(cert, rng):
    out = []
    if cert['method'] == 'algebraic':
        ps = cert['positivstellensatz']
        # 1 scale a strict term coefficient
        c = copy.deepcopy(cert)
        t = rng.choice(c['positivstellensatz']['terms'])
        t['coef'] = str(Fraction(t['coef']) * 2 + 1)
        out.append(('term_coef', c))
        # 2 flip sign of a multiplier coefficient
        c = copy.deepcopy(cert)
        m = rng.choice(c['positivstellensatz']['multipliers'])
        mono = rng.randrange(len(m['poly']))
        m['poly'][mono][1] = str(-Fraction(m['poly'][mono][1]))
        out.append(('mult_sign', c))
        # 3 drop a term
        c = copy.deepcopy(cert)
        i = rng.randrange(len(c['positivstellensatz']['terms']))
        del c['positivstellensatz']['terms'][i]
        out.append(('drop_term', c))
        # 4 perturb residual polynomial
        c = copy.deepcopy(cert)
        r = rng.choice(c['residuals'])
        it = rng.randrange(len(r['poly']))
        r['poly'][it][1] = str(Fraction(r['poly'][it][1]) + 1)
        out.append(('residual_poly', c))
        # 5 swap mode
        c = copy.deepcopy(cert)
        c['mode'] = 'A' if cert.get('mode', 'B') == 'B' else 'B'
        out.append(('mode_swap', c))
        # 6 residual exponent
        c = copy.deepcopy(cert)
        r = rng.choice(c['residuals'])
        r['m'] = int(r['m']) + 1
        out.append(('residual_m', c))
        # 7 phase fix toggled off
        if cert.get('phase_fix'):
            c = copy.deepcopy(cert)
            c['phase_fix'] = False
            out.append(('phase_off', c))
        # 8 expression exponent
        px = [s for s in cert['expressions'] if s['rule'] == 'PROPX']
        if px:
            c = copy.deepcopy(cert)
            s = rng.choice([s for s in c['expressions'] if s['rule'] == 'PROPX'])
            s['k'] = int(s['k']) + 1
            out.append(('propx_k', c))
        # 9 make every strict term contain a square atom
        c = copy.deepcopy(cert)
        for t in c['positivstellensatz']['terms']:
            if all(a in ic.STRICT for a in t['atoms']):
                t['atoms'] = list(t['atoms']) + ['sq3']
        out.append(('kill_strict', c))
    else:
        # combinatorial: perturb a derived PROP's k
        derived = [f for f in cert['facts'] if f['type'] == 'PROP']
        if derived:
            c = copy.deepcopy(cert)
            f = rng.choice([f for f in c['facts'] if f['type'] == 'PROP'])
            f['k'] = int(f['k']) + 1
            out.append(('prop_k', c))
        der_rel = [f for f in cert['facts'] if f['type'] == 'REL' and f['rule'] == 'transfer']
        if der_rel:
            c = copy.deepcopy(cert)
            f = rng.choice([f for f in c['facts'] if f['type'] == 'REL' and f['rule'] == 'transfer'])
            f['m'] = int(f['m']) + 1
            out.append(('transfer_m', c))
        if cert['assumptions'].get('distinct_rays'):
            c = copy.deepcopy(cert)
            c['assumptions']['distinct_rays'] = False
            out.append(('distinct_off', c))
    # common: drop an edge used by an edge fact (certificate and saved set both lose it)
    c = copy.deepcopy(cert)
    efacts = [f for f in c['facts'] if f['rule'] == 'edge']
    if efacts:
        f = rng.choice(efacts)
        key = frozenset((ic.V(f['a']), ic.V(f['b'])))
        c['edges'] = [e for e in c['edges'] if frozenset((ic.V(e[0]), ic.V(e[1]))) != key]
        out.append(('drop_edge', c))
    return out


def main():
    certdir, statefile = sys.argv[1], sys.argv[2]
    cores = json.load(open(statefile))['cores']
    rng = random.Random(20261206)
    total = rejected = 0
    accepted = []
    for fn in sorted(glob.glob(os.path.join(certdir, 'P5_core*.json'))):
        idx = int(os.path.basename(fn)[7:-5])
        cert = json.load(open(fn))
        saved = {frozenset((ic.V(u), ic.V(v))) for u, v in cores[idx]}
        verify(cert, saved)  # original must pass
        for name, mc in mutations(cert, rng):
            sv = saved if name != 'drop_edge' else {frozenset((ic.V(u), ic.V(v))) for u, v in mc['edges']}
            total += 1
            try:
                verify(mc, sv)
                accepted.append((idx, name))
            except (ic.Bad, KeyError, ValueError, TypeError, AssertionError, IndexError, ZeroDivisionError):
                rejected += 1
    print(json.dumps({'mutants': total, 'rejected': rejected, 'accepted': accepted}))


if __name__ == '__main__':
    main()
