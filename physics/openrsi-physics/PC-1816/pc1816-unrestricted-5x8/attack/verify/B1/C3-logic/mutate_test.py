#!/usr/bin/env python3
"""Sanity test that indep_check.py is not vacuous: targeted mutations of the 55 P5 certificates must fail.
usage: mutate_test.py CORES_JSON CERT_FILES...
"""
import copy
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402


def run(cert, core, rng, npts=2):
    F, _ = IC.derive_facts(cert, core)
    if cert['method'] == 'combinatorial':
        IC.check_contradiction(cert, F)
        return
    for _ in range(npts):
        vals = [rng.randint(-10 ** 6, 10 ** 6) for _ in range(9)]
        IC.check_algebraic_at(cert, F, IC.Point(vals), final_identity=not cert.get('phase_fix'))
        if cert.get('phase_fix'):
            vals[4] = vals[8] = 0
            IC.check_algebraic_at(cert, F, IC.Point(vals), final_identity=True)


def mutations(cert):
    out = []
    if cert['method'] == 'algebraic':
        ps = cert['positivstellensatz']
        for idx, t in enumerate(ps['terms']):
            if t['coef'] != '0':
                c = copy.deepcopy(cert)
                c['positivstellensatz']['terms'][idx]['coef'] = str(2 * __import__('fractions').Fraction(t['coef']))
                out.append(('double_term_coef', c))
                break
        c = copy.deepcopy(cert)
        c['mode'] = 'A' if cert.get('mode', 'B') == 'B' else 'B'
        out.append(('flip_mode', c))
        if cert.get('phase_fix'):
            c = copy.deepcopy(cert)
            c['phase_fix'] = False
            out.append(('drop_phase_fix', c))
        c = copy.deepcopy(cert)
        c['residuals'][0]['m'] += 1
        out.append(('residual_m', c))
        c = copy.deepcopy(cert)
        c['reference'] = (cert['reference'] + 1) % cert['P']
        out.append(('reference', c))
        if ps['multipliers']:
            c = copy.deepcopy(cert)
            ml = c['positivstellensatz']['multipliers'][0]
            ml['part'] = 'im' if ml['part'] == 're' else 're'
            out.append(('mult_part', c))
        # flip the sign of the first non-REF expression coefficient
        for i, s in enumerate(cert['expressions']):
            if s['rule'] != 'REF':
                c = copy.deepcopy(cert)
                for comp in c['expressions'][i]['expr']:
                    if comp:
                        comp[0][1] = str(-__import__('fractions').Fraction(comp[0][1]) + 1)
                        break
                out.append(('expr_coef', c))
                break
    else:
        c = copy.deepcopy(cert)
        cc = c['contradiction']
        if cc['rule'] == 'positivity':
            # point the contradiction at a different REL fact of another pair
            rels = [f['id'] for f in cert['facts'] if f['type'] == 'REL' and f['id'] != cc['rel']]
            cc['rel'] = rels[0]
        elif cc['rule'] == 'distinct_rays':
            c['assumptions']['distinct_rays'] = False
        elif cc['rule'] == 'self_orthogonal':
            cc['fact'] = [f['id'] for f in cert['facts'] if f['type'] == 'REL' and f['a'] != f['b']][-1]
        out.append(('contradiction', c))
        # change one derived PROP fact exponent
        for i, f in enumerate(cert['facts']):
            if f['type'] == 'PROP':
                c = copy.deepcopy(cert)
                c['facts'][i]['k'] += 1
                out.append(('prop_k', c))
                break
    # drop one edge from the certificate's edge list (edge-set comparison must catch it)
    c = copy.deepcopy(cert)
    c['edges'] = c['edges'][1:]
    out.append(('drop_edge', c))
    return out


def main():
    cores = json.load(open(sys.argv[1]))['cores']
    rng = random.Random(7)
    tally = {}
    survivors = []
    for fn in sys.argv[2:]:
        cert = json.load(open(fn))
        k = cert['source']['core_index']
        for name, c in mutations(cert):
            saved = {frozenset((IC.V(u), IC.V(v))) for u, v in cores[k]}
            have = {frozenset((IC.V(u), IC.V(v))) for u, v in c['edges']}
            try:
                IC.req(saved == have, 'edges')
                run(c, cores[k], rng)
                ok = True
            except Exception:
                ok = False
            tally.setdefault(name, [0, 0])
            tally[name][0] += 1
            if ok:
                tally[name][1] += 1
                survivors.append((os.path.basename(fn), name))
    print(json.dumps({'mutations': tally, 'survivors': survivors}, indent=1))


if __name__ == '__main__':
    main()
