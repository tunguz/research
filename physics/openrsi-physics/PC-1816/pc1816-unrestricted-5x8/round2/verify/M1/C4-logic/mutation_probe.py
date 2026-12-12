#!/usr/bin/env python3
"""Targeted probes of check_certificates.py on M1 certificates (mutated copies live only in memory).

  1. phase_fix removed from each phase-fixed certificate  -> does the identity still hold off the slice?
  2. source.core_index pointed at another core            -> edge matching must reject
  3. one certificate edge replaced by another cross edge  -> edge matching / edge facts must reject
  4. source.tag changed to a tag absent from --cores      -> is the edge matching silently skipped?
  5. a Psatz coefficient perturbed                        -> identity must fail
  6. one residual 'removed' atom dropped                  -> residual check must fail
Writes mutation_probe.json.
"""
import copy
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
CK_DIR = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'attack', 'exact', 'certify'))
sys.path.insert(0, CK_DIR)
import check_certificates as CK  # noqa: E402


def run(cert, cores):
    try:
        CK.check_certificate(cert, cores)
        return 'OK'
    except (CK.Fail, KeyError, ValueError, TypeError, IndexError) as ex:
        return f'FAIL: {type(ex).__name__}: {ex}'


def main():
    st = json.load(open(os.path.join(EX, 'state_5x8_final.json')))
    cores = {'M1': st['cores']}
    certs = [json.load(open(os.path.join(EX, 'certificates', f'M1_core{i:04d}.json'))) for i in range(29)]
    out = {}
    out['baseline'] = [run(c, cores) for c in certs]
    # 1
    r1 = {}
    for i, c in enumerate(certs):
        if c.get('phase_fix'):
            m = copy.deepcopy(c)
            m['phase_fix'] = False
            r1[i] = run(m, cores)
    out['phase_fix_removed'] = r1
    # 2
    r2 = {}
    for i, c in enumerate(certs):
        m = copy.deepcopy(c)
        m['source']['core_index'] = (i + 1) % 29
        r2[i] = run(m, cores)
    out['core_index_shifted'] = r2
    # 3
    r3 = {}
    for i, c in enumerate(certs):
        m = copy.deepcopy(c)
        es = {frozenset(map(tuple, e)) for e in m['edges']}
        u, v = m['edges'][0]
        for t in range(3):
            cand = [u, [v[0], (v[1] + 1 + t) % 3]]
            if frozenset(map(tuple, cand)) not in es:
                break
        m['edges'][0] = cand
        r3[i] = (run(m, cores), run(copy.deepcopy(m), None))
    out['edge_replaced_with_cores_and_without'] = r3
    # 4
    r4 = {}
    for i, c in enumerate(certs[:3]):
        m = copy.deepcopy(c)
        m['source']['tag'] = 'ZZ'
        m['source']['core_index'] = 999
        r4[i] = run(m, cores)
    out['tag_absent_from_cores'] = r4
    # 5
    r5 = {}
    from fractions import Fraction
    for i, c in enumerate(certs):
        m = copy.deepcopy(c)
        t = m['positivstellensatz']['terms'][0]
        t['coef'] = str(Fraction(t['coef']) + Fraction(1, 1000))
        r5[i] = run(m, cores)
    out['psatz_coef_perturbed'] = r5
    # 6
    r6 = {}
    for i, c in enumerate(certs):
        m = copy.deepcopy(c)
        done = False
        for r in m['residuals']:
            if r['removed']:
                r['removed'] = r['removed'][1:]
                done = True
                break
        if done:
            r6[i] = run(m, cores)
    out['residual_removed_atom_dropped'] = r6
    json.dump(out, open(os.path.join(HERE, 'mutation_probe.json'), 'w'), indent=1)
    summ = {k: (sum(1 for x in (v if isinstance(v, list) else v.values())
                    if (x if isinstance(x, str) else x[0]).startswith('OK')),
                len(v)) for k, v in out.items()}
    print('number OK / total per probe:', json.dumps(summ))
    print('phase_fix_removed:', json.dumps(r1, indent=0)[:1500])
    print('tag_absent_from_cores:', r4)
    print('edge replaced, without cores:', {i: x[1][:60] for i, x in r3.items()})


if __name__ == '__main__':
    main()
