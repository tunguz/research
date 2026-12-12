#!/usr/bin/env python3
"""C5 adversarial audit of attack/exact/certify/check_certificates.py (standard library only).

1. Well-formedness scan of every saved certificate: every monomial (expressions, residual
   polynomials, Positivstellensatz multipliers) must be a list of exactly 9 nonnegative Python
   ints; every coefficient must parse as a Fraction; atom names must be known.  The checker
   itself does NOT enforce this (P_load accepts any tuple), so this scan is needed before an
   acceptance can be read as a proof.
2. Forged certificate: a realizable 3-setting, 5-edge graph (realization in realize_forged.py)
   with a Laurent multiplier d0 * a01^(-1).  If check_certificate accepts it, the checker has a
   soundness gap for malformed (negative-exponent) monomials.
3. Same forged certificate with the exponent vector made well-formed -> must be rejected.

usage: python3 -B audit_checker.py CERT_DIR
"""
import copy
import json
import os
import sys
from fractions import Fraction

CERTIFY = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       '..', '..', '..', 'exact', 'certify'))
sys.path.insert(0, CERTIFY)
import check_certificates as C  # noqa: E402

KNOWN = set(C.STRICT) | {f'sq{k}' for k in range(3, 9)}


def bad_mono(m):
    return not (isinstance(m, list) and len(m) == 9 and all(type(e) is int and e >= 0 for e in m))


def scan(cert):
    issues = []
    if cert['method'] != 'algebraic':
        return issues
    for e in cert['expressions']:
        if e['rule'] == 'REF':
            continue
        for comp in e['expr']:
            for item in comp:
                if bad_mono(item[0]):
                    issues.append(('expr', item[0]))
                for c in item[1:]:
                    Fraction(c)
        for nm in e.get('removed', []):
            if nm not in C.STRICT:
                issues.append(('removed', nm))
    for r in cert['residuals']:
        for item in r['poly']:
            if bad_mono(item[0]):
                issues.append(('residual', item[0]))
            for c in item[1:]:
                Fraction(c)
    ps = cert['positivstellensatz']
    for mlt in ps['multipliers']:
        for mono, c in mlt['poly']:
            if bad_mono(mono):
                issues.append(('multiplier', mono))
            Fraction(c)
    for t in ps['terms']:
        for nm in t['atoms']:
            if nm not in KNOWN:
                issues.append(('atom', nm))
        if Fraction(t['coef']) < 0:
            issues.append(('negative coef', t['coef']))
    return issues


def mono(**kw):
    names = ['d0', 'd1', 'd2', 'a01', 'b01', 'a02', 'b02', 'a12', 'b12']
    return [kw.get(n, 0) for n in names]


def forged(laurent=True):
    """Graph (P=3): (1,0)-(0,1), (1,0)-(0,2), (2,0)-(0,0), (2,0)-(0,2), (1,0)-(2,0).
    Derivation: (1,0) ~ K(0,0) and (2,0) ~ K(0,1) by perp; residual of edge (1,0)-(2,0) in mode B,
    reference 0: (X e0)^* adj(X) (X e1) = det(X) * X_01  ->  r = a01 + i b01.
    r = 0 is satisfiable by PD X (X_01 = 0), so the graph is realizable (see realize_forged.py).
    Forged identity: (d0 * a01^-1) * Re r = d0.
    """
    def rel(i, a, b, m, rule):
        return {'type': 'REL', 'a': list(a), 'b': list(b), 'm': m, 'rule': rule, 'premises': [], 'id': i}
    facts = [rel(0, (0, 0), (0, 1), 1, 'setting'), rel(1, (0, 0), (0, 2), 1, 'setting'),
             rel(2, (0, 1), (0, 2), 1, 'setting'),
             rel(3, (1, 0), (0, 1), 0, 'edge'), rel(4, (1, 0), (0, 2), 0, 'edge'),
             rel(5, (2, 0), (0, 0), 0, 'edge'), rel(6, (2, 0), (0, 2), 0, 'edge'),
             rel(7, (1, 0), (2, 0), 0, 'edge'),
             {'type': 'PROP', 'a': [1, 0], 'b': [0, 0], 'k': 1, 'rule': 'perp', 'premises': [3, 4, 0, 1],
              'pair': [[0, 1], [0, 2]], 'j': 0, 'indep': {'kind': 'rel', 'fact': 2}, 'id': 8},
             {'type': 'PROP', 'a': [2, 0], 'b': [0, 1], 'k': 1, 'rule': 'perp', 'premises': [5, 6, 0, 2],
              'pair': [[0, 0], [0, 2]], 'j': 0, 'indep': {'kind': 'rel', 'fact': 1}, 'id': 9}]
    one = '1'
    # V(1,0) = X e0 = (d0, a01 - i b01, a02 - i b02);  V(2,0) = X e1 = (a01 + i b01, d1, a12 - i b12)
    v10 = [[[mono(d0=1), one, '0']],
           [[mono(a01=1), one, '0'], [mono(b01=1), '0', '-1']],
           [[mono(a02=1), one, '0'], [mono(b02=1), '0', '-1']]]
    v20 = [[[mono(a01=1), one, '0'], [mono(b01=1), '0', one]],
           [[mono(d1=1), one, '0']],
           [[mono(a12=1), one, '0'], [mono(b12=1), '0', '-1']]]
    expressions = [{'v': [0, 0], 'rule': 'REF', 'expr': []}, {'v': [0, 1], 'rule': 'REF', 'expr': []},
                   {'v': [1, 0], 'rule': 'PROPX', 'prop': 8, 'w': [0, 0], 'k': 1, 'removed': [], 'expr': v10},
                   {'v': [2, 0], 'rule': 'PROPX', 'prop': 9, 'w': [0, 1], 'k': 1, 'removed': [], 'expr': v20}]
    residuals = [{'rel': 7, 'a': [1, 0], 'b': [2, 0], 'm': 0, 'removed': ['det'],
                  'poly': [[mono(a01=1), one, '0'], [mono(b01=1), '0', one]]}]
    lam = mono(d0=1, a01=-1) if laurent else mono(d0=1)
    return {'method': 'algebraic', 'P': 3,
            'edges': [[[1, 0], [0, 1]], [[1, 0], [0, 2]], [[2, 0], [0, 0]], [[2, 0], [0, 2]], [[1, 0], [2, 0]]],
            'assumptions': {'distinct_rays': False, 'schmidt_rank': 3}, 'power_limit': 4,
            'facts': facts, 'reference': 0, 'mode': 'B', 'expressions': expressions, 'residuals': residuals,
            'positivstellensatz': {'degree': 1,
                                   'multipliers': [{'residual': 0, 'part': 're', 'poly': [[lam, one]]}],
                                   'terms': [{'atoms': ['d0'], 'coef': one}]}}


def try_check(cert):
    try:
        C.check_certificate(cert)
        return 'ACCEPTED'
    except Exception as ex:  # noqa: BLE001
        return f'rejected: {type(ex).__name__}: {ex}'


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(CERTIFY, 'certificates')
    files = sorted(f for f in os.listdir(d) if f.endswith('.json'))
    out = {'scanned': len(files), 'algebraic': 0, 'malformed': {}, 'max_exponent': 0}
    for fn in files:
        cert = json.load(open(os.path.join(d, fn)))
        if cert['method'] == 'algebraic':
            out['algebraic'] += 1
        iss = scan(cert)
        if iss:
            out['malformed'][fn] = iss[:5]
    # forged certificates
    f1 = forged(True)
    out['forged_laurent_multiplier'] = try_check(f1)
    out['forged_polynomial_multiplier'] = try_check(forged(False))
    f3 = copy.deepcopy(f1)
    f3['phase_fix'] = True
    out['forged_laurent_multiplier_phasefix'] = try_check(f3)
    out['forged_scan_issues'] = scan(f1)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'forged_laurent_certificate.json'), 'w') as fh:
        json.dump(f1, fh)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
