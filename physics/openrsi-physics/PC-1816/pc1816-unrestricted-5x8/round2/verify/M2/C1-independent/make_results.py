#!/usr/bin/env python3
"""Collect the verifier's machine-readable results for claim C1 into results.json."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    if os.path.exists(p):
        try:
            return json.load(open(p))
        except Exception as e:      # noqa: BLE001
            return {'error': str(e)}
    return None


def tail(name, n=6):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return None
    return open(p).read().strip().split('\n')[-n:]


runs = {}
for f in sorted(glob.glob(os.path.join(HERE, '*.json'))):
    b = os.path.basename(f)
    if b in ('results.json', 'test_enc.json', 'my_certcheck.json', 'rules_numeric.json', 'extra.json'):
        continue
    d = load(b)
    if isinstance(d, dict) and 'result' in d:
        runs[b[:-5]] = {k: d.get(k) for k in ('cores', 'n_cores', 'core_images', 'lex', 'card', 'vars', 'clauses',
                                              'solver', 'result', 'solve_s', 'proof_lines')}
cc = load('my_certcheck.json') or {}
res = {
    'claim': 'C1 (track M2, round 2): coincident-ray steered-basis model, no 4xB game for B <= 11',
    'verifier_folder': HERE,
    'independent_encoding': {
        'code': 'indep_encode.py (written from the model definition; literal class-level semantics; own rule clauses, '
                'own orbit computation, own lex-leader on own variable order, totalizer cardinality)',
        'runs': runs,
        'label': 'exact modulo SAT-solver correctness (UNSAT answers; see vrup checks for proof-checked runs)',
    },
    'encoding_tests': load('test_enc.json') and {k: {kk: vv for kk, vv in v.items() if kk != 'examples'}
                                                  for k, v in load('test_enc.json').items()},
    'certificate_check': {k: ({kk: vv for kk, vv in v.items() if kk != 'rows'} if isinstance(v, dict) else v)
                          for k, v in cc.items()},
    'rules_numeric': load('rules_numeric.json') and {k: v for k, v in load('rules_numeric.json').items()
                                                     if k != 'viol_examples'},
    'vrup_logs': {os.path.basename(f): tail(os.path.basename(f), 3) for f in sorted(glob.glob(os.path.join(HERE, 'vrup_*.log')))},
    'extra': load('extra.json'),
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res, indent=1, default=str)[:6000])
