#!/usr/bin/env python3
"""Exact check of class membership maps: build the second member exactly from the
seed with generator read from its name (Z6c_ab -> (a, b)), check it matches the
stored float configuration, and check EXACTLY that U * (representative) equals it
as a set of bases (U monomial: perm + 6th-root phases found by indep_check)."""
import json, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic
cfgs = {e['name']: e for e in json.load(open(ic.CFG))}
R = json.load(open('indep_check_results.json'))
out = {}
for tag, fn, other, gen2 in [('c152', 'pairsW_c152.json', 'eis21_23:Z6c_23_o6', (2, 3)),
                             ('c157', 'pairsW_c157.json', 'eis21_23:Z6c_31_o6', (3, 1))]:
    cert = json.load(open(os.path.join(ic.CERTDIR, fn)))
    cols = [[ic.Q(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    A = ic.build_config(cols, tuple(cert['gen']))
    B = ic.build_config(cols, gen2)
    okB, _ = ic.config_match([ic.to_float_basis(b) for b in B], ic.float_cfg(cfgs[other]))
    mp = R[tag]['class_members'][other]
    p, e = mp['perm'], mp['phase_exponents_z']
    d = [ic.zpow(k) for k in e]
    UA = [[[d[i] * (u[p[i]].cj() if mp['conj'] else u[p[i]]) for i in range(3)] for u in b] for b in A]
    def same_basis(X, Y):
        return all(any(ic.same_ray(u, v) for v in Y) for u in X) and all(any(ic.same_ray(v, u) for u in X) for v in Y)
    exact_eq = len(UA) == len(B) and all(sum(1 for Y in B if same_basis(X, Y)) == 1 for X in UA)
    out[tag] = {'other_member': other, 'gen_from_name': gen2, 'exact_build_matches_stored_float': okB,
                'map': mp, 'U_rep_equals_member_exactly': exact_eq}
    print(tag, out[tag])
json.dump(out, open('members_exact.json', 'w'), indent=1)
