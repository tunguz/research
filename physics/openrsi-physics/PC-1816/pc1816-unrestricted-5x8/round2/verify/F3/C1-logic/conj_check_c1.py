#!/usr/bin/env python3
"""Steered-convention check for C1: the cert uses Alice OUTCOME vectors u; the
model's steered rays are a = conj(u).  Re-run indep_verify_c1 with every ray
conjugated (definition and cert) and every separator conjugated (Z -> conj Z).
Must pass (G = I is real, so the problem is conjugation invariant)."""
import copy, json, os, sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c1 as IV
orig = IV.build_config
IV.build_config = lambda: [[[IV.C(x) for x in u] for u in B] for B in orig()]
cert = json.load(open(os.path.join(IV.FAM, 'data', 't1_exact_cert.json')))
c2 = copy.deepcopy(cert)
c2['exact_rays'] = [[r if r[0] == 'e' else [r[0], [(-n) % 12 for n in r[1]]] for r in B] for B in c2['exact_rays']]
for cc in c2['certificates']:
    cc['Z'] = [[[re, str(-Fraction(im))] for re, im in row] for row in cc['Z']]
log = IV.main(c2, quiet=True)
print('steered rays a = conj(u), Z -> conj(Z):', json.dumps(log))
# and the unconjugated Z must FAIL against conjugated rays (shows the check is not vacuous)
c3 = copy.deepcopy(cert); c3['exact_rays'] = c2['exact_rays']
try:
    IV.main(c3, quiet=True); print('unconjugated Z with conjugated rays: NOT rejected')
except AssertionError as e:
    print('unconjugated Z with conjugated rays: rejected (%s)' % e)
