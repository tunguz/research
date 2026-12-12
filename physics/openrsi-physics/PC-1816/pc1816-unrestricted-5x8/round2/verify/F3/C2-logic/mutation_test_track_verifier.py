#!/usr/bin/env python3
"""Mutation tests of the track's check_cert (verify_wcert_fourier.py, imported read-only):
for every certificate apply corruptions that must be rejected and count rejections."""
import json, sys, os
from fractions import Fraction
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
sys.dont_write_bytecode = True
sys.path.insert(0, FAM)
import verify_wcert_fourier as T

certs = json.load(open(os.path.join(FAM, 'data', 'wcert_fourier.json')))
stats = {'original_accepted': 0, 'negate_H0_rejected': 0, 'negate_all_rejected': 0,
         'shift_all_by_lambda_rejected': 0, 'nonhermitian_rejected': 0, 'n': 0}
for name, c in sorted(certs.items()):
    rb = [[T.ray((r[0], r[1])) for r in B] for B in c['exact_rays']]
    Hs = [[[T.gauss(Fraction(p), Fraction(q)) for p, q in row] for row in H] for H in c['H']]
    words = [tuple(w) for w in c['words']]
    stats['n'] += 1
    stats['original_accepted'] += T.check_cert(rb, Hs, words)
    neg = lambda H: [[T.sub(T.ZERO, x) for x in row] for row in H]
    stats['negate_H0_rejected'] += not T.check_cert(rb, [neg(Hs[0])] + Hs[1:], words)
    stats['negate_all_rejected'] += not T.check_cert(rb, [neg(H) for H in Hs], words)
    # shift each H_j by +t I with t = 2/r (sum shifts by +2 I; lambda_min(-sum H) is about 1)
    r = len(Hs)
    t = T.rat(Fraction(2, r))
    sh = [[[T.add(H[i][j], t) if i == j else H[i][j] for j in range(3)] for i in range(3)] for H in Hs]
    stats['shift_all_by_lambda_rejected'] += not T.check_cert(rb, sh, words)
    H0 = [row[:] for row in Hs[0]]
    H0[0][1] = T.add(H0[0][1], T.gauss(0, 1))      # breaks Hermiticity (only one side changed)
    stats['nonhermitian_rejected'] += not T.check_cert(rb, [H0] + Hs[1:], words)
print(json.dumps(stats))
json.dump(stats, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'mutation_test_track_verifier.json'), 'w'), indent=1)
