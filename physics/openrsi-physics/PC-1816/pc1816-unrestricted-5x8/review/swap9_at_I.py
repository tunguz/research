#!/usr/bin/env python3
"""Role-swapped Cabello at the maximally entangled state.  The fixed projective party has Cabello's NINE bases
{e_k, e_i + p e_j, e_i - p e_j}; the other party is free.  Beating the record needs it to manage with 4 settings.
  1. projective settings only: columns, LP, exact integer cover;
  2. arbitrary POVMs: column generation;
  3. integrality: complementary-slackness test for a 4-setting cover (see slack.py).
Output: stdout and results/swap9_at_I.json.   NUMERICAL."""
import common
import json
import os

import numpy as np
import core
import povm_check
import slack
from cover import cover_within, lp_cover_bound, maximal_masks
from evaluator import Config

common.check_nine()
alice = core.alice_from('e57', common.NINE)
C = Config(alice)
nb = len(C.words)
out = {'bases': common.NINE, 'words': nb}

masks = C.candidate_masks(include_free=False)
pm = maximal_masks(list(masks))
out['special_lines'] = C.summary()
out['projective_maximal_columns'] = sorted([common.popcount(m) for m in pm], reverse=True)
out['projective_lp'] = float(lp_cover_bound(pm, nb))
for k in range(3, 10):
    if cover_within(pm, C.ALL, k) is not None:
        out['projective_integer_cover'] = k
        break
print('1. projective settings: %d maximal columns, sizes %s, LP %.4f, integer cover %s'
      % (len(pm), sorted(set(out['projective_maximal_columns']), reverse=True), out['projective_lp'], out.get('projective_integer_cover')), flush=True)

tstar, conv, cols = povm_check.column_generation(alice, verbose=False, max_iter=80, node_limit=400000, return_cols=True)
out['povm_fractional_cover'] = float(tstar)
out['cg_converged'] = bool(conv)
print('2. arbitrary POVMs: fractional cover %.6f, column generation converged %s' % (tstar, conv), flush=True)

_, mu = povm_check.lp_dual(cols, nb)
supp = slack.dual_support(mu)


def describe(w):
    parts = []
    for x, o in enumerate(w):
        r = np.array(alice[x][o], dtype=complex)
        nz = [z for z in r if abs(z) > 1e-12]
        parts.append('axis' if len(nz) == 1 else '%+.0f' % np.angle(nz[1] / nz[0], deg=True))
    return ' '.join(parts)


out['dual_support'] = [{'word': list(C.words[i]), 'weight': float(mu[i]), 'rays': describe(C.words[i])} for i in supp]
print('3. dual: %d words, total weight %.6f' % (len(supp), float(sum(mu[i] for i in supp))))
for d in out['dual_support']:
    print('     %.4f  %s  (%s)' % (d['weight'], d['word'], d['rays']))
cone = povm_check.Cone(C)
tight, top = slack.tight_sets(cone, mu, supp)
K = int(round(tstar))
sp = slack.splits(supp, tight, K)
out.update({'largest_single_povm_weight': top, 'tight_sets': len(tight), 'splits_into_%d' % K: len(sp)})
print('   largest weight one POVM excludes: %.6f; tight sets: %d; splits of the support into %d tight sets: %d'
      % (top, len(tight), K, len(sp)))
print('   =>', 'no %d-setting cover at G = I' % K if not sp else 'inconclusive for this dual (splits exist)')
json.dump(out, open(os.path.join(common.RES, 'swap9_at_I.json'), 'w'), indent=1)
