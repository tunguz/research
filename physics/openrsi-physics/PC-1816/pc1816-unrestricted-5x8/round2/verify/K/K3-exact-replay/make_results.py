#!/usr/bin/env python3
"""Collect the K3 verification outputs into results.json (machine-readable summary)."""
import json
import os

import numpy
import scipy
import sympy

H = os.path.dirname(os.path.abspath(__file__))
L = lambda p: json.load(open(os.path.join(H, p)))
ex = L('results/exact_replay.json')
es = L('results/exact_escape.json')
gr = L('results/general_ray.json')
grk = L('results/general_ray_largeK.json')
rc = L('results/restricted_control.json')
tsym = L('replay_track/results/symbolic_checks.json')
tb = L('replay_track/results/bounds.json')
arch = L('../../../state/constant/results/bounds.json')
out = {
    'claim': 'K3 (track K, construction): limits of the common-ray method at s1 = s2',
    'verdict': {'refuted': False, 'overstated': True},
    'labels': {
        'exact_replay': 'exact (sympy, own code): frames, POVM effects, state, overlaps from explicit qubit rays, bad sets, '
                        'measures, covering lemma',
        'exact_escape': 'exact (sympy): common rays with an e3-component escape the K3 coverings (threshold 1/2: '
                        'symbolic in s3 and azimuth; ray-dependent automatic threshold: algebraic margins for k=3..6, sign '
                        'by 50-digit evaluation)',
        'general_ray_test': 'numerical (Nelder-Mead multi-start), positives re-verified exactly in exact_escape.py',
        'replay_track': "track K's own symbolic_checks.py and test_bounds.py quick, run on copies inside this folder",
    },
    'exact_replay': {'n_checks': len(ex['checks']), 'all_ok': all(v['ok'] for v in ex['checks'].values()),
                     'checks': ex['checks'], 'covering_explicit_points': ex['covering_explicit_points'],
                     'covering_proof': ex['covering_proof'],
                     'Ep_measure_at_s3_over_s_0.7': ex.get('Ep_measure_at_s3_over_s_0.7')},
    'exact_escape': es,
    'general_ray_numerical': {'records': [{k: v for k, v in r.items() if k != 'e'} for r in gr['records']],
                              'thresholds': gr['thresholds'], 'large_k_auto': grk},
    'restricted_ray_control_numerical': rc,
    'track_replay': {
        'symbolic_checks_passed': sum(1 for k, v in tsym.items() if k != 'P9_table' and v.get('ok')),
        'P7_entries': {k: v for k, v in tsym.items() if k.startswith('P7')},
        'part_D_identical_to_archived_bounds_json': tb['D_meridian_coverings'] == arch['D_meridian_coverings'],
        'part_D': tb['D_meridian_coverings'],
    },
    'question_counts': {
        'Ep': 'one input, 3 outcomes (orthonormal basis e1, (e2+-e3)/sqrt2)',
        'asymmetric_covering': 'k inputs of party P, each a 4-outcome rank-one POVM (rotated symmetric frame); to defeat '
                               'both orientations both parties need k such inputs; tested k = 3..6 (track grid), 2..12 '
                               '(exact explicit point), general k (proof)',
        'threshold_half_covering': 'm inputs in total (any split), each a 4-outcome POVM; tested m = 4, 8, 13, 15',
        'game': 'none: every cross pair of rows has nonzero inner product for 0 < s3 < 2, so every deterministic '
                'strategy wins; the claim is a limit-of-method statement and asserts no game',
    },
    'findings': [
        "All construction facts reproduce exactly: E' resolves diag(s,s,s3), is an orthonormal-basis frame, effects PSD and "
        "complete; its bad set at theta = 1 - s2/T is {-s3(3s+2s3)/(s(2s+s3)) <= n_z <= s3/(2s+s3)} with measure s3/s; the "
        "rotated symmetric frames resolve D for any azimuth, their bad sets are {|n.u| <= s3/s} (asymF/pdF at Delta = 0) and "
        "{|n.u| <= s3/(2s)} (threshold 1/2); k (resp. m) such zones cover S^2 iff s3/s1 >= sin(pi/2k) (resp. "
        "2 sin(pi/2m)).",
        "Caveat 1 (minor): E' attains the bound only for s3/s1 <= (sqrt5-1)/2 ~ 0.618 (band leaves [-1,1] beyond; at "
        "s3 = s1 its measure is 2/3 < 1). The symmetric 4-outcome frame attains s3/s1 for every s3 <= s1, so the 1/k "
        "conclusion is unaffected.",
        "Caveat 2 (scope): the coverings defeat only common rays of the proof's family e(n) = (c(n),0). A common ray "
        "with an e3-component is equally valid for the threshold-1/2 rule (two-vector lemma) and for the asymmetric rule "
        "with the ray-dependent automatic threshold e^dag D e/T (rule 4d's formula). e* = (1,0,sqrt s3)/sqrt(1+s3) is "
        "good for every symmetric frame at threshold 1/2 for every s3 > 0 and every m (exact), and explicit rays escape "
        "the k-copy asymmetric coverings for k = 3..6 (exact) and k up to 30 (numerical), over the whole range up to "
        "s3 = s1. So 'no common-ray argument' holds only for common qubit rays.",
    ],
    'environment': {'numpy': numpy.__version__, 'scipy': scipy.__version__, 'sympy': sympy.__version__},
    'files': sorted(os.path.relpath(os.path.join(dp, f), H) for dp, _, fs in os.walk(H) for f in fs
                    if not f.endswith('.pyc')),
}
json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1, default=str)
print('written results.json;', out['exact_replay']['n_checks'], 'exact replay checks, all ok =', out['exact_replay']['all_ok'],
      '; escape checks ok =', all(v['ok'] for v in es['checks'].values()),
      '; part D identical =', out['track_replay']['part_D_identical_to_archived_bounds_json'],
      '; track symbolic checks =', out['track_replay']['symbolic_checks_passed'])
