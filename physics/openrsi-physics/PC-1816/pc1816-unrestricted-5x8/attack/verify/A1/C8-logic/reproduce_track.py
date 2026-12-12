#!/usr/bin/env python3
"""Reproduce the track's C8 evidence (test_triangle.py part B1 -> results/triangle.json
exact_example_* fields) from byte-identical COPIES in ./copied_src (the originals are not run,
so nothing is written into the track's folder), and audit what the numbers mean.

R1  exact_example_naive_inner        (track: 2.2371143170757382e-17)
R2  exact_example_tiebreak_inner_min (track: 1.0000000000000002)
R3  which indices/vectors the naive rule and the tie-break actually picked
R4  origin of the 2.2e-17: exact value is 0; float64 residue of a*a - a*a evaluated with a
    fused multiply-add equals the rounding error of a*a, a = fl(1/sqrt(2)).
R5  tie-break over many random functionals (all seeds 0..1999) on the C8 example: the selected
    pair is never orthogonal; record the min |<v,v'>| (normalized).
R6  full part_B with the track's RNG stream (default_rng(7) after part_A) to confirm the
    remaining part-B numbers reproduce bit-for-bit.
Writes results/reproduce.json.
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, 'copied_src'))
import frames as F            # noqa: E402  (copy of the track's frames.py)
import test_triangle as TT    # noqa: E402  (copy of the track's test_triangle.py)


def main():
    out = {}
    s = np.array([2.0, 1.0, 1.0])
    V1 = np.array([[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1]], dtype=complex) / np.sqrt(2)
    V2 = V1[[1, 0, 2, 3]]
    assert np.allclose(V1.T @ V1.conj(), np.diag(s))
    naive = F.naive_tied_selection([V1, V2])
    r1 = float(abs(np.vdot(V1[naive[0]], V2[naive[1]])))
    sel, kinds = F.select_triangle([V1, V2])
    r2 = float(F.all_inner_min([V1, V2], sel))
    out['R1_naive_inner'] = r1
    out['R2_tiebreak_inner_min'] = r2
    out['R3_naive_indices'] = naive
    out['R3_naive_vectors_times_sqrt2'] = [list(np.round((V1[naive[0]] * np.sqrt(2)).real, 12)),
                                          list(np.round((V2[naive[1]] * np.sqrt(2)).real, 12))]
    out['R3_tiebreak_kinds'] = kinds
    out['R3_tiebreak_indices'] = sel
    out['R3_tiebreak_vectors_times_sqrt2'] = [list(np.round((V1[sel[0]] * np.sqrt(2)).real, 12)),
                                             list(np.round((V2[sel[1]] * np.sqrt(2)).real, 12))]

    # R4: floating-point origin of the 2.2e-17
    a = float(V1[0, 0].real)
    aa = a * a
    exact_err = Fraction(a) * Fraction(a) - Fraction(aa)       # a^2 (exact) - fl(a^2)
    out['R4_a'] = repr(a)
    out['R4_plain_python_sum'] = (V1[0].conj() * V2[0]).sum().real    # elementwise then sum
    out['R4_manual_real_sum'] = a * a + a * (-a) + 0.0
    out['R4_rounding_error_of_a_squared'] = float(exact_err)
    out['R4_abs_matches_track_value'] = bool(abs(abs(float(exact_err)) - r1) < 1e-30)
    try:
        import math
        if hasattr(math, 'fma'):
            out['R4_math_fma_residue'] = math.fma(a, -a, aa)
    except Exception as exc:  # pragma: no cover
        out['R4_math_fma_residue'] = 'unavailable: %r' % (exc,)

    # R5: many random functionals on the example
    worst = np.inf
    for seed in range(2000):
        sel_s, _ = F.select_triangle([V1, V2], rng=np.random.default_rng(seed))
        worst = min(worst, F.all_inner_min([V1, V2], sel_s))
    out['R5_min_normalized_inner_over_2000_seeds'] = float(worst)

    # R6: full part B on the track's RNG stream
    rng = np.random.default_rng(7)
    TT.part_A(rng)
    out['R6_part_B'] = TT.part_B(rng)
    track = json.load(open(os.path.join(HERE, '..', '..', '..', 'state', 'inequalities',
                                        'results', 'triangle.json')))['part_B_tie']
    out['R6_track_part_B'] = track
    out['R6_identical'] = {k: (float(out['R6_part_B'][k]) == float(track[k])) for k in track}

    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'reproduce.json'), 'w') as fh:
        json.dump(out, fh, indent=1, default=float)
    for k, v in out.items():
        print(k, ':', v)


if __name__ == '__main__':
    main()
