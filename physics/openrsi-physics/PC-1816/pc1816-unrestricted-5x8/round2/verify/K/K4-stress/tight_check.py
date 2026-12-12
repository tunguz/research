#!/usr/bin/env python3
"""K4-stress step 5: equality cases at s1 > s2 found while stress-testing (side observation).

From the equality conditions of the proof (south cap B = {n_z <= c}; outcomes with h = +z, and
outcomes with h = -z whose slack d vanishes at the south pole):
 (a) asymF (theta = 1 - s2/T): two top outcomes (p=s1, h=+z, q_+) and (p=s2, h=-z, q_-) with
     q_- = s2^2/(s1+s3), q_+ = s3 - q_- (needs s2^2 <= s3 (s1+s3)) give bad set {n_z <= c} of
     measure EXACTLY (s1-s2+s3)/s1 = the asymF bound, also for s1 > s2.
 (b) pdF: the same with q_+ = 0, q_- = s3 (this is E') attains the pdF bound exactly on the curve
     s3 (s1 + s3) = s2^2.
Checked with the independent adaptive quadrature and with the track's exact_measure.  NUMERICAL.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C
import indep as I


def frame_two(s, q_plus, q_minus):
    s1, s2, s3 = s
    return C.frame_from_data([(s1, np.array([0, 0, 1.0]), q_plus), (s2, np.array([0, 0, -1.0]), q_minus)], s)


def main():
    out = dict(asymF=[], pdF_curve=[], pdF_off_curve=[])
    for s in ([1, 0.02, 0.002], [1, 0.3, 0.1], [1, 0.5, 0.3], [1, 0.9, 0.7], [1, 0.95, 0.9]):
        s = np.array(s, dtype=float)
        s1, s2, s3 = s
        qm = s2 ** 2 / (s1 + s3)
        if qm > s3:
            out['asymF'].append(dict(s=list(s), feasible=False))
            continue
        V = frame_two(s, s3 - qm, qm)
        mq, e = I.measure_quad(V, 'asymF', s)
        out['asymF'].append(dict(s=list(s), feasible=True, quad=mq, bound=I.bound('asymF', s), ratio=mq / I.bound('asymF', s),
                                 track_exact_4000=C.exact_measure(V, 'asymF', s, 4000) / I.bound('asymF', s)))
    for s3 in (0.05, 0.2, 0.4, 0.6):
        s2 = np.sqrt(s3 * (1 + s3))
        if s2 > 1:
            continue
        s = np.array([1.0, s2, s3])
        V = I.frame_Ep(s)
        mq, e = I.measure_quad(V, 'pdF', s)
        out['pdF_curve'].append(dict(s=list(s), condition_i=bool(1 < s2 + s3), quad=mq, bound=I.bound('pdF', s),
                                     ratio=mq / I.bound('pdF', s),
                                     track_exact_4000=C.exact_measure(V, 'pdF', s, 4000) / I.bound('pdF', s)))
        for f in (0.9, 1.1):
            s_off = np.array([1.0, min(1.0, s2 * f), s3])
            if s_off[1] < s3:
                continue
            Vo = I.frame_Ep(s_off)
            out['pdF_off_curve'].append(dict(s=list(s_off), ratio=I.measure_quad(Vo, 'pdF', s_off)[0] / I.bound('pdF', s_off)))
    print(json.dumps(out, indent=1, default=float))
    json.dump(out, open(os.path.join(HERE, 'results', 'tight_check.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
