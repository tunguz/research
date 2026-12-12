#!/usr/bin/env python3
"""Two side checks for claim K3 (numerical; uses cp2_strategy_check.py helpers, not the track's code).

R1  Robustness of the CP^2 witnesses in cp2_strategy.json: round every witness ray e to 3 decimals,
    renormalise, and recompute the min margin for both variants (must stay > 0).
R2  Per-rule vs combined reading of 'no common-ray argument with these thresholds' (top-block rays only):
    5x8 at s1 = s2, Alice = 5 symmetric E' copies at directions j pi/5, Bob = 5 copies at the midpoints
    j pi/5 + pi/10 plus 3 duplicates.  The asymmetric variants (P = Alice, P = Bob) are defeated iff
    x >= sin(pi/10) = 0.30902, the threshold-1/2 variant (all 13 inputs) iff x >= 2 sin(pi/20) = 0.31287.
    So for x in [0.30902, 0.31287) this configuration defeats each asymmetric variant but NOT the
    threshold-1/2 variant: the per-rule limits do not automatically combine into a single configuration
    defeating every variant.  (Equally spaced Bob directions do worse: union max gap >= 22.5 deg, so the
    threshold-1/2 variant survives up to x = 2 sin(pi/16) = 0.390.)
Writes combined_and_robustness.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cp2_strategy_check as Q   # noqa: E402


def top_best(Fs, thr):
    return max(Q.margins(Fs, Q.ray([np.pi / 2, ph, 0, 0]), thr) for ph in np.linspace(0, 2 * np.pi, 72001))


def main():
    out = {'R1': [], 'R2': []}
    data = json.load(open(os.path.join(HERE, 'cp2_strategy.json')))
    for r in data:
        nX, nY, x, off = r['nX'], r['nY'], r['x'], r['bob_offset']
        A = [Q.sym_frame(j * np.pi / nX, x) for j in range(nX)]
        B = [Q.sym_frame(j * np.pi / nY + off, x) for j in range(nY)]
        for name, c in r['cp2'].items():
            e = np.round(np.array(c['e_real']), 3) + 1j * np.round(np.array(c['e_imag']), 3)
            e = e / np.linalg.norm(e)
            if name == 'asym_P_Alice':
                m = Q.margins(A, e, 1 - Q.a_auto(e, x))
            else:
                m = Q.margins(A + B, e, 0.5)
            rec = dict(nX=nX, nY=nY, x=x, variant=name, margin_rounded_e=m, still_good=bool(m > 0))
            out['R1'].append(rec)
            print('R1', rec, flush=True)
    # R2
    for x in (0.3095, 0.3110, 0.3125, 0.3135, 0.3200):
        A = [Q.sym_frame(j * np.pi / 5, x) for j in range(5)]
        Bdirs = [j * np.pi / 5 + np.pi / 10 for j in range(5)] + [np.pi / 10, 3 * np.pi / 10, 5 * np.pi / 10]
        B = [Q.sym_frame(d, x) for d in Bdirs]
        T = 2 + x
        rec = dict(x=x,
                   asym_P_Alice=top_best(A, 1 - 1 / T),
                   asym_P_Bob=top_best(B, 1 - 1 / T),
                   half_all=top_best(A + B, 0.5),
                   thresholds=dict(asym=float(np.sin(np.pi / 10)), half=float(2 * np.sin(np.pi / 20))))
        rec['all_topblock_variants_defeated'] = bool(max(rec['asym_P_Alice'], rec['asym_P_Bob'], rec['half_all']) <= 1e-12)
        out['R2'].append(rec)
        print('R2', rec, flush=True)
    json.dump(out, open(os.path.join(HERE, 'combined_and_robustness.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
