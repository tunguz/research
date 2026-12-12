#!/usr/bin/env python3
"""C7 stress test, part 4: sanity check of the improved condition (ii'): s1 > m s3  =>  classical strategy.

Same construction as the track's part D (common northern-hemisphere qubit ray n, each input picks an
outcome with normalised overlap > 1/2 with (c(n),0); pairwise non-orthogonality by the two-vector lemma),
but at spectra just above the IMPROVED threshold, s3 = s1 / (m (1 + slack)), i.e. twice the s3 the
track tested.  Frame families: random POVM frames, the extremal frame (diagonal phases), U(2)-rotated
extremal frames at s1 = s2 arranged to spread their bad bands over the hemisphere, perturbed extremal
frames, and the track's adversarially optimised structured frames.  Asserts: a common good grid ray
exists, selected vectors pairwise non-orthogonal, every Alice/Bob Born probability of the induced
deterministic strategy is positive.  Writes results/multi_input_check.json.
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F                      # noqa: E402  (unmodified copies of the track's code)
import test_hemisphere as TH            # noqa: E402
from proof_check import perturb_frame   # noqa: E402

OUT = os.path.join(HERE, 'results', 'multi_input_check.json')


def rot_to(e):
    """U(2) whose Bloch rotation maps +z to e."""
    c = F.qubit_ray(e)
    return np.array([[c[0], -np.conj(c[1])], [c[1], np.conj(c[0])]])


def main():
    t0 = time.time()
    rng = np.random.default_rng(424242)
    grid = F.hemisphere_grid(200000, rotate=0.123)
    grid_c = F.hemisphere_grid(6000, rotate=0.3)
    adv = []
    s_ref = np.array([1.0, 0.7, 0.04])
    for K in (2, 3, 4):
        x0 = rng.normal(size=5 * K)
        for tau in (2e-2, 5e-3):
            o = minimize(lambda x: -TH.smooth_bad(TH.structured_frame(x, K, s_ref), grid_c, tau),
                         x0, method='Powell', options=dict(maxiter=3000))
            x0 = o.x
        adv.append((x0, K))
    recs = []
    for case in range(160):
        nX = int(rng.integers(2, 8))
        nY = int(rng.integers(2, 12))
        m = nX + nY
        s2 = 1.0 if case % 2 == 0 else rng.uniform(0.5, 1.0)
        slack = [1e-3, 1e-2, 0.1, 1.0][case % 4]
        r = 1.0 / (m * (1 + slack))                 # s1 = 1 > m r  (improved threshold)
        s = np.array([1.0, max(s2, r), r])
        frames_all = []
        for x in range(m):
            kind = int(rng.integers(5))
            if kind == 0:
                V = F.filtered_frame(F.random_povm(int(rng.integers(2, 9)), rng, 1), s,
                                     'A' if x < nX else 'B')[1]
            elif kind == 1:
                V = TH.extremal_frame(s)
            elif kind == 2:
                V = perturb_frame(TH.extremal_frame(s), s, 10 ** rng.uniform(-3, -1), rng,
                                  extra_rows=int(rng.integers(0, 3)))
            elif kind == 3:
                xbest, K = adv[int(rng.integers(len(adv)))]
                V = TH.structured_frame(xbest, K, s)
            else:
                V = TH.extremal_frame(s)
            ph = np.exp(1j * rng.uniform(0, 2 * np.pi, size=3))
            V = V * ph[None, :]
            if s[0] == s[1]:
                if kind == 4:   # spread bad bands {0 <= n.e <= r}: e at golden-angle azimuths, tilt ~ x/m
                    tilt = np.pi / 2 * (x / max(m - 1, 1))
                    az = 2.39996 * x
                    e = np.array([np.sin(tilt) * np.cos(az), np.sin(tilt) * np.sin(az), np.cos(tilt)])
                    U2 = rot_to(e)
                else:
                    U2 = F.random_isometry(2, 2, rng)
                V = np.concatenate([V[:, :2] @ U2.T, V[:, 2:]], axis=1)
            assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-10)
            frames_all.append(V)
        bads = [F.bad_measure(V, grid) for V in frames_all]
        margins = np.stack([F.good_matrix(V, grid) for V in frames_all], axis=1)
        union_bad = float(np.mean(margins.min(axis=1) <= 0))
        sel, n, marg = F.select_hemisphere(frames_all, grid)
        assert sel is not None, ("construction failed", s, m, bads)
        inner = F.all_inner_min(frames_all, sel)
        assert inner > 0
        A = [TH.povm_from_frame(V, s, 'A') for V in frames_all[:nX]]
        B = [TH.povm_from_frame(V, s, 'B') for V in frames_all[nX:]]
        pmin = min(F.quantum_prob(s, A[x][sel[x]], B[y][sel[nX + y]]) for x in range(nX) for y in range(nY))
        assert pmin > 0
        recs.append(dict(m=m, s=list(map(float, s)), slack=slack, sum_bad=float(sum(bads)),
                         max_bad_over_r=float(max(bads) / r), union_bad=union_bad,
                         min_inner=float(inner), min_born=float(pmin), margin=float(marg)))
    summary = dict(cases=len(recs), all_succeeded=True,
                   max_single_bad_over_r=max(d['max_bad_over_r'] for d in recs),
                   max_sum_bad=max(d['sum_bad'] for d in recs),
                   max_union_bad=max(d['union_bad'] for d in recs),
                   min_inner=min(d['min_inner'] for d in recs),
                   min_born=min(d['min_born'] for d in recs),
                   min_margin=min(d['margin'] for d in recs), seconds=time.time() - t0)
    print(summary, flush=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(dict(description=__doc__, summary=summary, cases=recs), open(OUT, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
