#!/usr/bin/env python3
"""Re-find low in-region points for a core at given fixed states with the exact-unitary RLM,
save them, re-score with the track's region_real.Problem.cost (closed mode, state mapped exactly
through Region.params), and continue them with the track's own MINPACK LM (region_real.Problem.solve,
free state over the region).  Usage: python verify_point.py CORE s2,s3[;s2,s3...] [starts] [it2]
"""
import json
import os
import sys

import numpy as np
from scipy.optimize import brentq

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rlm  # noqa: E402

RR = rlm.RR


def t_of_state(m, s2, s3):
    """Invert the bilinear region map: (s2, s3) -> (u, v) -> t (closed mode)."""
    R = RR.Region(m, 'closed')

    def s_of(u, v):
        s, _, _ = R.amplitudes(u, v)
        return s

    # for fixed v, s3(u, v) is affine in u; solve for u(v) and then match s2 by bisection in v
    def u_of_v(v):
        a = s_of(0.0, v)[1]
        b = s_of(1.0, v)[1]
        return (s3 - a) / (b - a)

    def f(v):
        return s_of(u_of_v(v), v)[0] - s2

    v = brentq(f, 1e-14, 1.0 - 1e-14, xtol=1e-16)
    u = u_of_v(v)
    t = R.params(u, v)
    s = R.info(t)['amplitudes_s1_1']
    return t, (u, v), s


if __name__ == '__main__':
    k = int(sys.argv[1])
    states = [tuple(float(x) for x in st.split(',')) for st in sys.argv[2].split(';')]
    starts = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    it2 = int(sys.argv[4]) if len(sys.argv) > 4 else 30000
    edges, P = rlm.load_core(k)
    out_f = os.path.join(HERE, f'verify_point_core{k}.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    for (s2, s3) in states:
        c = rlm.Core(P, edges, 13, (s2, s3))
        ends = []
        for s in range(starts):
            U, _ = c.random_start(np.random.default_rng(424242 + s))
            U, _, cc, _ = c.lm(U, None, iters=1500)
            ends.append((cc, s, U))
        ends.sort(key=lambda e: e[0])
        best = None
        for cc, s, U in ends[:3]:
            U2, _, c2, it, hist = c.lm(U, None, iters=it2, hist_every=it2 // 6)
            if best is None or c2 < best[0]:
                best = (c2, s, U2, hist)
        c2, s, U2, hist = best
        # re-score with the track's code at the same state
        t, uv, s_back = t_of_state(13, s2, s3)
        pb = RR.Problem(P, edges, 13, 'closed')
        V = np.concatenate([U2[x].T for x in range(P)])
        z = np.concatenate([V.real.ravel(), V.imag.ravel(), t])
        rr = pb.cost(z)
        inf = pb.state_info(z)
        d = pb.describe(z, edges)
        # continue with the track's own LM (free state on the region, closed mode)
        c3, z3, nf = pb.solve(max_nfev=25000, z0=z)
        inf3 = pb.state_info(z3)
        rec = {'state': [1.0, s2, s3], 'state_roundtrip': s_back, 'starts': starts, 'it2': it2,
               'rlm_cost': c2, 'rlm_history': [(int(a), float(b)) for a, b in hist],
               'region_real_cost_same_point': rr, 'interior(triangle_slack>1e-8)': bool(RR.interior(inf)),
               'triangle_slack': inf['triangle_slack'], 'bound_slack_2m': inf['bound_slack_2m'],
               'min_ray_distance_across_settings': d['min_ray_distance_across_settings'],
               'max_orthonormality_defect': d['max_orthonormality_defect'],
               'track_LM_continuation': {'cost': c3, 'nfev': int(nf), 's': inf3['amplitudes_s1_1'],
                                         'active': inf3['active'], 'triangle_slack': inf3['triangle_slack'],
                                         'interior': bool(RR.interior(inf3))},
               'z_region_real': z.tolist()}
        out[f'{s2:.6f},{s3:.6f}'] = rec
        json.dump(out, open(out_f, 'w'))
        print(f'core {k} state (1,{s2},{s3:.6f}) [roundtrip {np.round(s_back, 9).tolist()}]: RLM {c2:.3e} '
              f'hist {[f"{h[1]:.2e}" for h in hist]}; region_real cost at same point {rr:.3e} '
              f'(tri slack {inf["triangle_slack"]:.2e}, 2m slack {inf["bound_slack_2m"]:.1e}, interior {RR.interior(inf)}, '
              f'dmin {d["min_ray_distance_across_settings"]:.1e}); track LM continuation {c3:.3e} at '
              f's={np.round(inf3["amplitudes_s1_1"], 6).tolist()} {inf3["active"]} interior {RR.interior(inf3)}', flush=True)
