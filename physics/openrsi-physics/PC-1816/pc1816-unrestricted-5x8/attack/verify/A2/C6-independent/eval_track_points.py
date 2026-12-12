#!/usr/bin/env python3
"""Run A': re-evaluate the track's stored best points z_best with OWN residual code, then
polish with own TRF at the fixed state, and (4x11 only, or if --brent) re-minimize over s2 along
the 2m edge (bounded Brent, warm-started inner TRF).  State of z_best recomputed from t with an
own implementation of the documented bilinear quadrilateral map (closed mode).
Usage: python eval_track_points.py SRCLABEL(4x11|5x8) [cores|all] OUT.json [--brent]
"""
import json, os, sys, time
import numpy as np
from scipy.optimize import minimize_scalar
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from myfit import FixedStateCore

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../..'))
TABLE = os.path.join(ROOT, 'attack/state/cores/core_table.json')


def amps_from_t(t, m):
    h = 1.0 / (2 * m)
    P00, P10, P11, P01 = np.array([.5, .5]), np.array([1 - h, h]), np.array([1., h]), np.array([1., 1.])
    u, v = np.sin(t[0]) ** 2, np.sin(t[1]) ** 2
    return (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01


if __name__ == '__main__':
    src, sel, outf = sys.argv[1], sys.argv[2], sys.argv[3]
    brent = '--brent' in sys.argv
    rows = [c for c in json.load(open(TABLE))['cores'] if c['source'] == src]
    if sel != 'all':
        keep = {int(k) for k in sel.split(',')}
        rows = [c for c in rows if c['index'] in keep]
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    for c in rows:
        k = c['index']
        if str(k) in out:
            continue
        core = FixedStateCore(c['edges'])
        m = c['m']; h = 1.0 / (2 * m)
        z = np.array(c['z_best'], float)
        nx = core.nx
        assert len(z) == nx + 2, (len(z), nx)
        s = amps_from_t(z[nx:], m)
        g = np.array([1.0, s[0] ** 2, s[1] ** 2])
        own = core.cost(z[:nx], g)
        pol, xp = core.solve_fixed(g, 0, max_nfev=20000, x0=z[:nx].copy())
        rec = {'table_min_over_region': c['min_residual2_over_region'],
               'table_min_region_LM': c['min_residual2_region_LM'], 'table_found_by': c['min_found_by'],
               'z_best_state_s2_s3_own_map': [float(s[0]), float(s[1])],
               'table_amplitudes': c['amplitudes_s1_1'],
               'own_cost_at_z_best': own, 'own_trf_polish_fixed_state': pol}
        if brent:
            def f(s2):
                return core.solve_fixed(np.array([1.0, s2 * s2, h * h]), 0, max_nfev=6000, x0=xp)[0]
            r = minimize_scalar(f, bounds=(1 - h, 1.0), method='bounded', options={'xatol': 1e-8})
            rec['own_brent_edge'] = {'s2': float(r.x), 'min': float(r.fun), 'f_at_1': f(1.0), 'f_at_1-h': f(1 - h)}
        out[str(k)] = rec
        json.dump(out, open(outf, 'w'), indent=1)
        print(f'[{time.time()-t0:6.0f}s] {src} {k}: table {c["min_residual2_over_region"]:.10e} '
              f'(LM {c["min_residual2_region_LM"]:.10e}, {c["min_found_by"]}); own@z {own:.10e}; own polish {pol:.10e}'
              + (f'; brent {rec["own_brent_edge"]["min"]:.10e}@{rec["own_brent_edge"]["s2"]:.7f} '
                 f'f(1)={rec["own_brent_edge"]["f_at_1"]:.10e} f(1-h)={rec["own_brent_edge"]["f_at_1-h"]:.10e}'
                 if brent else ''), flush=True)
