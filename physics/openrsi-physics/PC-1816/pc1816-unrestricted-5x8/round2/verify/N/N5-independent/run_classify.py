#!/usr/bin/env python3
"""Verifier N5: own classification of W (empty / {I/3} / larger) for the 97
configurations of the track's SCS cross-check, plus the unresolved orbit.
Own SOCP formulation, Clarabel direct.  Two independent emptiness tests:
(a) solver status of the feasibility problem, (b) the always-feasible margin
problem  min s : tr G = 1, dist_F(G, K(w)) <= s for every word w  (W empty iff s* > 0).
Supports: max tr(+-lambda_k G) over W, 16 directions.  NUMERICAL."""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import n5lib as N
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate/results'


def W_margin(cfg):
    bld = N.Builder()
    g = bld.var(9)
    s = bld.var(1)
    bld.add('z', [{g: 1.0, g + 1: 1.0, g + 2: 1.0}], [1.0])
    for w in range(cfg.nw):
        word = cfg.words[w]
        y0 = bld.var(4 * cfg.m)
        r0 = bld.var(9)
        rows = []
        for i in range(9):
            row = {g + i: 1.0, r0 + i: -1.0}
            for x in range(cfg.m):
                M = cfg.slotP[(x, word[x])]
                for j in range(4):
                    row[y0 + 4 * x + j] = -M[i, j]
            rows.append(row)
        bld.add('z', rows, [0.0] * 9)
        for x in range(cfg.m):
            bld.add('q', [{y0 + 4 * x + j: -1.0} for j in range(4)], [0.0] * 4)
        bld.add('q', [{s: -1.0}] + [{r0 + i: -1.0} for i in range(9)], [0.0] * 10)
    q = np.zeros(bld.nv)
    q[s] = 1.0
    st, x, ov = N.solve(bld, q, tol=1e-9)
    return st, float(x[s]) if len(x) else None


if __name__ == '__main__':
    scs = [json.loads(l) for l in open(os.path.join(TR, 'crosscheck_scs.jsonl'))]
    keys = {(r['lib'], tuple(r['idx'])) for r in scs}
    trk = {}
    for l in open(os.path.join(TR, 'classify.jsonl')):
        r = json.loads(l)
        k = (r['lib'], tuple(r['idx']))
        if k in keys or k == ('e57', (10, 11, 12, 14, 16, 19)):
            trk[k] = r
    jobs = [(r['lib'], r['idx'], r['clarabel_W'], r.get('scs_supports')) for r in scs]
    # non-empty first (supports are the expensive part), then the unresolved orbit, then empties
    jobs.sort(key=lambda j: (j[2] == 'empty', len(j[1])))
    jobs.insert(0, ('e57', [10, 11, 12, 14, 16, 19], 'I3', None))
    out = os.path.join(HERE, 'classify_check.jsonl')
    done = set()
    if os.path.exists(out):
        for l in open(out):
            o = json.loads(l)
            done.add((o['lib'], tuple(o['idx'])))
    for lib, idx, cw, scs_sup in jobs:
        if (lib, tuple(idx)) in done:
            continue
        t0 = time.time()
        cfg = N.Cfg(N.library_alice(lib, idx))
        st_feas, _, _ = N.W_problem(cfg)
        st_m, marg = W_margin(cfg)
        rec = dict(lib=lib, idx=idx, track_W=cw, feas_status=st_feas, margin_status=st_m, margin=marg)
        if st_feas in ('Solved', 'AlmostSolved'):
            sups = N.W_supports(cfg)
            vals = [s[1] for s in sups]
            rec['support_status'] = [s[0] for s in sups]
            rec['supports'] = vals
            mx = max(abs(v) for v in vals)
            rec['max_abs_support'] = mx
            mine = 'I3' if mx < 1e-6 else 'larger'
            tsup = trk[(lib, tuple(idx))].get('supports')
            if tsup:
                rec['max_diff_vs_track_clarabel'] = max(abs(a - b) for a, b in zip(vals, tsup))
            if scs_sup:
                rec['max_diff_vs_track_scs'] = max(abs(a - b) for a, b in zip(vals, scs_sup) if b is not None)
        else:
            mine = 'empty'
        rec['my_W'] = mine
        rec['agree'] = (mine == cw)
        rec['time'] = round(time.time() - t0, 1)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(json.dumps(rec)[:300], flush=True)
