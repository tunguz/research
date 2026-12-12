#!/usr/bin/env python3
"""Track F3, task 2a: classify W for every Fourier phase-copy orbit.

For each configuration (std basis + diag(z^e) F copies; files
data/cfg_mubF6.json and data/cfg_mubF12_s3.json, copied from
attack/povm/families/data):
  * W nonempty?  (max lambda_min(G) over W; infeasible -> W empty)
  * I/3 in W?    (G fixed to I/3)
  * support function of W - I/3 in the 16 directions +-lambda_k (Gell-Mann);
    W = {I/3} iff all vanish (W is convex and contains I/3 then)
  * the diagonal slice W_diag (equal to the projection of W onto diagonal
    matrices, because D = diag(1, w, w^2) maps every basis of the family to
    itself, so the D-twirl diag(G) of any G in W lies in W) via support
    functions in 24 directions of the diagonal plane
  * the maximisers (extreme points) with eigenvalues, Schmidt-amplitude ratio
    s3/s1 and the triangle condition s1 < s2 + s3.
Label: numerical (Clarabel SOCP/SDP, wsoc.py).  Output data/wclass.json.
Usage: wclass.py                      (all orbits, resumable)
       wclass.py --recheck NAME ...   (recompute and print, no writes)
"""
import json
import os
import sys
import time
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, HERE)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import wsoc  # noqa: E402

warnings.filterwarnings('ignore')
SKIP = {'mubF6_s6:000|001|002|003|004|005'}     # tracks F1/F2


def gstats(G, m):
    G = (G + G.conj().T) / 2
    ev = np.sort(np.linalg.eigvalsh(G))[::-1]
    ev = np.maximum(ev, 0)
    s = np.sqrt(ev)
    return {'eig': [float(x) for x in ev], 's3_over_s1': float(s[2] / s[0]) if s[0] > 0 else None,
            'triangle_ok': bool(s[0] < s[1] + s[2] - 1e-9),
            'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
            'dist_I3': float(np.linalg.norm(G - np.eye(3) / 3))}


def classify(nm, spec):
    import cvxpy as cp
    t0 = time.time()
    al = FC.distinct_bases(RE.to_alice(spec))
    C = FC.Config(al)
    m = C.m
    rec = {'name': nm, 'm': m, 'target': RE.target_for(m), 'words': len(C.words)}
    M = wsoc.WModel(C)
    # 1. nonempty, max lambda_min
    t = cp.Variable()
    prob = cp.Problem(cp.Maximize(t), M.cons + [M.Gvar - t * np.eye(3) >> 0])
    try:
        prob.solve(solver=cp.CLARABEL)
        st = prob.status
    except Exception as ex:  # noqa: BLE001
        st = 'error ' + repr(ex)[:100]
    rec['W_status'] = st
    if st not in ('optimal', 'optimal_inaccurate'):
        rec['W_type'] = 'empty'
        rec['time'] = round(time.time() - t0, 2)
        return rec
    rec['max_lmin'] = float(t.value)
    rec['max_lmin_point'] = gstats(np.asarray(M.Gvar.value), m)
    # 2. I/3 in W
    I3 = wsoc.hvec(np.eye(3, dtype=complex) / 3)
    prob = cp.Problem(cp.Minimize(0), M.cons + [M.g == I3])
    prob.solve(solver=cp.CLARABEL)
    rec['I_in_W'] = prob.status in ('optimal', 'optimal_inaccurate')
    # 3. support functions
    sup = {}
    pts = []
    for name, c in wsoc.gellmann_dirs():
        for sg in (1, -1):
            st, v, G = M.solve(sg * c)
            h = None if v is None else v - float(sg * c @ I3)
            sup['%s%+d' % (name, sg)] = h
            if G is not None:
                pts.append({'dir': '%s%+d' % (name, sg), 'support': h, **gstats(G, m)})
    rec['support'] = sup
    hmax = max(abs(v) for v in sup.values() if v is not None)
    rec['max_abs_support'] = hmax
    # 4. diagonal slice
    Md = wsoc.WModel(C, diagonal=True)
    dpts = []
    for k in range(24):
        th = 2 * np.pi * k / 24
        # direction in the diagonal plane spanned by l3, l8 (unit Frobenius norm / sqrt2)
        c = np.cos(th) * np.array([1, -1, 0, 0, 0, 0, 0, 0, 0]) + np.sin(th) * np.array([1, 1, -2, 0, 0, 0, 0, 0, 0]) / np.sqrt(3)
        st, v, G = Md.solve(c)
        if G is not None:
            d = np.real(np.diag(G))
            dpts.append({'theta_deg': 15 * k, 'support': v - float(c @ I3), 'diag': [float(x) for x in d]})
    rec['diag_slice'] = dpts
    dmax = max((abs(p['support']) for p in dpts), default=0)
    rec['max_abs_support_diag'] = dmax
    rec['extreme_points'] = pts
    if not rec['I_in_W']:
        rec['W_type'] = 'nonempty, I/3 not in W'
    elif hmax < 1e-6:
        rec['W_type'] = '{I/3}'
    else:
        rec['W_type'] = 'larger than {I/3}'
    rec['time'] = round(time.time() - t0, 2)
    return rec


def recheck(names):
    """Recompute the classification of the named orbits and print it (no file writes)."""
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    for nm in names:
        r = classify(nm, specs[nm])
        print(nm, 'm', r['m'], 'W type:', r['W_type'], ' max|support| (Gell-Mann): %s' % r.get('max_abs_support'),
              ' I/3 in W:', r.get('I_in_W'), ' %.1fs' % r['time'])


def main():
    if len(sys.argv) > 2 and sys.argv[1] == '--recheck':
        recheck(sys.argv[2:])
        return
    out = os.path.join(HERE, 'data', 'wclass.json')
    res = json.load(open(out)) if os.path.exists(out) else {}
    files = [os.path.join(HERE, 'data', 'cfg_mubF6.json'), os.path.join(HERE, 'data', 'cfg_mubF12_s3.json')]
    for f in files:
        for c in json.load(open(f)):
            nm = c['name']
            if nm in res or nm in SKIP:
                continue
            r = classify(nm, c['alice'])
            res[nm] = r
            print(nm, 'm', r['m'], r['W_type'], 'max|h| %.4g' % r.get('max_abs_support', float('nan')),
                  'diag %.4g' % r.get('max_abs_support_diag', float('nan')), 'lmin %.4g' % r.get('max_lmin', float('nan')),
                  '%.1fs' % r['time'], flush=True)
            json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
