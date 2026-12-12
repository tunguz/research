#!/usr/bin/env python3
"""Sweep all 6533 closed-set representatives (>= 600 words) over a list of
states G believed to lie in W: I/3, the exact boundary points of the claim,
w_map maximisers (each 'verified' by the track) and midpoints with I/3.
A set feasible at some point of W meets W.  Cheap exact filter first: G must
lie in the linear span of the generator matrices (least squares), then the
track's FastCone SOCP (Clarabel) decides membership.  Records every set that
is feasible at a point other than I/3, and every set feasible anywhere but
not marked as meeting W_A in pool600_wtest.jsonl.
Usage: sweep_points.py out.json [part nparts]"""
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
sys.path.insert(0, LAND)
from fl_common import Setup, FastCone, herm_vec, bool_to_bits, NW  # noqa: E402


def load_points():
    pts = [('I3', np.eye(3) / 3)]
    s21 = (np.sqrt(21) - 3) / 20
    s3 = (2 * np.sqrt(3) - 3) / 10
    pts.append(('d334', np.diag([0.3, 0.3, 0.4]).astype(complex)))
    for nm, g in (('d334_G12=-(sqrt21-3)/20', -s21), ('d334_G12=(2sqrt3-3)/10', s3)):
        G = np.diag([0.3, 0.3, 0.4]).astype(complex)
        G[0, 1] = G[1, 0] = g
        pts.append((nm, G))
    pts.append(('d434/11', np.diag([4, 3, 4]).astype(complex) / 11))
    W = [json.loads(l) for l in open(os.path.join(LAND, 'w_map.jsonl'))]
    W = [r for r in W if r.get('verified')]
    # spread: take every 10th verified maximiser
    for r in W[::10]:
        G = np.array([[complex(*z) for z in row] for row in r['G']])
        G = (G + G.conj().T) / 2
        G = G / np.trace(G).real
        pts.append(('wmap%d' % r['idx'], G))
    base = list(pts[1:])
    for nm, G in base[:8]:
        pts.append(('mid_' + nm, (G + np.eye(3) / 3) / 2))
    for nm, G in base[:4]:
        pts.append(('near5pct_' + nm, np.eye(3) / 3 + 0.05 * (G - np.eye(3) / 3)))
    return pts


def main():
    out = sys.argv[1]
    part = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    nparts = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    t0 = time.time()
    S = Setup()
    pts = load_points()
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    track = {}
    for l in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(l)
        track[r['i']] = r
    fcs = [FastCone(S, G * 3) for _, G in pts]          # trace 3 normalisation is free
    gvecs = [herm_vec(G) for _, G in pts]
    feas = {}
    nsocp = 0
    for i in range(len(sizes)):
        if i % nparts != part:
            continue
        T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
        E = S.elig(T)
        gl = S.gen_list(E)
        cols = [S.line_vec[g] for g in gl if g < S.nl]
        for g in gl:
            if g >= S.nl:
                cols += list(S.plane_blocks[g - S.nl].T)
        if not cols:
            continue
        M = np.array(cols).T
        hits = []
        for k, (nm, G) in enumerate(pts):
            x, *_ = np.linalg.lstsq(M, gvecs[k], rcond=None)
            if np.linalg.norm(M @ x - gvecs[k]) > 1e-7:
                continue
            nsocp += 1
            if fcs[k].feasible(E):
                hits.append(nm)
        if hits:
            feas[int(i)] = {'size': int(sizes[i]), 'feasible_at': hits,
                            'track_meetsW': track[i].get('meetsW'), 'track_status': track[i].get('status', track[i].get('why', ''))}
    res = {'points': [nm for nm, _ in pts],
           'point_eigs': {nm: [float(e) for e in np.linalg.eigvalsh(G)] for nm, G in pts},
           'n_sets': int(len(sizes)), 'part': part, 'nparts': nparts, 'n_socp': nsocp,
           'feasible_sets': feas,
           'feasible_not_at_I3': {i: v for i, v in feas.items() if 'I3' not in v['feasible_at']},
           'feasible_but_track_not_meeting': {i: v for i, v in feas.items() if v['track_meetsW'] is not True},
           'time_s': time.time() - t0}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('feasible_sets', 'point_eigs')}, indent=1))


if __name__ == '__main__':
    main()
