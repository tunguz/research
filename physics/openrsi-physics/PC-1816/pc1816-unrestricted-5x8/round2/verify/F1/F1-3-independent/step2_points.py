#!/usr/bin/env python3
"""Step 2: special points and the symmetric segment, by per-word SDPs.
For each point X: stabiliser order, max_w nu_w(X) over word orbits of the
stabiliser, and the exact boundary multiplier along the ray from I/3:
    T(X) = min_w max{t : I/3 + t (X - I/3) in K(w)}   (X on bd W iff T = 1).
Segment: rays from I/3 along +-diag(-1,-1,2).  Face G33 = 0.4: rays from
diag(.3,.3,.4) inside the plane G33 = 0.4 (in-plane G12 directions and
off-plane directions)."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *

syms = enumerate_symmetries(6)
perms = np.load(os.path.join(HERE, 'word_perms.npy'))
I3 = np.eye(3, dtype=complex) / 3
z0 = -(np.sqrt(21) - 3) / 20
z8 = (2 * np.sqrt(3) - 3) / 10
pts = {'I3': I3, 'd334': np.diag([.3, .3, .4]).astype(complex),
       'X0': np.array([[.3, z0, 0], [z0, .3, 0], [0, 0, .4]], complex),
       'X8': np.array([[.3, z8, 0], [z8, .3, 0], [0, 0, .4]], complex),
       'X10': (np.diag([4, 3, 4]) / 11).astype(complex)}
out = {'points': {}}
t0 = time.time()


def ray_all(G0, D, reps=None, sizes=None):
    """min over words of ray exit; returns T, list of (t, word) sorted, count of words with t < thr."""
    if reps is None:
        reps = list(range(NW)); sizes = [1] * NW
    vals = []
    for w, sz in zip(reps, sizes):
        t, st = ray_exit(WORDS[w], G0, D)
        vals.append((t, w, sz, st))
    vals.sort()
    return vals


for nm, X in pts.items():
    idx = [k for k, s in enumerate(syms) if np.linalg.norm(act_G(s, X) - X) < 1e-9]
    stab = idx
    reps, sizes = orbit_reps([perms[i] for i in idx])
    nus = []
    for w in reps:
        v, st, Z = nu(WORDS[w], X)
        nus.append((v, w, st))
    nus.sort(reverse=True)
    rec = {'stab_order': len(stab), 'n_orbit_reps': len(reps),
           'max_nu': nus[0][0], 'max_nu_word': WORDS[nus[0][1]], 'statuses': sorted(set(s for _, _, s in nus)),
           'n_reps_nu_gt_1e-8': sum(1 for v, _, _ in nus if v > 1e-8),
           'eig': np.linalg.eigvalsh(X).tolist()}
    if nm != 'I3':
        D = X - I3
        vals = ray_all(I3, D, reps, sizes)
        T = vals[0][0]
        rec['T_boundary_multiplier'] = T
        rec['n_words_binding_within_1e-7'] = int(sum(sz for t, w, sz, st in vals if t < T + 1e-7))
        rec['n_words_unexcludable_at_1.002x'] = int(sum(sz for t, w, sz, st in vals if t < 1.002))
        rec['n_words_unexcludable_at_1.0002x'] = int(sum(sz for t, w, sz, st in vals if t < 1.0002))
        rec['binding_words'] = [WORDS[w] for t, w, sz, st in vals if t < T + 1e-7]
        rec['ray_statuses'] = sorted(set(st for _, _, _, st in vals))
        # nu just outside along the ray
        for f in (1.0001, 1.002):
            Xo = I3 + f * D
            mx = max(nu(WORDS[w], Xo)[0] for t, w, sz, st in vals[:40])
            rec[f'max_nu_at_{f}x'] = mx
    out['points'][nm] = rec
    print(nm, json.dumps(rec), '%.0fs' % (time.time() - t0), flush=True)

# symmetric segment
Dp = np.diag([-1, -1, 2]).astype(complex) / 3      # G33 increases by 2t/3
segrec = {}
for sg in (1, -1):
    vals = ray_all(I3, sg * Dp)
    T = vals[0][0]
    G = I3 + T * sg * Dp
    segrec['+G33' if sg > 0 else '-G33'] = {'T': T, 'G33_at_exit': float(G[2, 2].real), 'g_at_exit': float(G[0, 0].real),
                                            'n_binding': int(sum(1 for v in vals if v[0] < T + 1e-7)),
                                            'statuses': sorted(set(v[3] for v in vals))}
out['segment'] = segrec
print('segment', json.dumps(segrec), '%.0fs' % (time.time() - t0), flush=True)

# face G33 = 0.4 : rays from d334 within the plane G33 = 0.4
G0 = pts['d334']
face = {}
angles = [0, 30, 60, 90, 120, 150, 180, 210, 240, 270, 300, 330, 15, 45, 75, 105, 135, 165]
for ang in angles:
    th = np.deg2rad(ang)
    D = np.zeros((3, 3), complex); D[0, 1] = np.exp(1j * th); D[1, 0] = np.exp(-1j * th)
    vals = ray_all(G0, D)
    face[f'G12_angle_{ang}'] = {'r': vals[0][0], 'n_binding': int(sum(1 for v in vals if v[0] < vals[0][0] + 1e-7)),
                                'statuses': sorted(set(v[3] for v in vals))}
    print('face angle', ang, face[f'G12_angle_{ang}'], '%.0fs' % (time.time() - t0), flush=True)
offplane = {'G11-G22': np.diag([1, -1, 0]).astype(complex)}
for (i, j) in [(0, 2), (1, 2)]:
    for ph, nmph in [(1, 're'), (1j, 'im')]:
        D = np.zeros((3, 3), complex); D[i, j] = ph; D[j, i] = np.conj(ph)
        offplane[f'G{i+1}{j+1}_{nmph}'] = D
for nmD, D in list(offplane.items()):
    offplane[nmD + '_neg'] = -D
rng = np.random.default_rng(12345)
for k in range(10):
    x = rng.normal(size=6)
    D = np.zeros((3, 3), complex)
    D[0, 0], D[1, 1] = x[0], -x[0]
    D[0, 2] = x[1] + 1j * x[2]; D[2, 0] = np.conj(D[0, 2])
    D[1, 2] = x[3] + 1j * x[4]; D[2, 1] = np.conj(D[1, 2])
    D[0, 1] = 3 * (x[5] + 0.3j); D[1, 0] = np.conj(D[0, 1])     # mostly in-plane plus off-plane part
    offplane[f'rnd{k}'] = D / np.linalg.norm(D)
for nmD, D in offplane.items():
    vals = ray_all(G0, D)
    face[f'off_{nmD}'] = {'T': vals[0][0], 'statuses': sorted(set(v[3] for v in vals))}
    print('face off', nmD, face[f'off_{nmD}'], '%.0fs' % (time.time() - t0), flush=True)
out['face_G33_0.4_rays_from_d334'] = face
out['closed_forms'] = {'z0': z0, 'z8': z8}
json.dump(out, open(os.path.join(HERE, 'step2_points.json'), 'w'), indent=1, default=str)
print('done %.0fs' % (time.time() - t0))
