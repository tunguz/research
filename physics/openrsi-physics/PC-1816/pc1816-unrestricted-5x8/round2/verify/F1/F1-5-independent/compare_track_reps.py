#!/usr/bin/env python3
"""Compare the track's closed-set orbit representatives (closed_600.npz, read-only
input) with this folder's independent enumeration (closed_reps_600.npz)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
TR = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
d = np.load(os.path.join(HERE, 'cfg_exact.npz')); M = d['masks']; GP = d['gen_perms']
invgp = np.array([np.argsort(g) for g in GP])
notM = ~M
NW = M.shape[1]
def elig(T): return ~((notM & T[None, :]).any(axis=1))
def canon(E):
    imgs = E[invgp]; pk = np.packbits(imgs, axis=1)
    return min(r.tobytes() for r in pk)
mine = np.load(os.path.join(HERE, 'closed_reps_600.npz'))
mykeys = {canon(E): i for i, E in enumerate(mine['E'])}
t = np.load(os.path.join(TR, 'closed_600.npz'))
packed, sizes = t['packed'], t['sizes']
nclosed = 0; keys = []; size_ok = 0
track_index_to_mine = {}
for i in range(len(packed)):
    T = np.unpackbits(packed[i])[:NW].astype(bool)
    E = elig(T)
    clo = np.logical_and.reduce(M[E], axis=0) if E.any() else np.ones(NW, bool)
    if np.array_equal(clo, T): nclosed += 1
    if T.sum() == sizes[i]: size_ok += 1
    k = canon(E); keys.append(k)
    track_index_to_mine[int(i)] = mykeys.get(k, -1)
res = {'track_reps': int(len(packed)), 'track_reps_closed_in_my_structure': nclosed,
       'track_sizes_consistent': size_ok, 'distinct_orbits_among_track_reps': len(set(keys)),
       'track_orbits_found_in_mine': sum(1 for k in set(keys) if k in mykeys), 'my_orbits': len(mykeys)}
print(json.dumps(res))
json.dump({'summary': res, 'track_index_to_my_index': track_index_to_mine}, open(os.path.join(HERE, 'compare_track_reps.json'), 'w'))
