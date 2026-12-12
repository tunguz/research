#!/usr/bin/env python3
"""F1-4 audit, job C: independent enumeration (no symmetry reduction) of all closed
word sets (intersections of >= 1 generator masks) with at least THETA words, and a
comparison with closed_600.npz (6533 orbit representatives under the 72-element
group): the union of the orbits of the representatives must equal the full list.
Exact (bitset arithmetic).  Writes only into this folder."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAND)
from fl_common import Setup, NW  # noqa

LUT = np.array([bin(i).count('1') for i in range(256)], dtype=np.int32)


def main():
    theta = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    t0 = time.time()
    S = Setup()
    MP = np.packbits(S.mask_bool, axis=1)              # ng x 274
    ng = MP.shape[0]
    msz = LUT[MP].sum(axis=1)
    seen = {}
    frontier = []
    for g in range(ng):
        if msz[g] >= theta:
            k = MP[g].tobytes()
            if k not in seen:
                seen[k] = int(msz[g]); frontier.append(MP[g])
    level = 1
    hist = []
    while frontier:
        F = np.array(frontier)
        fsz = LUT[F].sum(axis=1)
        new = []
        CH = 1500
        for a in range(0, len(F), CH):
            X = F[a:a + CH, None, :] & MP[None, :, :]          # c x ng x 274
            sz = LUT[X].sum(axis=2)                          # c x ng
            ok = (sz >= theta) & (sz < fsz[a:a + CH, None])
            ii, gg = np.nonzero(ok)
            for i, g in zip(ii, gg):
                k = X[i, g].tobytes()
                if k not in seen:
                    seen[k] = int(sz[i, g]); new.append(X[i, g].copy())
        level += 1
        hist.append((level, len(new), len(seen), round(time.time() - t0, 1)))
        print('level', level, 'new', len(new), 'total', len(seen), '%.0fs' % (time.time() - t0), flush=True)
        frontier = new
    rep = {'theta': theta, 'n_closed_sets_total': len(seen), 'levels': hist}
    # compare with the track's orbit representatives
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    sym = S.symmetries()
    inv = np.array([np.argsort(s['word_perm']) for s in sym])
    union = set()
    reps_in_mine = 0
    orbit_sizes = []
    sizes_mismatch = 0
    for r, sz in zip(packed, sizes):
        T = np.unpackbits(r)[:NW].astype(bool)
        if T.sum() != sz:
            sizes_mismatch += 1
        if np.packbits(T).tobytes() in seen:
            reps_in_mine += 1
        imgs = T[inv]
        ks = set(np.packbits(imgs, axis=1)[j].tobytes() for j in range(len(sym)))
        orbit_sizes.append(len(ks))
        union |= ks
    mine = set(k for k, v in seen.items() if v >= 600)
    rep.update({'track_reps': int(len(packed)), 'track_reps_found_by_independent_bfs': reps_in_mine,
                'track_sizes_field_mismatch': sizes_mismatch,
                'sum_orbit_sizes': int(sum(orbit_sizes)), 'union_of_track_orbits': len(union),
                'independent_sets_ge600': len(mine),
                'independent_not_in_track_orbits': len(mine - union), 'track_orbits_not_in_independent': len(union - mine),
                'reps_pairwise_distinct_orbits': int(sum(orbit_sizes)) == len(union),
                'time_s': round(time.time() - t0, 1)})
    # size histogram of the independent enumeration
    from collections import Counter
    rep['size_hist_by_100'] = sorted(Counter((seen[k] // 100) * 100 for k in mine).items())
    json.dump(rep, open(os.path.join(OUT, 'vC_bfs.json'), 'w'), indent=1)
    print('DONE', json.dumps({k: v for k, v in rep.items() if k != 'levels'}), flush=True)


if __name__ == '__main__':
    main()
