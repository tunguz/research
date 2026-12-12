#!/usr/bin/env python3
"""Independent enumeration of all closed word sets with >= theta words, up to the
72-element group (own generators from indep_closure.build_generators with ALL ray pairs,
own group from indep_pool_cert).  Every intersection of generator masks is closed, and every
closed set >= theta is reached by a chain of strictly shrinking intersections, so the BFS is
exhaustive.  Compares the orbit set with closed_600.npz (6533 orbits) and checks that the 27
pool_big600 representatives are among them.  Usage: indep_bfs600.py out.json theta"""
import json
import os
import sys
import time
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402
import indep_closure as ICL  # noqa: E402

NW = IP.NW


def main():
    out, theta = sys.argv[1], int(sys.argv[2])
    B = IP.build_bases()
    _, MB, _ = ICL.build_generators(B)
    perms = IP.symmetry_word_perms(B)
    inv = np.array([np.argsort(wp) for wp in perms])        # T'[j] = T[inv[j]] is the image

    def canon(T):
        imgs = T[inv]
        pk = np.packbits(imgs, axis=1)
        rows = [r.tobytes() for r in pk]
        k = min(rows)
        return k

    t0 = time.time()
    seen = set()
    orbit_keys = set()
    frontier = []
    for g in range(MB.shape[0]):
        T = MB[g]
        if T.sum() >= theta:
            k = np.packbits(T).tobytes()
            if k not in seen:
                seen.add(k)
                frontier.append(T)
    # explore ALL closed sets (not only canonical reps) but dedupe by orbit for the expansion
    level = 1
    orbit_frontier = []
    for T in frontier:
        c = canon(T)
        if c not in orbit_keys:
            orbit_keys.add(c)
            orbit_frontier.append(np.unpackbits(np.frombuffer(c, dtype=np.uint8))[:NW].astype(bool))
    while orbit_frontier:
        new = []
        for T in orbit_frontier:
            X = MB & T[None, :]
            sz = X.sum(axis=1)
            tsz = T.sum()
            for g in np.nonzero((sz >= theta) & (sz < tsz))[0]:
                c = canon(X[g])
                if c not in orbit_keys:
                    orbit_keys.add(c)
                    new.append(np.unpackbits(np.frombuffer(c, dtype=np.uint8))[:NW].astype(bool))
        level += 1
        print('level', level, 'new', len(new), 'orbits', len(orbit_keys), '%.0fs' % (time.time() - t0), flush=True)
        orbit_frontier = new
    rec = {'theta': theta, 'n_orbits': len(orbit_keys), 'time_s': round(time.time() - t0, 1)}
    # compare with the track's closed_600.npz (canonicalise their reps with my group)
    if theta == 600:
        d = np.load(os.path.join(IP.LAND, 'closed_600.npz'))
        theirs = set()
        for r in d['packed']:
            T = np.unpackbits(r)[:NW].astype(bool)
            theirs.add(canon(T))
        rec['track_n_orbits'] = len(theirs)
        rec['orbit_sets_equal'] = theirs == orbit_keys
        rec['mine_minus_track'] = len(orbit_keys - theirs)
        rec['track_minus_mine'] = len(theirs - orbit_keys)
        d2 = np.load(os.path.join(IP.LAND, 'pool_big600.npz'))
        rec['pool_big600_in_enumeration'] = int(sum(canon(np.unpackbits(r)[:NW].astype(bool)) in orbit_keys for r in d2['packed']))
        rec['pool_big600_distinct_orbits'] = len(set(canon(np.unpackbits(r)[:NW].astype(bool)) for r in d2['packed']))
    sizes = [int(np.unpackbits(np.frombuffer(k, dtype=np.uint8))[:NW].sum()) for k in orbit_keys]
    rec['size_hist_100'] = dict(sorted(Counter((s // 100) * 100 for s in sizes).items()))
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps(rec, indent=1))


if __name__ == '__main__':
    main()
