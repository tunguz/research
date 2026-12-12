#!/usr/bin/env python3
"""Enumerate all closed word sets T (= intersections of generator masks) with
|T| >= theta, up to the 72-element symmetry group.  Usage: closed_bfs.py theta out.npz"""
import sys, time, json
import numpy as np
from fl_common import *

def main():
    theta = int(sys.argv[1]); out = sys.argv[2]
    S = Setup(); sym = S.symmetries()
    # inverse word perms: T'[wp[i]] = T[i]  ->  T' = T[inv]
    inv = np.array([np.argsort(s['word_perm']) for s in sym])      # 72 x NW
    MB = S.mask_bool                                                  # ng x NW
    def canon(T):
        imgs = T[inv]                     # 72 x NW  (imgs[g][j] = T[inv_g[j]])
        pk = np.packbits(imgs, axis=1)
        rows = [r.tobytes() for r in pk]
        k = min(range(len(rows)), key=lambda i: rows[i])
        return rows[k], imgs[k]
    t0 = time.time()
    reps = {}          # key -> (size, level)
    frontier = []
    for g in range(S.ng):
        T = MB[g]
        if T.sum() >= theta:
            k, Tc = canon(T)
            if k not in reps:
                reps[k] = int(T.sum()); frontier.append(Tc)
    level = 1
    while frontier:
        new = []
        for T in frontier:
            # intersect with every generator
            X = MB & T[None, :]
            sz = X.sum(axis=1)
            tsz = T.sum()
            for g in np.nonzero((sz >= theta) & (sz < tsz))[0]:
                k, Tc = canon(X[g])
                if k not in reps:
                    reps[k] = int(sz[g]); new.append(Tc)
        level += 1
        print('level', level, 'new', len(new), 'total', len(reps), '%.0fs' % (time.time() - t0), flush=True)
        frontier = new
    keys = list(reps.keys())
    arr = np.array([np.frombuffer(k, dtype=np.uint8) for k in keys])
    sizes = np.array([reps[k] for k in keys])
    np.savez_compressed(out, packed=arr, sizes=sizes)
    from collections import Counter
    h = Counter((s // 100) * 100 for s in sizes)
    print('done', len(keys), sorted(h.items()))

if __name__ == '__main__':
    main()
