#!/usr/bin/env python3
"""Sanity check for scope_teeth.py's special-line basis test (float, tol 1e-9).
(1) Positive control: on 4-subset words that ARE excluded by some library basis,
    how often does the type (ii)/(iii) construction from the word's own rays also
    find an excluding basis?  (Should be > 0 if the construction works.)
(2) Same question as scope_teeth (A) but for Alice 5-subsets: library-surviving
    words excluded by type (ii)/(iii) bases built from the word's own rays.
Usage: python -B teeth_sanity.py OUT.json
"""
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scope_exact as X  # noqa: E402

TOL = 1e-9


def main(out):
    t0 = time.time()
    R = X.rays57_own()
    n = len(R)
    B = [t for t in itertools.combinations(range(n), 3)
         if X.herm(R[t[0]], R[t[1]]) and X.herm(R[t[0]], R[t[2]]) and X.herm(R[t[1]], R[t[2]])]
    Af = np.array([X.tofloat(r) / np.linalg.norm(X.tofloat(r)) for r in R])
    compat = [sum(1 << s for s in range(n) if not X.bil(R[r], R[s])) for r in range(n)]
    bmask = [sum(1 << i for i in t) for t in B]

    def km(beta):
        v = Af @ beta
        return sum(1 << r for r in range(n) if abs(v[r]) < TOL)

    def unit(v):
        nv = np.linalg.norm(v)
        return None if nv < 1e-9 else v / nv

    def hperp(u, v):
        return unit(np.conj(np.cross(u, v)))

    sl, c3, c2 = {}, {}, {}

    def special(i, j):
        if (i, j) not in sl:
            sl[(i, j)] = unit(np.cross(Af[i], Af[j]))
        return sl[(i, j)]

    def t3(i, j, m):
        if (i, j, m) not in c3:
            s = special(i, j)
            v2 = hperp(s, np.conj(Af[m]))
            c3[(i, j, m)] = None if v2 is None else (km(s), km(v2), km(hperp(s, v2)))
        return c3[(i, j, m)]

    def t2(p, q):
        if (p, q) not in c2:
            s1, s2 = special(*p), special(*q)
            c2[(p, q)] = None if abs(np.vdot(s1, s2)) > TOL else (km(s1), km(s2), km(hperp(s1, s2)))
        return c2[(p, q)]

    def excluded_by_special(word):
        w = 0
        for r in word:
            w |= 1 << r
        rs = sorted(set(word))
        pairs = list(itertools.combinations(rs, 2))
        for (i, j) in pairs:
            for m in rs:
                k = t3(i, j, m)
                if k is not None and all(x & w for x in k):
                    return True
        for p, q in itertools.combinations(pairs, 2):
            k = t2(p, q)
            if k is not None and all(x & w for x in k):
                return True
        return False

    rep = {}
    for size in (4, 5):
        lib_excl = lib_excl_special = lib_surv = lib_surv_special = 0
        subsets_unblocked = 0
        for S in itertools.combinations(range(22), size):
            all_ok = True
            for word in itertools.product(*[B[x] for x in S]):
                m = (1 << n) - 1
                for r in word:
                    m &= compat[r]
                surv = all(m & bm for bm in bmask)
                sp = excluded_by_special(word) if (surv or size == 4) else None
                if surv:
                    lib_surv += 1
                    lib_surv_special += bool(sp)
                    all_ok &= bool(sp)
                else:
                    lib_excl += 1
                    if size == 4:
                        lib_excl_special += bool(sp)
            subsets_unblocked += all_ok
        rep[size] = {'library_excluded_words': lib_excl,
                     'library_excluded_words_also_excluded_by_special_line_bases': lib_excl_special if size == 4 else 'not computed',
                     'library_surviving_words': lib_surv,
                     'library_surviving_words_excluded_by_special_line_bases': lib_surv_special,
                     'subsets_where_special_line_bases_exclude_all_library_survivors': subsets_unblocked,
                     'seconds': round(time.time() - t0, 2)}
        print(size, rep[size], flush=True)
        json.dump(rep, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1])
