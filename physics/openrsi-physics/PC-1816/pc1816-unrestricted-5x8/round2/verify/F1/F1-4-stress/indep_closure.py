#!/usr/bin/env python3
"""Independent rebuild of the generators (special lines = common perpendiculars of two
Alice rays from different settings; planes = a-perp for each Alice ray) and check that
every base pool column is a closed word set, i.e. T = closure(elig(T)) where
elig(T) = generators hitting every word of T, closure(E) = words hit by all of E.
Also compares the generator masks with fl_common (as a set of masks) and reports
the uniform weight of every closure.  Usage: indep_closure.py out.json min_size files..."""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402

NW = IP.NW
# search/evaluator.Config.special_lines uses ALL pairs of distinct rays (same-setting pairs give
# the Alice rays themselves as lines, e.g. e2 hits words with std outcome 0 or 1).  Set the
# environment variable SAME_SETTING_EXCLUDED=1 to reproduce the narrower 'different settings' reading.
SAME_SETTING_EXCLUDED = os.environ.get('SAME_SETTING_EXCLUDED', '0') == '1'


def build_generators(B, tol=1e-9):
    rays = [(x, o, B[x][o]) for x in range(7) for o in range(3)]
    lines = []
    for i in range(len(rays)):
        for j in range(i + 1, len(rays)):
            if SAME_SETTING_EXCLUDED and rays[i][0] == rays[j][0]:
                continue
            v = np.conj(np.cross(rays[i][2], rays[j][2]))
            n = np.linalg.norm(v)
            if n < 1e-12:
                continue
            v = v / n
            if not any(abs(abs(np.vdot(u, v)) - 1) < 1e-8 for u in lines):
                lines.append(v)
    W = IP.words()
    Wa = np.array(W)                      # NW x 7
    masks = []
    kinds = []
    for v in lines:
        orth = np.zeros((7, 3), dtype=bool)
        for (x, o, a) in rays:
            orth[x, o] = abs(np.vdot(v, a)) < tol
        m = np.zeros(NW, dtype=bool)
        for x in range(7):
            m |= orth[x][Wa[:, x]]
        # incidence count sanity: a special line must be orthogonal to >= 2 rays in >= 2 settings
        assert orth.sum() >= 2
        masks.append(m)
        kinds.append('line')
    for (x, o, a) in rays:
        masks.append(Wa[:, x] == o)
        kinds.append('plane')
    return lines, np.array(masks), kinds


def main():
    out, min_size, files = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    B = IP.build_bases()
    lines, MB, kinds = build_generators(B)
    rec = {'n_lines': len(lines), 'n_planes': kinds.count('plane'), 'n_generators': len(kinds)}
    # compare with fl_common masks as sets
    try:
        sys.path.insert(0, IP.LAND)
        from fl_common import Setup
        S = Setup()
        mine = set(np.packbits(m).tobytes() for m in MB)
        theirs = set(np.packbits(m).tobytes() for m in S.mask_bool)
        rec['fl_common_n_generators'] = int(S.ng)
        rec['mask_sets_equal'] = mine == theirs
    except Exception as ex:  # noqa: BLE001
        rec['fl_common_compare_error'] = str(ex)[:200]
    base = IP.load_base(files, min_size)
    y = IP.load_weights()
    yi = np.array([int(v * 2088) for v in y], dtype=np.int64)
    nclosed = 0
    maxw = 0
    notclosed = []
    for T in base:
        E = MB[:, T].all(axis=1)                  # generators hitting every word of T
        clo = MB[E].all(axis=0) if E.any() else np.ones(NW, dtype=bool)
        assert (clo | ~T).all()
        if (clo == T).all():
            nclosed += 1
        else:
            notclosed.append({'size': int(T.sum()), 'closure_size': int(clo.sum())})
        maxw = max(maxw, int(clo.astype(np.int64) @ yi))
    rec.update({'base_columns': len(base), 'closed': nclosed, 'not_closed': notclosed[:20],
                'max_weight_of_closures_x2088': maxw, 'max_weight_of_closures': maxw / 2088})
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps(rec, indent=1))


if __name__ == '__main__':
    main()
