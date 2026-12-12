#!/usr/bin/env python3
"""For the W_A-meeting closed sets (track list), rebuild the eligible
generators from scratch and classify each generator vector: zero pattern,
incidence, and whether it is e1/e2/e3, a trine line (1,-w^k,0)/sqrt2 or an
incidence-4 line; also check the claimed sizes and the 1080-set formula.
Writes gen_types.json."""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_wtest import build, LAND  # noqa: E402


def main():
    S, rays, words, slot, sidx, gens, perp_basis = build()
    NWb = len(words)
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    big = json.load(open(os.path.join(LAND, 'big_wmeeting_600.json')))
    w3 = np.exp(2j * np.pi / 3)
    trines = [np.array([1, -w3 ** k, 0]) / np.sqrt(2) for k in range(3)]
    E = np.eye(3)

    def same(a, b):
        return abs(abs(np.vdot(a, b)) - 1) < 1e-9

    def classify(kind, v):
        if kind == 'P':
            return 'PLANE(ray %s)' % np.round(v, 3).tolist()
        inc = [s for s, a in enumerate(rays) if abs(np.vdot(a, v)) < 1e-9]
        nset = len(set(slot[s][0] for s in inc))
        zeros = [k for k in range(3) if abs(v[k]) < 1e-9]
        name = None
        for k in range(3):
            if same(v, E[k]):
                name = 'e%d' % (k + 1)
        for k in range(3):
            if same(v, trines[k]):
                name = 'trine%d' % k
        if name is None and len(inc) == 4:
            name = 'inc4'
        if name is None:
            name = 'other'
        return '%s[inc %d/%d, zeros %s]' % (name, len(inc), nset, zeros)

    out = []
    for r in big:
        i = r['i']
        T = np.unpackbits(packed[i])[:NWb].astype(bool)
        elig = [g for g in gens if np.all(g[2][T])]
        cl = [classify(g[0], g[1]) for g in elig]
        coord = all(g[0] == 'L' and any(abs(g[1][k]) < 1e-9 for k in range(3)) for g in elig)
        only_named = all(c.split('[')[0] in ('e1', 'e2', 'e3', 'trine0', 'trine1', 'trine2', 'inc4') for c in cl)
        out.append({'i': i, 'size': int(T.sum()), 'track_meetsW': r['meetsW'], 'track_feasible_at_I': r['feasible_at_I'],
                    'track_span_dim': r['span_dim'], 'gens': cl, 'all_coordinate_plane_lines': bool(coord),
                    'only_e_trine_inc4': bool(only_named)})
        print(out[-1]['size'], r['meetsW'], r['feasible_at_I'], coord, only_named, cl)
    # inc4 lines: list them all with zero patterns
    inc4 = []
    for g in gens:
        if g[0] == 'L':
            inc = [s for s, a in enumerate(rays) if abs(np.vdot(a, g[1])) < 1e-9]
            if len(inc) == 4:
                vv = g[1] / g[1][np.argmax(np.abs(g[1]) > 1e-9)]
                inc4.append(np.round(vv, 4).tolist())
    # 1080 formula: words with x0 in {e1,e2} and surjective Fourier outcomes
    json.dump({'sets': out, 'inc4_lines_normalised': [[[z.real, z.imag] for z in v] for v in np.array(inc4)],
               'n_inc4': len(inc4), 'surj_6_to_3_times2': 2 * (3 ** 6 - 3 * 2 ** 6 + 3)},
              open(os.path.join(HERE, 'gen_types.json'), 'w'), indent=1)
    print('inc4 lines:', inc4)


if __name__ == '__main__':
    main()
