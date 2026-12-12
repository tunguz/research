#!/usr/bin/env python3
"""Exact check (sympy) of the 1080-word construction at I/3: the POVM
{ e3 e3^T/3, (2/9) t_k t_k^dagger (k=0,1,2) } with t_k = (1,-w^k,0)/sqrt2 sums
to I/3, and the excluded set (words hit by e3 and by all three t_k) has
exactly 2 * #surj(6 -> 3) = 1080 words.  Also identifies the extra L2/1 line
of the 720/636/608/608-word sets (a Fourier-basis ray)."""
import itertools
import json
import os
import sys

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def main():
    w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2   # radicals: exp-form simplify gave a false negative
    z = sp.Rational(1, 2) + sp.sqrt(3) * sp.I / 2
    e3 = sp.Matrix([0, 0, 1])
    t = [sp.Matrix([1, -w ** k, 0]) / sp.sqrt(2) for k in range(3)]
    S = e3 * e3.H / 3 + sp.Rational(2, 9) * sum((tk * tk.H for tk in t), sp.zeros(3))
    ok_sum = (S - sp.eye(3) / 3).applyfunc(lambda q: sp.simplify(sp.expand(q))) == sp.zeros(3)
    # Fourier rays (steered convention of the configuration): (1, w^j, z^b w^(2j))/sqrt3 up to conj;
    # incidence of t_k: orthogonal to e3 and to the j = k ray of every Fourier basis
    inc_ok = True
    for b in range(6):
        for j in range(3):
            for conj in (False, True):
                a = sp.Matrix([1, w ** j, z ** b * w ** (2 * j)]) / sp.sqrt(3)
                if conj:
                    a = a.conjugate()
                for k in range(3):
                    ip = sp.simplify(sp.expand((t[k].H * a)[0]))
                    if not conj:
                        if (ip == 0) != (j == k):
                            inc_ok = False
    # exact word count: x0 in {e1,e2} (hit by e3) and Fourier outcomes j_1..j_6 cover {0,1,2}
    cnt = 0
    for x0 in range(3):
        for js in itertools.product(range(3), repeat=6):
            if x0 != 2 and set(js) == {0, 1, 2}:
                cnt += 1
    res = {'povm_sums_to_I3_exact': bool(ok_sum), 'trine_incidence_pattern_exact': bool(inc_ok),
           'count_1080_exact': cnt}
    # identify extra L2/1 lines in the four sets
    from indep_wtest import build, LAND
    Sx, rays, words, slot, sidx, gens, perp_basis = build()
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    gt = json.load(open(os.path.join(HERE, 'gen_types.json')))
    extra = []
    for s in gt['sets']:
        if (s['track_meetsW'] or s['track_feasible_at_I']) and not s['all_coordinate_plane_lines']:
            T = np.unpackbits(packed[s['i']])[:len(words)].astype(bool)
            for g in gens:
                if g[0] == 'L' and np.all(g[2][T]) and all(abs(g[1][k]) > 1e-9 for k in range(3)):
                    ss = [q for q, a in enumerate(rays) if abs(abs(np.vdot(a, g[1])) - 1) < 1e-9]
                    extra.append({'set_size': s['size'], 'line_is_alice_ray_slot': [slot[q] for q in ss],
                                  'line': [[float(c.real), float(c.imag)] for c in g[1]]})
    res['non_coordinate_lines_in_meeting_sets'] = extra
    json.dump(res, open(os.path.join(HERE, 'exact_1080.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
