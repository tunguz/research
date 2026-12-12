#!/usr/bin/env python3
"""Side checks for claim C4 (numerical bookkeeping, not part of the exact proof).

1. For each of the 92 certified seeds: is the seed U = D1 R D2 with diagonal
   phases D1, D2 and R real (spanning-forest test on the nonzero pattern)?  If
   so, is R rational (|U_ij|^2 rational squares)?  Such S5 configurations are
   unitarily equivalent to REAL configurations although listed as complex.
2. Pairwise (in)equivalence of the 92 S5 configurations via unitary- and
   conjugation-invariant fingerprints (multiset of |<a,b>|^2 over ray pairs and
   multiset of (Re, |Im|) of 3-ray Bargmann products).  Equal fingerprints only
   flag POSSIBLE equivalence; different fingerprints prove inequivalence.
3. The track's numerical W status for these 92 configurations (res_queue1).
"""
import json
import math
import os
from fractions import Fraction as Fr
from itertools import combinations

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'families', 'data'))
SIGNS = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]


def real_up_to_phases(U, tol=1e-9):
    nz = np.abs(U) > tol
    # BFS over bipartite graph rows(0..2) cols(3..5); assign phases r_i, c_j with
    # r_i * U_ij * c_j real-positive on tree edges.
    r = [None] * 3
    c = [None] * 3
    for start in range(3):
        if r[start] is not None:
            continue
        r[start] = 1.0 + 0j
        stack = [('r', start)]
        while stack:
            t, i = stack.pop()
            if t == 'r':
                for j in range(3):
                    if nz[i, j] and c[j] is None:
                        c[j] = np.conj(r[i] * U[i, j]) / abs(U[i, j])
                        stack.append(('c', j))
            else:
                for ii in range(3):
                    if nz[ii, i] and r[ii] is None:
                        r[ii] = np.conj(U[ii, i] * c[i]) / abs(U[ii, i])
                        stack.append(('r', ii))
    c = [1.0 + 0j if x is None else x for x in c]
    R = np.diag(r) @ U @ np.diag(c)
    return bool(np.all(np.abs(R.imag) < 1e-9)), R


def rational_entries(R, k):
    ok = True
    for x in R.real.ravel():
        n = round(x * x * k)
        if abs(x * x * k - n) > 1e-7:
            return False
        f = Fr(n, k)
        num, den = f.numerator, f.denominator
        if math.isqrt(num) ** 2 != num or math.isqrt(den) ** 2 != den:
            ok = False
    return ok


def config_rays(U):
    rays = [np.eye(3, dtype=complex)[i] for i in range(3)]
    for d in SIGNS:
        V = np.diag(np.array(d, dtype=complex)) @ U
        for j in range(3):
            v = V[:, j]
            rays.append(v / np.linalg.norm(v))
    # distinct rays
    out = []
    for v in rays:
        if not any(abs(abs(np.vdot(u, v)) - 1) < 1e-9 for u in out):
            out.append(v)
    return out


def fingerprint(rays, dec=6):
    ov = sorted(round(abs(np.vdot(a, b)) ** 2, dec) + 0.0 for a, b in combinations(rays, 2))
    tri = []
    for a, b, c in combinations(rays, 3):
        t = np.vdot(a, b) * np.vdot(b, c) * np.vdot(c, a)
        tri.append((round(t.real, dec) + 0.0, round(abs(t.imag), dec) + 0.0))
    tri.sort()
    return (len(rays), tuple(ov), tuple(tri))


def main():
    certs = json.load(open(os.path.join(DATA, 'wcert_complex.json')))
    seeds = {'eis': json.load(open(os.path.join(DATA, 'seeds_eis21.json'))),
             'gauss': json.load(open(os.path.join(DATA, 'seeds_gauss26.json')))}
    rows = {}
    for f in ('res_queue1.jsonl', 'res_queue2.jsonl'):
        for line in open(os.path.join(DATA, f)):
            r = json.loads(line)
            rows.setdefault(r['name'], []).append(r)
    out = {'real_equivalent': [], 'W_status': {}, 'fingerprint_collisions': []}
    fps = {}
    for name in sorted(certs):
        fam = name.split(':')[0]
        sf = 'eis' if fam.startswith('eis') else 'gauss'
        k, idx = map(int, fam[len(sf):].split('_'))
        U = np.array([[complex(*z) for z in row] for row in seeds[sf][idx]['matrix']])
        isr, R = real_up_to_phases(U)
        if isr:
            out['real_equivalent'].append({'name': name, 'rational': rational_entries(R, k),
                                           'R_times_sqrtk_sq': np.round(np.sign(R.real) * R.real ** 2 * k, 6).tolist()})
        fp = fingerprint(config_rays(U))
        fps.setdefault(fp, []).append(name)
        st = [(r.get('W_status'), r.get('W_sub_status')) for r in rows.get(name, [])]
        out['W_status'][name] = st
    out['fingerprint_collisions'] = [v for v in fps.values() if len(v) > 1]
    out['n_distinct_fingerprints'] = len(fps)
    from collections import Counter
    out['W_status_counts'] = Counter(str(v) for v in out['W_status'].values())
    print('real-equivalent seeds:', len(out['real_equivalent']))
    for e in out['real_equivalent']:
        print('  ', e['name'], 'rational' if e['rational'] else 'irrational', e['R_times_sqrtk_sq'])
    print('distinct fingerprints', len(fps), 'collisions', out['fingerprint_collisions'])
    print('W status counts', dict(out['W_status_counts']))
    json.dump(out, open(os.path.join(HERE, 'side_results.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
