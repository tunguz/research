#!/usr/bin/env python3
"""Independent re-check of the pairwise-incompatible word sets S reported in
data/points2.jsonl (the 'indep_lb' lower bounds at points G of W).

For a pair of Alice words (w, s) a Bob setting excluding both writes G as a
sum of rank-one terms v v^dag with v orthogonal to a ray of w and to a ray of
s, i.e. v ~ perp(a, b) for rays a in w, b in s, a != b, or v in a^perp for a
ray a shared by w and s.  So (w, s) is jointly excludable at G iff
    G in K(w,s) = cone{p p^dag : p = perp(a, b)} + sum_{a in w and s} PSD(a^perp).
This script rebuilds the rays from data/cfg_*.json, forms K(w,s) from scratch
(no use of the evaluator / Cone code), and searches the DUAL certificate:
Hermitian Z with p^dag Z p >= 0 for all lines, Z PSD on every shared plane,
and tr(Z G) <= -1.  A certificate shows the pair is not jointly excludable.
Every pair of S must have one; then any cover needs >= |S| Bob settings at G.
Numerical (Clarabel), with the certificate's slack reported.
Usage: check_indep.py [max_records] [--min-per-orbit] [--near-only] [--out=FILE]
A failed pair is counted against the bound: removing one word of every
failed pair leaves a certified set, so |S| - #failed is still a valid bound.
"""
import itertools
import json
import os
import sys
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
warnings.filterwarnings('ignore')


def ray_key(r):
    k = int(np.argmax(np.abs(r) > 1e-9))
    r = r * np.conj(r[k]) / abs(r[k])
    return tuple(np.round(np.concatenate([r.real, r.imag]), 7).tolist())


def rays_of(spec):
    """Distinct bases (as unordered sets of rays), in order of first appearance."""
    bases, keys = [], []
    for B in spec:
        R = [np.array([complex(*z) for z in v]) for v in B]
        R = [r / np.linalg.norm(r) for r in R]
        key = tuple(sorted(ray_key(r) for r in R))
        if key not in keys:
            keys.append(key)
            bases.append(R)
    return bases


def pair_certificate(G, rw, rs):
    import cvxpy as cp
    lines = []
    shared = []
    for a in rw:
        for b in rs:
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                shared.append(a)
                continue
            p = np.conj(np.cross(a, b))
            lines.append(p / np.linalg.norm(p))
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(Z @ G)) <= -1, cp.abs(cp.real(Z)) <= 1e4, cp.abs(cp.imag(Z)) <= 1e4]
    for p in lines:
        cons.append(cp.real(p.conj() @ Z @ p) >= 0)
    for a in shared:
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        cons.append(U.conj().T @ Z @ U >> 0)
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return False, None
    Zv = (Z.value + Z.value.conj().T) / 2
    slack = min([float(np.real(p.conj() @ Zv @ p)) for p in lines]) if lines else None
    return True, {'trZG': float(np.real(np.trace(Zv @ G))), 'min_line_value': slack}


def main():
    nums = [a for a in sys.argv[1:] if a.isdigit()]
    maxrec = int(nums[0]) if nums else 10 ** 9
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        p = os.path.join(HERE, 'data', fn)
        if os.path.exists(p):
            for l in open(p):
                r = json.loads(l)
                r['source_file'] = fn
                recs.append(r)
    recs = [r for r in recs if r.get('indep_set') and r['point'] != 'I3']
    if '--near-only' in sys.argv:
        recs = [r for r in recs if r['source_file'].startswith('points2_near')]
    outname = 'check_indep.json'
    for a in sys.argv[1:]:
        if a.startswith('--out='):
            outname = a.split('=', 1)[1]
    if '--min-per-orbit' in sys.argv:
        # the most critical record per orbit and file: smallest independent-set bound
        best = {}
        for r in recs:
            key = (r['name'], r['source_file'].startswith('points2_near'))
            if key not in best or r['indep_lb'] < best[key]['indep_lb']:
                best[key] = r
        recs = sorted(best.values(), key=lambda r: (r['name'], r['source_file']))
    recs = recs[:maxrec]
    out = []
    for r in recs:
        bases = rays_of(specs[r['name']])
        words = list(itertools.product(*[range(3) for _ in bases]))
        G = np.array([[complex(*z) for z in row] for row in r['G']])
        G = (G + G.conj().T) / 2
        S = r['indep_set']
        ok = 0
        worst = None
        failed = []
        for i, j in itertools.combinations(S, 2):
            rw = [bases[x][o] for x, o in enumerate(words[i])]
            rs = [bases[x][o] for x, o in enumerate(words[j])]
            good, info = pair_certificate(G, rw, rs)
            if not good:
                failed.append([i, j])
            if good:
                ok += 1
                v = info['min_line_value']
                if v is not None and (worst is None or v < worst):
                    worst = v
        npairs = len(S) * (len(S) - 1) // 2
        out.append({'name': r['name'], 'point': r['point'], 'file': r['source_file'], 'size': len(S), 'pairs': npairs, 'pairs_certified': ok, 'failed_pairs': failed,
                    'certified_lower_bound': len(S) - len(failed),
                    'min_line_value': worst})
        print(r['name'], r['point'], '|S| =', len(S), 'pairs certified', ok, 'of', npairs, flush=True)
        json.dump(out, open(os.path.join(HERE, 'data', outname), 'w'), indent=1)


if __name__ == '__main__':
    main()
