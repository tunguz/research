#!/usr/bin/env python3
"""C7 stress test, static part.
(1) parse the track's results/e57_seven.jsonl: count, duplicates, membership in
    the stored representative list, errors, threshold, min bound;
(2) independent recount of the orbits of 7-subsets of the 22 E57 bases:
    rebuild the 432 maps (monomial 6th-root phases x coordinate permutations x
    optional conjugation) from scratch, check they form a group acting on the
    bases, count orbits by Burnside and by explicit orbit enumeration (union of
    images), and check the stored 644 reps are pairwise inequivalent and cover
    every 7-subset.
Reads the track's files read-only."""
import itertools, json, os, sys
import numpy as np
from collections import Counter
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    reps = json.load(open(os.path.join(SURV, 'results', 'e57_seven_reps.json')))
    R = [tuple(r) for r in reps['reps']]
    out = {}
    idxs = [tuple(r['idx']) for r in recs]
    out['n_records'] = len(recs)
    out['n_unique_idx'] = len(set(idxs))
    out['dups'] = [k for k, v in Counter(idxs).items() if v > 1]
    out['n_not_in_reps'] = sum(1 for i in idxs if i not in set(R))
    out['n_err'] = sum(1 for r in recs if r.get('err'))
    lbs = [r['lb'] for r in recs]
    out['min_lb'] = min(lbs)
    out['n_lb_le_6p000001'] = sum(1 for x in lbs if x <= 6 + 1e-6)
    out['methods'] = dict(Counter(r['method'] for r in recs))
    out['n_full_fallback'] = sum(1 for r in recs if 'full' in r)
    out['lowest10'] = sorted([(r['lb'], r['idx'], r['subset_tries']) for r in recs])[:10]
    out['n_reps_stored'] = len(R)
    # ---- independent library + group
    vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    rays = []
    def same(a, b):
        return abs(abs(np.vdot(a, b)) - 1) < 1e-9
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = v / np.linalg.norm(v)
        if not any(same(v, r) for r in rays):
            rays.append(v)
    n = len(rays)
    Gm = np.abs(np.array(rays).conj() @ np.array(rays).T) < 1e-9
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n) if Gm[i, j] and Gm[i, k] and Gm[j, k]]
    out['n_rays'] = n; out['n_bases'] = len(bases)
    # compare with track's library ordering
    sys.path.insert(0, os.path.join(SURV, '..', '..', '..', 'search'))
    import library_sweep as LS
    LS.init('e57')
    out['library_order_matches_track'] = (len(LS.RAYS) == n and all(same(a, b) for a, b in zip(LS.RAYS, rays))
                                          and [tuple(b) for b in LS.BASES] == bases)
    def find(v):
        for i, r in enumerate(rays):
            if same(v, r):
                return i
        return None
    z = np.exp(2j * np.pi / 6)
    perms = set()
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                for cj in (False, True):
                    D = np.array([1, z ** a, z ** b])
                    rp = []
                    for v in rays:
                        w = np.conj(v) if cj else v
                        rp.append(find(D * w[list(P)]))
                    assert None not in rp
                    bp = tuple(bases.index(tuple(sorted(rp[i] for i in B))) for B in bases)
                    perms.add(bp)
    perms = sorted(perms)
    out['n_group_perms'] = len(perms)
    ps = set(perms)
    closed = all(tuple(p[q[i]] for i in range(len(bases))) in ps for p in perms for q in perms)
    out['group_closed'] = closed
    # Burnside for k=7
    from math import comb
    def fix_count(p, k):
        # number of k-subsets fixed by permutation p = coefficient of x^k in prod over cycles (1 + x^len)
        seen = [False] * len(p); cyc = []
        for i in range(len(p)):
            if not seen[i]:
                L = 0; j = i
                while not seen[j]:
                    seen[j] = True; j = p[j]; L += 1
                cyc.append(L)
        poly = [1] + [0] * k
        for L in cyc:
            new = poly[:]
            for d in range(k + 1 - L):
                new[d + L] += poly[d]
            poly = new
        return poly[k]
    tot = sum(fix_count(p, 7) for p in perms)
    out['burnside_orbits_k7'] = tot / len(perms)
    # explicit orbit enumeration with stored reps
    P = np.array(perms, dtype=np.int16)
    canon_of = {}
    covered = set()
    rep_orbit_sizes = []
    for r in R:
        imgs = set(tuple(sorted(int(t) for t in P[g, list(r)])) for g in range(len(perms)))
        rep_orbit_sizes.append(len(imgs))
        for im in imgs:
            if im in canon_of:
                canon_of[im].append(r)
            else:
                canon_of[im] = [r]
    out['reps_pairwise_inequivalent'] = all(len(v) == 1 for v in canon_of.values())
    out['reps_orbits_cover_all_7subsets'] = (len(canon_of) == comb(22, 7))
    out['sum_orbit_sizes'] = sum(rep_orbit_sizes)
    # orbit sizes of evaluated vs unevaluated
    ev = set(idxs)
    out['evaluated_orbit_weight'] = sum(s for r, s in zip(R, rep_orbit_sizes) if r in ev)
    out['unevaluated_orbit_weight'] = sum(s for r, s in zip(R, rep_orbit_sizes) if r not in ev)
    out['unevaluated_reps'] = [list(r) for r in R if r not in ev]
    json.dump(out, open(os.path.join(HERE, 'results', 'static_check.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'unevaluated_reps'}, indent=1))

if __name__ == '__main__':
    main()
