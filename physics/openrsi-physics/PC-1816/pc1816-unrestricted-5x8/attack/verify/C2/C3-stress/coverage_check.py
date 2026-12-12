#!/usr/bin/env python3
"""C3-stress: independent coverage check for claim C3 (5x8 at G = I).

1. Rebuild the e57 and real2 libraries from their definitions (own code),
   build the symmetry group (monomial unitaries with root-of-unity phases,
   plus complex conjugation) independently, and compute the orbits of ALL
   5-subsets of bases by union-find.  Compare with search/results/reps_*.json.
2. Check that (earlier POVM CG results with LB > 8, converged) union (the
   1,928-job list with a result above 8 or a dead word) covers every e57 and
   real2 orbit and every gauss2/u12 near-miss (projective LP <= 12.5).
Writes coverage_check.json next to this script."""
import itertools
import json
import os
import sys
from collections import Counter, defaultdict

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SR = os.path.join(ROOT, 'search', 'results')
CR = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')


def lib_rays(name):
    if name == 'e57':
        vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    elif name == 'real2':
        vals = [0, 1, -1, 2, -2]
    else:
        raise ValueError
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        n = np.linalg.norm(v)
        if n < 1e-9:
            continue
        v = v / n
        if not any(abs(abs(np.vdot(v, r)) - 1) < 1e-9 for r in rays):
            rays.append(v)
    return rays


def lib_bases(rays):
    n = len(rays)
    R = np.array(rays)
    O = np.abs(R.conj() @ R.T) < 1e-9
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if O[i, j]:
                for k in range(j + 1, n):
                    if O[i, k] and O[j, k]:
                        out.append((i, j, k))
    return out


def ray_index(rays, v):
    for i, r in enumerate(rays):
        if abs(abs(np.vdot(v, r)) - 1) < 1e-9:
            return i
    return None


def group(rays, bases, r):
    zeta = np.exp(2j * np.pi / r)
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    perms = set()
    for P in itertools.permutations(range(3)):
        for a in range(r):
            for b in range(r):
                for cj in (False, True):
                    D = np.array([1, zeta ** a, zeta ** b])
                    rp = []
                    ok = True
                    for v in rays:
                        w = np.conj(v) if cj else v
                        w = D * w[list(P)]
                        k = ray_index(rays, w)
                        if k is None:
                            ok = False
                            break
                        rp.append(k)
                    if not ok:
                        continue
                    bp = []
                    for B in bases:
                        key = tuple(sorted(rp[i] for i in B))
                        if key not in bidx:
                            ok = False
                            break
                        bp.append(bidx[key])
                    if ok:
                        perms.add(tuple(bp))
    return sorted(perms)


def orbits(nb, perms, k=5):
    combos = list(itertools.combinations(range(nb), k))
    index = {c: i for i, c in enumerate(combos)}
    parent = list(range(len(combos)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for p in perms:
        for i, c in enumerate(combos):
            j = index[tuple(sorted(p[t] for t in c))]
            a, b = find(i), find(j)
            if a != b:
                parent[a] = b
    orb = defaultdict(list)
    for i, c in enumerate(combos):
        orb[find(i)].append(c)
    return combos, index, find, orb


def main():
    out = {}
    # ---------- earlier POVM CG results (search/results/povm_cg_part*.jsonl) -------
    earlier = {}
    for fn in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for line in open(os.path.join(SR, fn)):
            if not line.strip():
                continue
            lib, idx, t, heavy, dt, err = json.loads(line)
            earlier.setdefault((lib, tuple(idx)), []).append((t, heavy, err, fn))
    earlier_ok = {k for k, v in earlier.items() if any(e is None and h is False and t is not None and t > 8 + 1e-6
                                                         for t, h, e, _ in v)}
    earlier_bad = {k: v for k, v in earlier.items() if k not in earlier_ok}
    out['earlier_records'] = sum(len(v) for v in earlier.values())
    out['earlier_distinct_configs'] = len(earlier)
    out['earlier_ok_lb_gt_8'] = len(earlier_ok)
    out['earlier_not_ok'] = [[k[0], list(k[1]), v] for k, v in earlier_bad.items()]
    out['earlier_by_lib'] = dict(Counter(k[0] for k in earlier))
    out['earlier_min_lb_by_lib'] = {}
    for lib in ('e57', 'u12', 'gauss2', 'real2'):
        vals = sorted((max(t for t, h, e, _ in v if t is not None), k[1]) for k, v in earlier.items() if k[0] == lib)
        out['earlier_min_lb_by_lib'][lib] = vals[:4]
    # ---------- C2 5x8 results ----------
    jobs = [(l, tuple(i)) for l, i in json.load(open(os.path.join(CR, 'jobs_5x8_cg.json')))]
    res = {}
    for fn in ('fast_5x8.jsonl', 'fast_5x8_rev.jsonl'):
        for line in open(os.path.join(CR, fn)):
            if line.strip():
                r = json.loads(line)
                k = (r['lib'], tuple(r['idx']))
                res.setdefault(k, []).append(r)
    dead_cert = {}
    for line in open(os.path.join(CR, 'exact_dead5.jsonl')):
        if line.strip():
            r = json.loads(line)
            dead_cert[(r['lib'], tuple(r['idx']))] = r['certified_word'] is not None
    c2_ok = set()
    c2_dead_flag = set()
    for k in jobs:
        rs = [r for r in res.get(k, []) if not r.get('err')]
        if any(r.get('method') == 'unexcludable-word' for r in rs):
            c2_dead_flag.add(k)
        if any(r.get('lb', 0) > 8 + 1e-6 for r in rs):
            c2_ok.add(k)
    out['jobs'] = len(jobs)
    out['jobs_distinct'] = len(set(jobs))
    out['jobs_with_result_gt_8'] = len(c2_ok)
    out['jobs_flagged_dead'] = len(c2_dead_flag)
    out['jobs_flagged_dead_with_exact_cert'] = sum(1 for k in c2_dead_flag if dead_cert.get(k))
    out['exact_cert_records_not_flagged_dead'] = [list(k) for k in dead_cert if k not in c2_dead_flag]
    out['jobs_overlapping_earlier'] = [[k[0], list(k[1])] for k in jobs if k in earlier]
    ruled_out = earlier_ok | c2_ok
    # ---------- orbits ----------
    for lib, r in (('e57', 6), ('real2', 2)):
        rays = lib_rays(lib)
        bases = lib_bases(rays)
        perms = group(rays, bases, r)
        combos, index, find, orb = orbits(len(bases), perms)
        reps = [tuple(x) for x in json.load(open(os.path.join(SR, 'reps_%s.json' % lib)))]
        rep_roots = Counter(find(index[c]) for c in reps)
        info = {'rays': len(rays), 'bases': len(bases), 'group_size': len(perms),
                'subsets': len(combos), 'orbits_union_find': len(orb), 'reps_file': len(reps),
                'reps_in_distinct_orbits': len(rep_roots) == len(reps),
                'orbits_without_rep': sum(1 for root in orb if root not in rep_roots)}
        # library ordering check against search/library_sweep
        sys.path.insert(0, os.path.join(ROOT, 'search'))
        import library_sweep as LS
        LS.init(lib)
        info['same_rays_as_library_sweep'] = (len(LS.RAYS) == len(rays) and
                                              all(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a, b in zip(LS.RAYS, rays)))
        info['same_bases_as_library_sweep'] = [tuple(b) for b in LS.BASES] == bases
        # coverage of every orbit
        covered_orbits = set()
        how = Counter()
        for (l, idx) in ruled_out:
            if l != lib:
                continue
            covered_orbits.add(find(index[tuple(sorted(idx))]))
        missing = [list(min(orb[root])) for root in orb if root not in covered_orbits]
        info['orbits_ruled_out'] = len(covered_orbits)
        info['orbits_missing'] = missing[:50]
        info['n_orbits_missing'] = len(missing)
        near = json.load(open(os.path.join(SR, 'orbits_%s.json' % lib)))['near']
        info['near_misses'] = len(near)
        info['near_in_earlier_ok'] = sum(1 for idx, lp, k in near if (lib, tuple(idx)) in earlier_ok)
        info['near_in_c2_jobs'] = sum(1 for idx, lp, k in near if (lib, tuple(idx)) in set(jobs))
        info['jobs_for_lib'] = sum(1 for l, i in jobs if l == lib)
        info['jobs_not_reps'] = [list(i) for l, i in jobs if l == lib and tuple(i) not in set(reps)]
        out[lib] = info
        print(lib, json.dumps(info)[:1500], flush=True)
    for lib in ('gauss2', 'u12'):
        near = json.load(open(os.path.join(SR, 'orbits_%s.json' % lib)))['near']
        miss = [[idx, lp] for idx, lp, k in near if (lib, tuple(idx)) not in ruled_out]
        out[lib] = {'near_misses': len(near), 'near_ruled_out': len(near) - len(miss), 'missing': miss[:20],
                    'near_in_earlier_ok': sum(1 for idx, lp, k in near if (lib, tuple(idx)) in earlier_ok),
                    'near_in_c2_ok': sum(1 for idx, lp, k in near if (lib, tuple(idx)) in c2_ok),
                    'jobs_for_lib': sum(1 for l, i in jobs if l == lib),
                    'jobs_not_near': sum(1 for l, i in jobs if l == lib and list(i) not in [n[0] for n in near])}
        print(lib, out[lib], flush=True)
    json.dump(out, open(os.path.join(HERE, 'coverage_check.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in out.items() if k not in ('e57', 'real2', 'gauss2', 'u12')}, default=str)[:3000])


if __name__ == '__main__':
    main()
