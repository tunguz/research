#!/usr/bin/env python3
"""Independent check of the orbit bookkeeping behind claim C2.

The symmetry group is rebuilt EXACTLY (monomial maps v -> D P v or D P conj(v),
D = diag(1, z^a, z^b) with z a primitive r-th root of unity, r = 6 / 4 / 2 for
e57 / gauss2 / real2), acting on the exact libraries of verify_c2_exact.py.
Only maps that send the library to itself are kept (all are (anti)unitary, so
they preserve orthogonality and hence POVM-(un)excludability of words).

Checks:
  * group sizes (432 / 192 / 24 expected);
  * every certified configuration is the lexicographically smallest element of
    its orbit (i.e. a canonical representative), and certified configurations
    lie in pairwise distinct orbits;
  * membership of the certified five-basis configurations in the archived
    orbit-representative lists (search/results/reps_<lib>.json), and of the
    six-basis ones in e57_six_reps.json;
  * the 1,388 real2 configurations = (real2 orbit reps not in the near-miss
    list) + the two near-misses of povm_cg_unfinished.json;
  * the 402 gauss2 configurations are near-misses of orbits_gauss2.json;
  * the 133 e57 five-basis configurations are e57 orbit reps outside the
    near-miss list;
  * none of the configurations reported elsewhere as having a finite
    (realizable) projective Bob cover is among the certified-dead ones.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_c2_exact as V   # noqa: E402

ROOT = V.ROOT
SURV = V.SURV
SRES = os.path.join(ROOT, 'search', 'results')


def roots(lib):
    h = F(1, 2)
    if lib == 'e57':
        # z = e^{2 pi i/6} = 1/2 + (1/2) sqrt(-3)
        z = (h, h)
        r = 6
    elif lib == 'gauss2':
        z = (F(0), F(1)); r = 4
    else:
        z = (F(-1), F(0)); r = 2
    return z, r


def group_perms(lib, K, rays, bases):
    z, r = roots(lib)
    pw = [K.one]
    for _ in range(r - 1):
        pw.append(K.mul(pw[-1], z))
    def find(v):
        for i, u in enumerate(rays):
            if K.parallel(u, v):
                return i
        return None
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    perms = set()
    for P in itertools.permutations(range(3)):
        for a in range(r):
            for b in range(r):
                D = [K.one, pw[a], pw[b]]
                for cj in (False, True):
                    rp = []
                    ok = True
                    for v in rays:
                        w = [K.conj(c) for c in v] if cj else list(v)
                        g = tuple(K.mul(D[i], w[P[i]]) for i in range(3))
                        j = find(g)
                        if j is None:
                            ok = False; break
                        rp.append(j)
                    if not ok:
                        continue
                    bp = tuple(bidx[tuple(sorted(rp[i] for i in B))] for B in bases)
                    perms.add(bp)
    return sorted(perms)


def orbit(cfg, perms):
    return {tuple(sorted(p[i] for i in cfg)) for p in perms}


def main():
    out = {}
    libs = {lib: V.exact_library(lib) for lib in ('e57', 'gauss2', 'real2')}
    G = {}
    for lib, (K, rays, bases) in libs.items():
        G[lib] = group_perms(lib, K, rays, bases)
        print(lib, 'group', len(G[lib]), flush=True)
    out['group_sizes'] = {lib: len(p) for lib, p in G.items()}

    six = [tuple(e['idx']) for e in json.load(open(os.path.join(SURV, 'exact_dead_words.json')))]
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'exact_dead5.jsonl')) if l.strip()]
    five = {}
    for r in recs:
        five.setdefault(r['lib'], []).append(tuple(r['idx']))

    def canon_check(lib, cfgs):
        perms = G[lib]
        noncanon, orbits_seen, clash = [], {}, []
        for c in cfgs:
            o = orbit(c, perms)
            if min(o) != tuple(sorted(c)):
                noncanon.append(c)
            key = min(o)
            if key in orbits_seen and orbits_seen[key] != c:
                clash.append((orbits_seen[key], c))
            orbits_seen[key] = c
        return {'n': len(cfgs), 'noncanonical': noncanon[:10], 'n_noncanonical': len(noncanon),
                'orbit_clashes': clash[:10], 'n_distinct_orbits': len(orbits_seen)}

    out['six_e57'] = canon_check('e57', six)
    reps6 = {tuple(r) for r in json.load(open(os.path.join(SURV, 'e57_six_reps.json')))['reps']}
    out['six_e57']['in_e57_six_reps'] = sum(1 for c in six if c in reps6)
    print('six', out['six_e57'], flush=True)

    for lib in ('e57', 'gauss2', 'real2'):
        out['five_' + lib] = canon_check(lib, five[lib])
        reps = {tuple(r) for r in json.load(open(os.path.join(SRES, 'reps_%s.json' % lib)))}
        orb = json.load(open(os.path.join(SRES, 'orbits_%s.json' % lib)))
        near = {tuple(t[0]) for t in orb['near']}
        good = [t for t in orb['good']]
        out['five_' + lib]['in_reps'] = sum(1 for c in five[lib] if c in reps)
        out['five_' + lib]['in_near'] = sum(1 for c in five[lib] if c in near)
        out['five_' + lib]['reps_total'] = len(reps)
        out['five_' + lib]['near_total'] = len(near)
        out['five_' + lib]['good_listed'] = good
        out['five_' + lib]['good_in_dead'] = [g for g in good if tuple(g[1]) in set(five[lib])]
        print('five', lib, out['five_' + lib], flush=True)

    # real2 composition
    reps = {tuple(r) for r in json.load(open(os.path.join(SRES, 'reps_real2.json')))}
    near = {tuple(t[0]) for t in json.load(open(os.path.join(SRES, 'orbits_real2.json')))['near']}
    unf = {tuple(t[0]) for t in json.load(open(os.path.join(SRES, 'povm_cg_unfinished.json')))}
    expected = (reps - near) | unf
    out['real2_composition'] = {'reps_minus_near': len(reps - near), 'unfinished': sorted(unf),
                                'unfinished_in_near': all(u in near for u in unf),
                                'expected_set_size': len(expected),
                                'equals_certified_set': expected == set(five['real2'])}
    print('real2 composition', out['real2_composition'], flush=True)

    # configurations with reported finite realizable projective covers must not be dead
    sixrecs = [json.loads(l) for l in open(os.path.join(SURV, 'e57_six.jsonl')) if l.strip()]
    finite6 = [tuple(r['idx']) for r in sixrecs if r.get('min_real') is not None]
    out['six_finite_projective_cover_but_dead'] = [c for c in finite6 if c in set(six)]
    out['six_n_with_finite_min_real'] = len(finite6)
    print('six finite-cover & dead:', out['six_finite_projective_cover_but_dead'], 'of', len(finite6), flush=True)
    json.dump(out, open(os.path.join(HERE, 'verify_c2_orbits_result.json'), 'w'), indent=1, default=str)
    print('wrote')


if __name__ == '__main__':
    main()
