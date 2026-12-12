#!/usr/bin/env python3
"""Independent adversarial re-check of round-two claim E2/C1 (exact).

Nothing from the track's code is imported; only its JSON outputs are read.

Exact model of the E57 library: every ray has entries in {0} u mu_6, stored as
a tuple of exponents (None = 0 entry, k = zeta^k with zeta = exp(i pi/3)),
normalised so that the first nonzero entry is zeta^0.  Arithmetic is over
Z[w], w = exp(2 pi i/3), elements stored as integer pairs (p, q) = p + q w;
zeta^k in that basis: (1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1).

Ray order = first occurrence in itertools.product(vals, repeat=3) with
vals = [0, zeta^0..zeta^5] (the documented library convention); bases =
mutually orthogonal triples i<j<k in lexicographic order.

Checks
 1. library: 57 rays, 22 bases; recorded rays/ray indices of the dead
    certificates agree with this construction.
 2. symmetry group generated from scratch: monomial matrices with mu_6
    phases, with and without complex conjugation (genuine (anti)unitary
    symmetries of the max-entangled problem); distinct induced permutations
    of the 22 bases; orbits of all C(22,7) 7-subsets by brute force (min over
    the group of the 22-bit image mask, a different canonical form from the
    track's lexicographic tuple); Burnside count by fixed-point counting;
    every orbit holds exactly one listed representative.
 3. dead certificates: H Hermitian over Q(w), tr H < 0, and the 2x2
    compression of H onto a^perp (basis x_i = conj(a_k) e_i - conj(a_i) e_k)
    PSD for every ray a of the word (all three principal minors >= 0), exact
    integer arithmetic after clearing denominators.
 4. clique certificates: 7 distinct valid words, all 21 pairs present, and
    for each pair: H Hermitian, tr H < 0, for every (a1, a2) in rays(w1) x
    rays(w2): equal rays -> 2x2 compression onto a^perp PSD; distinct rays ->
    v = conj(a1 x a2) has v^dag H v >= 0.
 5. bookkeeping: dead reps and clique reps partition the 644 reps.
"""
import itertools
import math
import json
import os
import sys
import time
from fractions import Fraction

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/e57/seven')
OUT = os.path.dirname(os.path.abspath(__file__))

ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


# ---------------------------------------------------------------- Z[w] ----
def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def cj(x):
    return (x[0] - x[1], -x[1])


ZERO = (0, 0)


def is_real(x):
    return x[1] == 0


def vec_of(e):
    """exponent tuple -> vector over Z[w]"""
    return tuple(ZERO if k is None else ZETA[k % 6] for k in e)


def hdot(x, y):
    """x^dag y"""
    s = ZERO
    for i in range(3):
        s = add(s, mul(cj(x[i]), y[i]))
    return s


def cross(x, y):
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))


def canon(e):
    k0 = next(k for k in e if k is not None)
    return tuple(None if k is None else (k - k0) % 6 for k in e)


# ------------------------------------------------------------- library ----
def build_library():
    vals = [None] + list(range(6))
    rays, seen = [], {}
    for e in itertools.product(vals, repeat=3):
        if all(k is None for k in e):
            continue
        c = canon(e)
        if c not in seen:
            seen[c] = len(rays)
            rays.append(c)
    vecs = [vec_of(r) for r in rays]
    n = len(rays)
    orth = [[hdot(vecs[i], vecs[j]) == ZERO for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, seen, vecs, bases


# ---------------------------------------------------------------- group ----
def group_perms(rays, seen, bases, with_conj=True):
    bidx = {frozenset(b): t for t, b in enumerate(bases)}
    perms = set()
    for pi in itertools.permutations(range(3)):
        for m in itertools.product(range(6), repeat=3):
            for c in ((0, 1) if with_conj else (0,)):
                rmap = []
                for r in rays:
                    e = [None if k is None else ((-k if c else k) + m[i]) % 6 for i, k in enumerate(r)]
                    new = [None] * 3
                    for i in range(3):
                        new[pi[i]] = e[i]
                    rmap.append(seen[canon(tuple(new))])
                assert sorted(rmap) == list(range(len(rays)))
                bmap = tuple(bidx[frozenset(rmap[i] for i in b)] for b in bases)
                assert sorted(bmap) == list(range(len(bases)))
                perms.add(bmap)
    return sorted(perms)


def orbit_check(perms, reps, nb=22, k=7):
    P = np.array(perms, dtype=np.int64)
    combos = np.array(list(itertools.combinations(range(nb), k)), dtype=np.int64)
    masks = np.zeros(len(combos), dtype=np.int64)
    for j in range(k):
        masks |= (np.int64(1) << combos[:, j])
    lo_bits, hi_bits = 11, nb - 11
    best = np.full(len(masks), np.iinfo(np.int64).max, dtype=np.int64)
    fixed_total = 0
    xs_lo = np.arange(1 << lo_bits, dtype=np.int64)
    xs_hi = np.arange(1 << hi_bits, dtype=np.int64)
    for p in P:
        Tlo = np.zeros(1 << lo_bits, dtype=np.int64)
        for b in range(lo_bits):
            Tlo |= ((xs_lo >> b) & 1) << p[b]
        Thi = np.zeros(1 << hi_bits, dtype=np.int64)
        for b in range(hi_bits):
            Thi |= ((xs_hi >> b) & 1) << p[lo_bits + b]
        img = Tlo[masks & ((1 << lo_bits) - 1)] | Thi[masks >> lo_bits]
        assert np.all(np.bitwise_count(img) == k) if hasattr(np, 'bitwise_count') else True
        fixed_total += int(np.sum(img == masks))
        np.minimum(best, img, out=best)
    canon_set = set(int(x) for x in np.unique(best))
    pos = {int(m): i for i, m in enumerate(masks)}
    rep_masks = []
    for r in reps:
        mm = 0
        for t in r:
            mm |= 1 << t
        rep_masks.append(mm)
    rep_canon = [int(best[pos[mm]]) for mm in rep_masks]
    orbit_sizes = {}
    for b in best:
        orbit_sizes[int(b)] = orbit_sizes.get(int(b), 0) + 1
    return {
        'subsets': int(len(combos)),
        'group_distinct_base_perms': int(len(P)),
        'orbits_bruteforce': len(canon_set),
        'burnside_orbits': Fraction(fixed_total, len(P)),
        'reps_listed': len(reps),
        'reps_distinct_as_sets': len(set(frozenset(r) for r in reps)),
        'reps_all_7_distinct_in_range': all(len(set(r)) == k and all(0 <= t < nb for t in r) for r in reps),
        'reps_hit_distinct_orbits': len(set(rep_canon)) == len(reps),
        'reps_cover_all_orbits': set(rep_canon) == canon_set,
        'sum_orbit_sizes_of_reps': int(sum(orbit_sizes[c] for c in set(rep_canon))),
    }


# ---------------------------------------------------- certificate maths ----
def H_int(Hs):
    """parse 3x3 H with entries [p, q] meaning p + q w (strings); return
    integer matrix over Z[w] (scaled by a positive common denominator)."""
    fr = [[(Fraction(Hs[i][j][0]), Fraction(Hs[i][j][1])) for j in range(3)] for i in range(3)]
    den = 1
    for i in range(3):
        for j in range(3):
            for x in fr[i][j]:
                den = den * x.denominator // math.gcd(den, x.denominator)
    M = [[(int(fr[i][j][0] * den), int(fr[i][j][1] * den)) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            assert Fraction(M[i][j][0], den) == fr[i][j][0] and Fraction(M[i][j][1], den) == fr[i][j][1]
    return M, den


def hermitian(M):
    return all(M[j][i] == cj(M[i][j]) for i in range(3) for j in range(3))


def trace(M):
    return add(add(M[0][0], M[1][1]), M[2][2])


def form(M, x, y):
    """x^dag M y"""
    s = ZERO
    for i in range(3):
        if x[i] == ZERO:
            continue
        ci = cj(x[i])
        for j in range(3):
            if y[j] == ZERO:
                continue
            s = add(s, mul(mul(ci, M[i][j]), y[j]))
    return s


def perp_basis(a):
    """two independent vectors spanning a^perp = {x : a^dag x = 0}"""
    k = next(i for i in range(3) if a[i] != ZERO)
    out = []
    for i in range(3):
        if i == k:
            continue
        x = [ZERO, ZERO, ZERO]
        x[i] = cj(a[k])
        x[k] = sub(ZERO, cj(a[i]))
        x = tuple(x)
        assert hdot(a, x) == ZERO
        out.append(x)
    return out


def psd_on_plane(M, a):
    x1, x2 = perp_basis(a)
    m11, m22, m12 = form(M, x1, x1), form(M, x2, x2), form(M, x1, x2)
    assert is_real(m11) and is_real(m22)
    det = sub(mul(m11, m22), mul(m12, cj(m12)))
    assert is_real(det)
    return m11[0] >= 0 and m22[0] >= 0 and det[0] >= 0


def float_check_plane(Hc, a_c):
    """floating-point sanity (not part of the proof): min eigenvalue of H on a^perp"""
    a = a_c / np.linalg.norm(a_c)
    Q = np.eye(3) - np.outer(a, a.conj())
    w = np.linalg.eigvalsh(Q @ Hc @ Q)
    return float(np.sort(w)[1])  # one eigenvalue is 0 along a; the other two must be >= 0 (approx)


def to_complex_vec(v):
    w = complex(-0.5, np.sqrt(3) / 2)
    return np.array([p + q * w for p, q in v], dtype=complex)


def to_complex_mat(M, den):
    w = complex(-0.5, np.sqrt(3) / 2)
    return np.array([[(M[i][j][0] + M[i][j][1] * w) / den for j in range(3)] for i in range(3)], dtype=complex)


def word_rays(bases, vecs, rays, idx, word):
    return [bases[idx[x]][o] for x, o in enumerate(word)]


def check_dead(rec, rays, vecs, bases):
    idx, cw = rec['idx'], rec['certified_word']
    word = cw['word']
    if len(word) != len(idx) or any(not (0 <= o < 3) for o in word):
        return 'bad word', None
    rids = word_rays(bases, vecs, rays, idx, word)
    if list(cw['ray_indices']) != rids:
        return 'ray index mismatch', None
    # the recorded explicit rays must be the same projective points as mine
    for r_rec, rid in zip(cw['rays'], rids):
        v_rec = tuple((int(Fraction(p)), int(Fraction(q))) for p, q in r_rec)
        if any(c != ZERO for c in cross(v_rec, vecs[rid])):
            return 'recorded ray differs from library ray', None
    M, den = H_int(cw['certificate']['H'])
    if not hermitian(M):
        return 'H not Hermitian', None
    tr = trace(M)
    if not (is_real(tr) and tr[0] < 0):
        return 'trace not negative', None
    if Fraction(cw['certificate']['trace']) != Fraction(tr[0], den):
        return 'recorded trace mismatch', None
    for rid in set(rids):
        if not psd_on_plane(M, vecs[rid]):
            return 'not PSD on a^perp for ray %d' % rid, None
    Hc = to_complex_mat(M, den)
    fmin = min(float_check_plane(Hc, to_complex_vec(vecs[rid])) for rid in set(rids))
    return None, {'trace': float(Fraction(tr[0], den)), 'float_min_eig_on_planes': fmin,
                  'distinct_rays_in_word': len(set(rids))}


def check_pair(M, r1, r2, vecs):
    if not hermitian(M):
        return 'H not Hermitian', 0, 0
    tr = trace(M)
    if not (is_real(tr) and tr[0] < 0):
        return 'trace not negative', 0, 0
    nl = npl = 0
    lines_done, planes_done = set(), set()
    for a in r1:
        for b in r2:
            if a == b:
                if a in planes_done:
                    continue
                planes_done.add(a)
                npl += 1
                if not psd_on_plane(M, vecs[a]):
                    return 'not PSD on shared plane %d' % a, nl, npl
            else:
                cr = cross(vecs[a], vecs[b])
                assert any(c != ZERO for c in cr)  # distinct canonical rays are not parallel
                v = tuple(cj(c) for c in cr)
                assert hdot(v, vecs[a]) == ZERO and hdot(v, vecs[b]) == ZERO
                key = frozenset((a, b))
                if key in lines_done:
                    continue
                lines_done.add(key)
                nl += 1
                f = form(M, v, v)
                assert is_real(f)
                if f[0] < 0:
                    return 'negative on perp(%d,%d)' % (a, b), nl, npl
    return None, nl, npl


def check_clique(rec, rays, vecs, bases, need_k=7):
    idx = rec['idx']
    clique = [tuple(w) for w in rec['clique_numeric']]
    if len(clique) < need_k:
        return 'clique too small (%d)' % len(clique), None
    if len(set(clique)) != len(clique):
        return 'repeated word', None
    for w in clique:
        if len(w) != len(idx) or any(not (0 <= o < 3) for o in w):
            return 'bad word', None
    certs = {}
    for pc in rec['pair_certificates']:
        key = frozenset((tuple(pc['pair'][0]), tuple(pc['pair'][1])))
        if len(key) != 2:
            continue
        certs[key] = pc['certificate']
    stats = {'lines': 0, 'planes': 0, 'max_trace': None}
    for w1, w2 in itertools.combinations(clique, 2):
        c = certs.get(frozenset((w1, w2)))
        if c is None:
            return 'missing certificate for a pair', None
        M, den = H_int(c['H'])
        r1 = word_rays(bases, vecs, rays, idx, w1)
        r2 = word_rays(bases, vecs, rays, idx, w2)
        why, nl, npl = check_pair(M, r1, r2, vecs)
        if why:
            return why, None
        stats['lines'] += nl
        stats['planes'] += npl
        t = float(Fraction(trace(M)[0], den))
        stats['max_trace'] = t if stats['max_trace'] is None else max(stats['max_trace'], t)
    return None, stats


def main():
    t0 = time.time()
    res = {'claim': 'E2/C1', 'kind': 'exact re-check with independent code'}
    rays, seen, vecs, bases = build_library()
    res['library'] = {'rays': len(rays), 'bases': len(bases)}
    print('library', len(rays), len(bases), flush=True)
    assert len(rays) == 57 and len(bases) == 22

    reps = [tuple(r) for r in json.load(open(os.path.join(ROOT, 'attack/povm/survivors/results/e57_seven_reps.json')))['reps']]

    # ---- group and orbits
    perms_u = group_perms(rays, seen, bases, with_conj=False)
    perms = group_perms(rays, seen, bases, with_conj=True)
    conj_perm = tuple(seen[canon(tuple(None if k is None else (-k) % 6 for k in rays[i]))] for i in range(len(rays)))
    bidx = {frozenset(b): t for t, b in enumerate(bases)}
    conj_bperm = tuple(bidx[frozenset(conj_perm[i] for i in b)] for b in bases)
    res['group'] = {'unitary_monomial_distinct_base_perms': len(perms_u),
                    'with_conjugation_distinct_base_perms': len(perms),
                    'conjugation_in_group': conj_bperm in set(perms),
                    'conjugation_base_perm': list(conj_bperm)}
    print('group', len(perms_u), len(perms), flush=True)
    oc = orbit_check(perms, reps)
    oc['burnside_orbits'] = str(oc['burnside_orbits'])
    res['orbits'] = oc
    oc_u = orbit_check(perms_u, reps)
    res['orbits_unitary_only_for_reference'] = {'orbits_bruteforce': oc_u['orbits_bruteforce'],
                                                'burnside_orbits': str(oc_u['burnside_orbits'])}
    print('orbits', json.dumps(oc), flush=True)

    # ---- dead certificates
    dead_recs = [json.loads(l) for l in open(os.path.join(TRACK, 'results/dead7_exact.jsonl')) if l.strip()]
    dead_ok, dead_fail, fmins, traces = [], [], [], []
    for r in dead_recs:
        why, info = check_dead(r, rays, vecs, bases)
        if why:
            dead_fail.append([r['idx'], why])
        else:
            dead_ok.append(tuple(r['idx']))
            fmins.append(info['float_min_eig_on_planes'])
            traces.append(info['trace'])
    res['dead'] = {'records': len(dead_recs), 'verified': len(dead_ok), 'failed': dead_fail,
                   'distinct_orbits_verified': len(set(frozenset(x) for x in dead_ok)),
                   'max_trace': max(traces) if traces else None,
                   'float_min_eig_on_planes_min': min(fmins) if fmins else None}
    print('dead', res['dead']['verified'], 'failed', len(dead_fail), flush=True)

    # ---- clique certificates
    cl_ok, cl_fail = {}, []
    lines = planes = 0
    maxtr = None
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        recs = [json.loads(l) for l in open(os.path.join(TRACK, 'results', fn)) if l.strip()]
        n_ok = 0
        for r in recs:
            why, st = check_clique(r, rays, vecs, bases)
            if why:
                cl_fail.append([fn, r['idx'], why])
            else:
                n_ok += 1
                cl_ok[frozenset(r['idx'])] = fn
                lines += st['lines']; planes += st['planes']
                maxtr = st['max_trace'] if maxtr is None else max(maxtr, st['max_trace'])
        res['clique_' + fn] = {'records': len(recs), 'verified_k7': n_ok}
        print(fn, len(recs), 'verified', n_ok, flush=True)
    res['clique'] = {'distinct_orbits_verified': len(cl_ok), 'failed_or_too_small': cl_fail,
                     'lines_checked': lines, 'planes_checked': planes, 'max_trace': maxtr}

    # ---- bookkeeping
    rep_sets = set(frozenset(r) for r in reps)
    dead_sets = set(frozenset(x) for x in dead_ok)
    cl_sets = set(cl_ok)
    res['partition'] = {
        'dead_subset_of_reps': dead_sets <= rep_sets,
        'clique_subset_of_reps': cl_sets <= rep_sets,
        'dead_and_clique_overlap': len(dead_sets & cl_sets),
        'covered': len((dead_sets | cl_sets) & rep_sets),
        'uncovered_reps': [sorted(s) for s in rep_sets - dead_sets - cl_sets],
    }
    # orbits7 verdict bookkeeping (read only)
    ver = {}
    for l in open(os.path.join(TRACK, 'results/orbits7.jsonl')):
        if l.strip():
            r = json.loads(l)
            ver[frozenset(r['idx'])] = r['verdict']
    res['orbits7_verdicts_consistent'] = (
        all(ver.get(s) == 'dead-exact' for s in dead_sets) and
        all(ver.get(s) == 'lb>=7-exact-clique' for s in cl_sets - dead_sets) and len(ver) == 644)
    res['time_s'] = time.time() - t0
    json.dump(res, open(os.path.join(OUT, 'verify_c1_out.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in res.items() if k not in ('group',)}, indent=1, default=str))


if __name__ == '__main__':
    main()
