#!/usr/bin/env python3
"""Independent exact re-verification of claim C1 (track E2, round two).

Written from scratch by the C1-logic verifier; shares no code with the track.
Arithmetic: Z[omega] as integer pairs (x, y) = x + y*omega, omega = e^{2 pi i/3},
omega^2 = -1 - omega, conj(omega) = omega^2.  Certificates H (given as p + q*omega
with rational p, q) are scaled by a positive integer to Z[omega]; every test is a
sign test on an integer, so the whole check is exact.

What is checked
 (A) E57 library rebuilt exactly (entries in {0} u 6th roots of unity, rays
     modulo phase), in the enumeration order of search/library_sweep.py, so that
     basis/word indices in the track's records can be interpreted.  The order is
     cross-checked against library_sweep's floats (only for index alignment).
 (B) Symmetry group: monomial maps diag(1, z^a, z^b) P (z = e^{i pi/3}), optionally
     composed with complex conjugation, acting on the 22 bases; closure checked;
     orbits of all C(22,7) 7-subsets computed (a) by canonical bitmask minimum over
     the group, (b) by connected components of a generator graph; Burnside count;
     check that the 644 listed reps hit every orbit exactly once.
 (C) Dead-word certificates (dead7_exact.jsonl): H Hermitian, tr H < 0, H PSD on
     every plane a^perp of the word's rays, tested by a 2x2 compression B^dag H B
     with an explicit basis B of a^perp (2x2 principal minors) - a different test
     from the track's Q H Q 3x3 minors.
 (D) Clique certificates (clique7.jsonl, clique7_retry.jsonl): 7 distinct words,
     all 21 pairs certified: for every a1 in w1, a2 in w2: if a1 || a2 then H PSD
     on a1^perp (2x2 compression); else v = conj(a1 x a2) is checked orthogonal to
     both and v^dag H v >= 0.
 (E) Partition: verified dead idx set and verified clique idx set are disjoint and
     their union is exactly the 644 reps.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import lcm

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E2 = os.path.join(ROOT, 'round2/e57/seven')
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------- Z[omega] arithmetic: (x, y) = x + y*omega ----------------
ZERO = (0, 0)
ONE = (1, 0)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(a, b):
    x1, y1 = a
    x2, y2 = b
    yy = y1 * y2
    return (x1 * x2 - yy, x1 * y2 + y1 * x2 - yy)


def cj(a):
    return (a[0] - a[1], -a[1])


def neg(a):
    return (-a[0], -a[1])


def is_real(a):
    return a[1] == 0


def to_c(a):
    w = complex(-0.5, np.sqrt(3) / 2)
    return a[0] + a[1] * w


# sixth roots of unity z^k, z = e^{i pi/3} = 1 + omega
Z6 = [ONE]
for _ in range(5):
    Z6.append(mul(Z6[-1], (1, 1)))
assert mul(Z6[-1], (1, 1)) == ONE
for k, z in enumerate(Z6):
    assert abs(to_c(z) - np.exp(1j * np.pi * k / 3)) < 1e-12


def vdot(u, v):  # u^dag v
    s = ZERO
    for i in range(3):
        s = add(s, mul(cj(u[i]), v[i]))
    return s


def cross(u, v):
    return [sub(mul(u[1], v[2]), mul(u[2], v[1])),
            sub(mul(u[2], v[0]), mul(u[0], v[2])),
            sub(mul(u[0], v[1]), mul(u[1], v[0]))]


def parallel(u, v):
    return all(c == ZERO for c in cross(u, v))


def inv_unit(z):
    # z a sixth root of unity -> z^{-1} = conj(z)
    return cj(z)


def canon(v):
    """Ray key: divide by the first nonzero entry (all entries are 0 or units)."""
    k = next(i for i in range(3) if v[i] != ZERO)
    iv = inv_unit(v[k])
    assert mul(iv, v[k]) == ONE
    return tuple(mul(iv, t) for t in v)


# ---------------- (A) the E57 library ----------------
def build_library():
    vals = [ZERO] + Z6           # same order as library_sweep: [0] + exp(2 pi i k/6)
    rays = []
    keys = {}
    for v in itertools.product(vals, repeat=3):
        v = list(v)
        if all(t == ZERO for t in v):
            continue
        if any(parallel(v, r) for r in rays):
            continue
        keys[canon(v)] = len(rays)
        rays.append(v)
    bases = []
    n = len(rays)
    orth = [[vdot(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases, keys


def crosscheck_with_library_sweep(rays, bases):
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    LS.init('e57')
    ok = len(LS.RAYS) == len(rays) and [tuple(b) for b in LS.BASES] == [tuple(b) for b in bases]
    worst = 0.0
    for r, f in zip(rays, LS.RAYS):
        z = np.array([to_c(t) for t in r])
        z = z / np.linalg.norm(z)
        f = np.asarray(f, complex) / np.linalg.norm(f)
        worst = max(worst, abs(abs(np.vdot(z, f)) - 1))
    return ok and worst < 1e-12, worst


# ---------------- (B) symmetry group and orbits ----------------
def group(rays, bases, keys):
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    perms = {}
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                for conj in (False, True):
                    D = [ONE, Z6[a], Z6[b]]
                    rp = []
                    for v in rays:
                        w = [cj(t) for t in v] if conj else list(v)
                        w = [w[P[i]] for i in range(3)]
                        w = [mul(D[i], w[i]) for i in range(3)]
                        rp.append(keys[canon(w)])
                    assert sorted(rp) == list(range(len(rays)))
                    bp = tuple(bidx[tuple(sorted(rp[i] for i in B))] for B in bases)
                    perms.setdefault(bp, (P, a, b, conj))
    return perms


def check_closure(plist):
    S = set(plist)
    for p in plist:
        for q in plist:
            if tuple(p[q[i]] for i in range(len(q))) not in S:
                return False
    return True


def orbits(plist, nb=22, k=7):
    combos = np.array(list(itertools.combinations(range(nb), k)), dtype=np.int64)
    masks = (np.int64(1) << combos).sum(axis=1)
    P = np.array(plist, dtype=np.int64)
    best = masks.copy()
    for p in P:
        img = (np.int64(1) << p[combos]).sum(axis=1)
        best = np.minimum(best, img)
    n_canon = len(np.unique(best))
    # Burnside
    fixed = 0
    for p in plist:
        seen = [False] * nb
        cyc = []
        for i in range(nb):
            if not seen[i]:
                L = 0
                j = i
                while not seen[j]:
                    seen[j] = True
                    j = p[j]
                    L += 1
                cyc.append(L)
        ways = [0] * (k + 1)
        ways[0] = 1
        for L in cyc:
            for t in range(k, L - 1, -1):
                ways[t] += ways[t - L]
        fixed += ways[k]
    return combos, masks, best, n_canon, Fr(fixed, len(plist))


def components_by_generators(gens, combos, masks):
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    order = np.argsort(masks)
    sm = masks[order]
    rows, cols = [], []
    for g in gens:
        g = np.array(g, dtype=np.int64)
        img = (np.int64(1) << g[combos]).sum(axis=1)
        pos = np.searchsorted(sm, img)
        assert np.all(sm[pos] == img)
        rows.append(np.arange(len(combos)))
        cols.append(order[pos])
    r = np.concatenate(rows)
    c = np.concatenate(cols)
    A = coo_matrix((np.ones(len(r)), (r, c)), shape=(len(combos), len(combos)))
    ncomp, lab = connected_components(A, directed=True, connection='weak')
    return ncomp, lab


# ---------------- certificates ----------------
def frac_pairs_to_zomega(Hs):
    """H entries [p, q] meaning p + q*omega -> (L, integer matrix of (x, y)), L > 0."""
    F = [[(Fr(e[0]), Fr(e[1])) for e in row] for row in Hs]
    L = 1
    for row in F:
        for p, q in row:
            L = lcm(L, p.denominator, q.denominator)
    M = [[(int(p * L), int(q * L)) for p, q in row] for row in F]
    for row, frow in zip(M, F):
        for (x, y), (p, q) in zip(row, frow):
            assert Fr(x, L) == p and Fr(y, L) == q
    return L, M


def hermitian(H):
    return all(H[j][i] == cj(H[i][j]) for i in range(3) for j in range(3))


def trace(H):
    return add(add(H[0][0], H[1][1]), H[2][2])


def form(H, u, v):  # u^dag H v
    s = ZERO
    for i in range(3):
        if u[i] == ZERO:
            continue
        ci = cj(u[i])
        for j in range(3):
            if v[j] == ZERO:
                continue
            s = add(s, mul(ci, mul(H[i][j], v[j])))
    return s


def perp_basis(a):
    p = next(i for i in range(3) if a[i] != ZERO)
    out = []
    for q in range(3):
        if q == p:
            continue
        v = [ZERO, ZERO, ZERO]
        v[q] = cj(a[p])
        v[p] = neg(cj(a[q]))
        assert vdot(a, v) == ZERO
        out.append(v)
    return out


def psd_on_perp(H, a):
    b1, b2 = perp_basis(a)
    m11 = form(H, b1, b1)
    m22 = form(H, b2, b2)
    m12 = form(H, b1, b2)
    m21 = form(H, b2, b1)
    assert is_real(m11) and is_real(m22) and m21 == cj(m12)
    det = sub(mul(m11, m22), mul(m12, m21))
    assert is_real(det)
    return m11[0] >= 0 and m22[0] >= 0 and det[0] >= 0


def check_dead(rec, rays, bases, reps_set):
    idx = tuple(rec['idx'])
    if len(idx) != 7 or idx not in reps_set:
        return 'idx not a listed rep'
    cw = rec.get('certified_word')
    if not cw:
        return 'no certified word'
    w = cw['word']
    if len(w) != 7 or any(o not in (0, 1, 2) for o in w):
        return 'bad word'
    ray_ids = [bases[idx[x]][w[x]] for x in range(7)]
    if 'ray_indices' in cw and list(cw['ray_indices']) != ray_ids:
        return 'ray_indices field disagrees (informational)'
    L, H = frac_pairs_to_zomega(cw['certificate']['H'])
    if not hermitian(H):
        return 'H not Hermitian'
    t = trace(H)
    if not (is_real(t) and t[0] < 0):
        return 'trace not negative'
    for r in ray_ids:
        if not psd_on_perp(H, rays[r]):
            return 'H not PSD on a^perp'
    return None


def check_pair(H, R1, R2):
    for a1 in R1:
        for a2 in R2:
            c = cross(a1, a2)
            if all(t == ZERO for t in c):
                if not psd_on_perp(H, a1):
                    return 'plane'
            else:
                v = [cj(t) for t in c]
                assert vdot(a1, v) == ZERO and vdot(a2, v) == ZERO
                f = form(H, v, v)
                assert is_real(f)
                if f[0] < 0:
                    return 'line'
    return None


def check_clique(rec, rays, bases, reps_set):
    idx = tuple(rec['idx'])
    if len(idx) != 7 or idx not in reps_set:
        return 'idx not a listed rep', 0
    words = [tuple(w) for w in rec['clique_numeric']]
    k = len(words)
    if len(set(words)) != k:
        return 'repeated word', k
    for w in words:
        if len(w) != 7 or any(o not in (0, 1, 2) for o in w):
            return 'bad word', k
    certs = {}
    for pc in rec['pair_certificates']:
        if pc.get('certificate') is None:
            continue
        key = frozenset((tuple(pc['pair'][0]), tuple(pc['pair'][1])))
        certs[key] = pc['certificate']
    R = {w: [rays[bases[idx[x]][w[x]]] for x in range(7)] for w in words}
    for w1, w2 in itertools.combinations(words, 2):
        c = certs.get(frozenset((w1, w2)))
        if c is None:
            return 'missing pair', k
        L, H = frac_pairs_to_zomega(c['H'])
        if not hermitian(H):
            return 'H not Hermitian', k
        t = trace(H)
        if not (is_real(t) and t[0] < 0):
            return 'trace not negative', k
        why = check_pair(H, R[w1], R[w2])
        if why:
            return 'pair fails on ' + why, k
    return None, k


def main():
    t0 = time.time()
    out = {}
    rays, bases, keys = build_library()
    out['n_rays'] = len(rays)
    out['n_bases'] = len(bases)
    ok, worst = crosscheck_with_library_sweep(rays, bases)
    out['library_order_matches_library_sweep'] = bool(ok)
    out['library_order_worst_float_dev'] = worst
    # orthonormal-basis sanity (exact): each basis is 3 mutually orthogonal rays
    for B in bases:
        for i, j in itertools.combinations(B, 2):
            assert vdot(rays[i], rays[j]) == ZERO
    print('library', len(rays), 'rays', len(bases), 'bases; order matches library_sweep:', ok, worst, flush=True)

    perms = group(rays, bases, keys)
    plist = list(perms.keys())
    out['group_distinct_basis_perms'] = len(plist)
    out['group_closed'] = check_closure(plist)
    combos, masks, best, n_canon, burn = orbits(plist)
    out['subsets'] = int(len(combos))
    out['orbits_canonical_min'] = int(n_canon)
    out['orbits_burnside'] = str(burn)
    # generators: transposition (0 1), 3-cycle, one phase, conjugation
    ident = (0, 1, 2)
    gens = []
    for (P, a, b, conj) in [((1, 0, 2), 0, 0, False), ((1, 2, 0), 0, 0, False), (ident, 1, 0, False),
                            (ident, 0, 0, True)]:
        g = [bp for bp, spec in perms.items() if spec == (P, a, b, conj)]
        if not g:   # spec may have been recorded under another (equal) action; rebuild
            for bp, spec in perms.items():
                pass
        gens.extend(g)
    # make sure the chosen generators generate the full group
    S = {tuple(range(len(bases)))}
    frontier = list(S)
    while frontier:
        new = []
        for p in frontier:
            for g in gens:
                q = tuple(g[p[i]] for i in range(len(p)))
                if q not in S:
                    S.add(q)
                    new.append(q)
        frontier = new
    out['generators'] = len(gens)
    out['generated_group_order'] = len(S)
    ncomp, lab = components_by_generators(gens, combos, masks)
    out['orbits_connected_components'] = int(ncomp)

    repsj = json.load(open(os.path.join(ROOT, 'attack/povm/survivors/results/e57_seven_reps.json')))
    reps = [tuple(r) for r in repsj['reps']]
    reps_set = set(reps)
    out['reps_listed'] = len(reps)
    out['reps_unique'] = len(reps_set)
    pos = {int(m): i for i, m in enumerate(masks)}
    rep_rows = [pos[int(sum(1 << b for b in r))] for r in reps]
    assert all(len(r) == 7 and len(set(r)) == 7 and list(r) == sorted(r) and 0 <= r[0] and r[-1] < 22 for r in reps)
    out['reps_distinct_canonical'] = len({int(best[i]) for i in rep_rows})
    out['reps_distinct_components'] = len({int(lab[i]) for i in rep_rows})
    out['every_orbit_has_exactly_one_rep'] = (out['reps_distinct_canonical'] == n_canon == len(reps)
                                              and out['reps_distinct_components'] == ncomp == len(reps))
    print('group', len(plist), 'closed', out['group_closed'], 'orbits', n_canon, 'burnside', burn,
          'components', ncomp, 'reps ok', out['every_orbit_has_exactly_one_rep'], '%.1fs' % (time.time() - t0),
          flush=True)

    # (C) dead certificates
    dead_ok, dead_fail = [], []
    for line in open(os.path.join(E2, 'results/dead7_exact.jsonl')):
        if not line.strip():
            continue
        rec = json.loads(line)
        why = check_dead(rec, rays, bases, reps_set)
        (dead_ok if why is None else dead_fail).append((tuple(rec['idx']), why))
    out['dead_records'] = len(dead_ok) + len(dead_fail)
    out['dead_verified'] = len(dead_ok)
    out['dead_failed'] = [[list(i), w] for i, w in dead_fail]
    print('dead verified', len(dead_ok), 'failed', len(dead_fail), '%.1fs' % (time.time() - t0), flush=True)

    # (D) clique certificates
    cl_ok, cl_fail, cl_skip = [], [], []
    for fn in ('results/clique7.jsonl', 'results/clique7_retry.jsonl'):
        for line in open(os.path.join(E2, fn)):
            if not line.strip():
                continue
            rec = json.loads(line)
            if not rec.get('all_pairs_certified'):
                cl_skip.append((fn, tuple(rec['idx']), len(rec['clique_numeric'])))
                continue
            why, k = check_clique(rec, rays, bases, reps_set)
            if why is None and k >= 7:
                cl_ok.append((fn, tuple(rec['idx']), k))
            else:
                cl_fail.append((fn, tuple(rec['idx']), k, why))
        print(fn, 'done', '%.1fs' % (time.time() - t0), flush=True)
    out['clique_verified'] = len(cl_ok)
    out['clique_verified_k_hist'] = {}
    for _, _, k in cl_ok:
        out['clique_verified_k_hist'][k] = out['clique_verified_k_hist'].get(k, 0) + 1
    out['clique_failed'] = [[f, list(i), k, w] for f, i, k, w in cl_fail]
    out['clique_skipped_not_all_certified'] = [[f, list(i), k] for f, i, k in cl_skip]

    # (E) partition of the 644 reps
    D = {i for i, _ in dead_ok}
    C = {i for _, i, _ in cl_ok}
    out['dead_idx_distinct'] = len(D)
    out['clique_idx_distinct'] = len(C)
    out['dead_and_clique_overlap'] = len(D & C)
    out['union_equals_reps'] = (D | C) == reps_set
    out['reps_uncovered'] = [list(r) for r in sorted(reps_set - (D | C))]
    # orbits7.jsonl verdict cross-check
    verd = {}
    for line in open(os.path.join(E2, 'results/orbits7.jsonl')):
        if line.strip():
            r = json.loads(line)
            verd[tuple(r['idx'])] = r['verdict']
    from collections import Counter
    out['orbits7_verdicts'] = dict(Counter(verd.values()))
    out['orbits7_dead_match'] = {i for i, v in verd.items() if v.startswith('dead')} == D
    out['orbits7_clique_match'] = {i for i, v in verd.items() if not v.startswith('dead')} == C
    out['time_s'] = round(time.time() - t0, 1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('reps_uncovered',)}, indent=1), flush=True)
    json.dump(out, open(os.path.join(HERE, 'indep_verify_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
