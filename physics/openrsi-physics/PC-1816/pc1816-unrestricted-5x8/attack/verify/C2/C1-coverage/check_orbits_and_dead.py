#!/usr/bin/env python3
"""Adversarial check of claim C1 (track C2), part 1 (independent code):
 (a) E57 library: 57 rays, 22 orthonormal bases, rebuilt with exact Z[w]
     coordinates (w = exp(2 pi i/3)) and matched to library_sweep's indexing;
 (b) symmetry group: monomial matrices with sixth-root phases, coordinate
     permutations and complex conjugation, built here from scratch on exact
     coordinates; union-find over all C(22,6) = 74,613 six-subsets; check the
     orbit count and that each orbit contains exactly one of the 331 listed
     representatives;
 (c) partition of the 331 representatives by the evidence files
     (cg_e57_six.jsonl, hard_e57_six.jsonl, unresolved file);
 (d) EXACT re-verification (own Q(w) arithmetic) of the dead-word
     certificates in exact_dead_words.json for the dead orbits: the word's
     rays are recomputed from the library, H is Hermitian, tr H < 0 and the
     2x2 compression of H onto a^perp is PSD for every ray a of the word.
Writes check_orbits_and_dead.json next to this script."""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))
SEARCH = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'search'))
sys.path.insert(0, SEARCH)
import library_sweep as LS  # noqa: E402  (only used for the index correspondence)

# ---------------- exact Q(w) arithmetic, pairs (p, q) = p + q w, w^2 = -1 - w
def qadd(x, y): return (x[0] + y[0], x[1] + y[1])
def qsub(x, y): return (x[0] - y[0], x[1] - y[1])
def qmul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def qconj(x): return (x[0] - x[1], -x[1])
Z = (0, 0)
ONE = (1, 0)
# sixth roots of unity: zeta^k, zeta = -w^2 = 1 + w
UNITS = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
WC = np.exp(2j * np.pi / 3)


def to_c(x):
    return complex(float(x[0])) + complex(float(x[1])) * WC


def ip(a, b):
    """Hermitian inner product <a, b> = sum conj(a_i) b_i (exact)."""
    s = Z
    for x, y in zip(a, b):
        s = qadd(s, qmul(qconj(x), y))
    return s


# ---------------- (a) library
def build_rays():
    vals = [Z] + UNITS
    rays = []
    keys = set()
    for v in itertools.product(vals, repeat=3):
        if all(t == Z for t in v):
            continue
        k = next(i for i in range(3) if v[i] != Z)
        # normalise: first nonzero entry -> 1 (multiply by its inverse = conj for units)
        inv = qconj(v[k])
        vn = tuple(qmul(inv, t) for t in v)
        if vn not in keys:
            keys.add(vn)
            rays.append(vn)
    return rays


def build_bases(rays):
    n = len(rays)
    orth = [[ip(rays[i], rays[j]) == Z for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    out.append((i, j, k))
    return out


def same_ray_num(u, v):
    u = np.asarray(u, complex); v = np.asarray(v, complex)
    u = u / np.linalg.norm(u); v = v / np.linalg.norm(v)
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9


# ---------------- (b) group on exact coordinates
def group_ray_perms(rays):
    index = {r: i for i, r in enumerate(rays)}

    def norm(v):
        k = next(i for i in range(3) if v[i] != Z)
        inv = qconj(v[k])
        return tuple(qmul(inv, t) for t in v)
    perms = set()
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                for cj in (False, True):
                    D = [ONE, UNITS[a], UNITS[b]]
                    rp = []
                    for r in rays:
                        w = tuple(qconj(t) for t in r) if cj else r
                        g = tuple(qmul(D[i], w[P[i]]) for i in range(3))
                        rp.append(index[norm(g)])
                    perms.add(tuple(rp))
    return sorted(perms)


def main():
    out = {}
    rays = build_rays()
    bases = build_bases(rays)
    out['rays'] = len(rays)
    out['bases'] = len(bases)
    # correspondence with library_sweep indexing
    LS.init('e57')
    assert len(LS.RAYS) == len(rays) == 57 and len(LS.BASES) == len(bases) == 22
    r2me = {}
    for i, v in enumerate(LS.RAYS):
        m = [j for j, r in enumerate(rays) if same_ray_num(v, [to_c(t) for t in r])]
        assert len(m) == 1
        r2me[i] = m[0]
    myb = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    ls2me = [myb[tuple(sorted(r2me[i] for i in B))] for B in LS.BASES]
    assert sorted(ls2me) == list(range(22))
    me2ls = {m: l for l, m in enumerate(ls2me)}
    # group
    rperms = group_ray_perms(rays)
    # check every group element preserves orthogonality (exact) -> it is a symmetry
    for rp in rperms:
        for (i, j, k) in bases:
            assert tuple(sorted((rp[i], rp[j], rp[k]))) in myb
    bperms = set()
    for rp in rperms:
        bp = tuple(me2ls[myb[tuple(sorted(rp[i] for i in bases[ls2me[l]]))]] for l in range(22))
        bperms.add(bp)
    bperms = np.array(sorted(bperms), dtype=np.int64)
    out['ray_maps'] = len(rperms)
    out['basis_perms'] = len(bperms)
    # union-find orbits over 6-subsets (LS indexing)
    combos = list(itertools.combinations(range(22), 6))
    cid = {c: n for n, c in enumerate(combos)}
    parent = list(range(len(combos)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for n, c in enumerate(combos):
        imgs = np.sort(bperms[:, list(c)], axis=1)
        for row in imgs:
            m = cid[tuple(int(t) for t in row)]
            a, b = find(n), find(m)
            if a != b:
                parent[a] = b
    roots = {}
    for n in range(len(combos)):
        roots.setdefault(find(n), []).append(n)
    out['subsets'] = len(combos)
    out['orbits_union_find'] = len(roots)
    sizes = sorted(len(v) for v in roots.values())
    out['orbit_size_sum'] = sum(sizes)
    reps = [tuple(r) for r in json.load(open(os.path.join(SURV, 'results', 'e57_six_reps.json')))['reps']]
    out['listed_reps'] = len(reps)
    rep_root = [find(cid[r]) for r in reps]
    out['reps_distinct_orbits'] = len(set(rep_root))
    out['every_orbit_has_a_rep'] = set(rep_root) == set(roots)
    # (c) partition by the evidence files
    cg = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'cg_e57_six.jsonl'))]
    hard = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'hard_e57_six.jsonl'))]
    unres = json.load(open(os.path.join(SURV, 'results', 'unresolved_e57_10-11-12-14-16-19.json')))
    lb_ok = {tuple(r['idx']): r['lb'] for r in cg if r.get('err') is None and r['lb'] > 7 + 1e-6}
    dead_num = {tuple(h['idx']): h['unexcludable_words'] for h in hard if h.get('unexcludable_words')}
    un = {tuple(unres['idx'])}
    covered = set(lb_ok) | set(dead_num) | un
    out['partition'] = {'lb_gt_7': len(lb_ok), 'lb_ge_9': sum(1 for v in lb_ok.values() if v >= 9 - 1e-9),
                        'min_lb': min(lb_ok.values()), 'dead_numerical': len(dead_num), 'unresolved': len(un),
                        'overlap_lb_dead': len(set(lb_ok) & set(dead_num)),
                        'covered': len(covered), 'reps_not_covered': [list(r) for r in reps if r not in covered],
                        'covered_not_reps': [list(r) for r in covered if r not in set(reps)]}
    # (d) exact dead-word certificates
    certs = json.load(open(os.path.join(SURV, 'results', 'exact_dead_words.json')))
    cmap = {tuple(c['idx']): c for c in certs}
    res = {}
    for idx in sorted(dead_num):
        c = cmap.get(idx)
        if c is None or c.get('certified_word') is None:
            res[str(list(idx))] = 'NO CERTIFICATE'
            continue
        cw = c['certified_word']
        word = cw['word']
        # rays of this word recomputed from the library (LS order of bases and rays)
        myrays = [rays[r2me[LS.BASES[b][word[x]]]] for x, b in enumerate(idx)]
        given = [tuple((Fr(p), Fr(q)) for p, q in r) for r in cw['rays']]
        match = all(same_ray_num([to_c(t) for t in a], [to_c(t) for t in b]) for a, b in zip(myrays, given))
        H = [[(Fr(e[0]), Fr(e[1])) for e in row] for row in cw['certificate']['H']]
        herm = all(H[i][j] == qconj(H[j][i]) for i in range(3) for j in range(3))
        tr = qadd(qadd(H[0][0], H[1][1]), H[2][2])
        ok_tr = tr[1] == 0 and tr[0] < 0
        psd_all = True
        for a in set(myrays):
            a = tuple((Fr(p), Fr(q)) for p, q in a)
            # two independent vectors orthogonal to a: conj(a x e_k)
            cands = []
            for k in range(3):
                e = [Z, Z, Z]; e[k] = ONE
                cr = (qsub(qmul(a[1], e[2]), qmul(a[2], e[1])),
                      qsub(qmul(a[2], e[0]), qmul(a[0], e[2])),
                      qsub(qmul(a[0], e[1]), qmul(a[1], e[0])))
                v = tuple(qconj(t) for t in cr)
                if any(t != (0, 0) for t in v):
                    assert ip(a, v) == (0, 0)
                    cands.append(v)
            U = None
            for u1, u2 in itertools.combinations(cands, 2):
                # independent iff cross product nonzero
                cr = (qsub(qmul(u1[1], u2[2]), qmul(u1[2], u2[1])),
                      qsub(qmul(u1[2], u2[0]), qmul(u1[0], u2[2])),
                      qsub(qmul(u1[0], u2[1]), qmul(u1[1], u2[0])))
                if any(t != (0, 0) for t in cr):
                    U = (u1, u2); break
            assert U is not None

            def form(x, y):  # x^dag H y
                s = (Fr(0), Fr(0))
                for i in range(3):
                    for j in range(3):
                        s = qadd(s, qmul(qmul(qconj(x[i]), H[i][j]), y[j]))
                return s
            m11, m22, m12 = form(U[0], U[0]), form(U[1], U[1]), form(U[0], U[1])
            assert m11[1] == 0 and m22[1] == 0
            n12 = qmul(m12, qconj(m12))
            assert n12[1] == 0
            det = m11[0] * m22[0] - n12[0]
            if not (m11[0] >= 0 and m22[0] >= 0 and det >= 0):
                psd_all = False
        res[str(list(idx))] = {'rays_match_library': match, 'hermitian': herm, 'trace': str(tr[0]),
                               'trace_negative': ok_tr, 'psd_on_all_planes': psd_all,
                               'VALID': bool(match and herm and ok_tr and psd_all)}
    out['dead_certificates'] = res
    out['dead_certified_exactly'] = sum(1 for v in res.values() if isinstance(v, dict) and v['VALID'])
    json.dump(out, open(os.path.join(HERE, 'check_orbits_and_dead.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'dead_certificates'}, indent=1))
    print('dead certs valid', out['dead_certified_exactly'], 'of', len(res))


if __name__ == '__main__':
    main()
