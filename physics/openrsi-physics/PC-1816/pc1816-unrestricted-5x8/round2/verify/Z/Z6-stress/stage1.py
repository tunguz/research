#!/usr/bin/env python3
"""Z6 stress check, stage 1 (independent code, exact Q(omega) arithmetic).

 1. Rebuild every Z6c configuration exactly from the 25 Eisenstein seeds
    (own subgroup enumeration), compare with cfg_eis.json and the queue files.
 2. Distinct bases m (exact).
 3. Exact invariants under unitaries + antiunitaries (pair overlaps, per-ray
    profiles, conj-symmetrised Bargmann triple products), grouped per track class.
 4. Exact monomial(+conj) maps rep -> member for every member of every track class
    (own search, exact phases in Q(omega)).
Writes stage1.json in this folder.  Reads only.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qex as Q  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
PC = os.path.join(ROOT, 'round2', 'phasecopy')

STD = [tuple(Q.ONE if i == k else Q.ZERO for i in range(3)) for k in range(3)]


def seed_rays(s):
    M = np.array([[complex(*z) for z in row] for row in s['matrix']])
    return [Q.ray_from_complex(M[:, j]) for j in range(3)]


def subgroups6():
    seen = set()
    out = []
    n = 6
    for a in range(n):
        for b in range(n):
            el = frozenset(((k * a) % n, (k * b) % n) for k in range(n))
            if len(el) < 3 or el in seen:
                continue
            seen.add(el)
            out.append(('Z6c_%d%d_o%d' % (a, b, len(el)), sorted(el)))
    return out


def build(seed_cols, elems):
    bases = [frozenset(STD)]
    for e1, e2 in elems:
        d = (Q.ONE, Q.zpow(e1), Q.zpow(e2))
        bases.append(frozenset(Q.canon_ray(Q.apply_diag(d, c)) for c in seed_cols))
    return bases


def distinct(bases):
    out = []
    for B in bases:
        if B not in out:
            out.append(B)
    return out


def from_spec(spec):
    al = []
    for B in spec:
        al.append(frozenset(Q.ray_from_complex(np.array([complex(*z) for z in v])) for v in B))
    return al


# ------------------------------------------------------------- invariants
def incidences(bases):
    return [(i, r) for i, B in enumerate(bases) for r in sorted(B)]


def invariants(bases):
    inc = incidences(bases)
    n = len(inc)
    Nm = [[None] * n for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            v = Q.N(inc[x][1], inc[y][1])
            Nm[x][y] = Nm[y][x] = v
    pairs = sorted(Nm[x][y] for x in range(n) for y in range(x + 1, n) if inc[x][0] != inc[y][0])
    # per-ray profile: for each other basis, sorted triple of overlaps
    prof = []
    for x in range(n):
        p = []
        for j in range(len(bases)):
            if j == inc[x][0]:
                continue
            p.append(tuple(sorted(Nm[x][y] for y in range(n) if inc[y][0] == j)))
        prof.append(tuple(sorted(p)))
    # per-basis profile
    bprof = []
    for i in range(len(bases)):
        bprof.append(tuple(sorted(prof[x] for x in range(n) if inc[x][0] == i)))
    bprof = tuple(sorted(bprof))
    # Bargmann triples over incidences from three distinct bases (conj-symmetric)
    trip = []
    for x, y, z in itertools.combinations(range(n), 3):
        if len({inc[x][0], inc[y][0], inc[z][0]}) < 3:
            continue
        b = Q.bargmann(inc[x][1], inc[y][1], inc[z][1])
        # re, |im| encoded: Re = a - b/2, Im ~ b*sqrt3/2 -> use (a - b/2, |b|)
        trip.append((b[0] - b[1] / 2, abs(b[1])))
    trip = tuple(sorted(trip))
    return {'m': len(bases), 'pairs': tuple(pairs), 'bprof': bprof, 'trip': trip}


def inv_key(inv, level):
    if level == 0:
        return (inv['m'], inv['pairs'])
    if level == 1:
        return (inv['m'], inv['pairs'], inv['bprof'])
    return (inv['m'], inv['pairs'], inv['bprof'], inv['trip'])


# ------------------------------------------------------------- monomial search (exact)
PERMS = list(itertools.permutations(range(3)))


def modpat(r):
    n = Q.nrm2(r)
    return tuple(Q.norm(c) / n for c in r)


def apply_perm_conj(r, P, c):
    v = tuple(r[P.index(i)] for i in range(3))  # (P r)_i = r_{P^{-1}(i)}: coordinate P[k] gets r[k]
    if c:
        v = tuple(Q.conj(x) for x in v)
    return v


def find_monomial_exact(A, B):
    """A, B: lists of frozensets of canonical rays.  Search P, conj, exact D with
    D P conj^c (A) = B as sets of bases.  Returns (P, c, D) or None."""
    if len(A) != len(B):
        return None
    Bset = set(B)
    RB = sorted({r for X in B for r in X})
    for c in (False, True):
        for P in PERMS:
            A2 = [frozenset(Q.canon_ray(apply_perm_conj(r, P, c)) for r in X) for X in A]
            RA = sorted({r for X in A2 for r in X})
            # anchors: rays whose supports connect coordinates
            sup = [frozenset(i for i in range(3) if not Q.is0(r[i])) for r in RA]
            anchors = []
            full = [k for k, s in enumerate(sup) if len(s) == 3]
            if full:
                anchors = [full[0]]
            else:
                got = []
                for k, s in enumerate(sup):
                    if len(s) == 2 and s not in got:
                        anchors.append(k)
                        got.append(s)
                        if len(got) == 2:
                            break

            def rec(ai, ratios):
                # ratios: dict coordinate -> D_coord relative to a base coordinate (connected comps)
                if ai == len(anchors):
                    D = [None, None, None]
                    # resolve components: ratios maps (i,j)->D_j/D_i
                    D[0] = Q.ONE
                    changed = True
                    while changed:
                        changed = False
                        for (i, j), v in ratios.items():
                            if D[i] is not None and D[j] is None:
                                D[j] = Q.mul(D[i], v); changed = True
                            elif D[j] is not None and D[i] is None:
                                D[i] = Q.div(D[j], v); changed = True
                        if not changed and any(x is None for x in D):
                            D[[k for k in range(3) if D[k] is None][0]] = Q.ONE
                            changed = True
                    for (i, j), v in ratios.items():
                        if Q.mul(D[i], v) != D[j]:
                            return None
                    D = tuple(D)
                    A3 = set(frozenset(Q.canon_ray(Q.apply_diag(D, r)) for r in X) for X in A2)
                    if A3 == Bset:
                        return D
                    return None
                r = RA[anchors[ai]]
                pr = modpat(r)
                s = [i for i in range(3) if not Q.is0(r[i])]
                for w in RB:
                    if modpat(w) != pr:
                        continue
                    rat = dict(ratios)
                    ok = True
                    i0 = s[0]
                    for j in s[1:]:
                        v = Q.div(Q.mul(w[j], r[i0]), Q.mul(r[j], w[i0]))
                        if Q.norm(v) != 1:
                            ok = False
                            break
                        if (i0, j) in rat and rat[(i0, j)] != v:
                            ok = False
                            break
                        rat[(i0, j)] = v
                    if not ok:
                        continue
                    res = rec(ai + 1, rat)
                    if res is not None:
                        return res
                return None

            D = rec(0, {})
            if D is not None:
                return (list(P), c, D)
    return None


def main():
    t0 = time.time()
    seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json')))
    cols = [seed_rays(s) for s in seeds]
    # check the seed columns are orthogonal (exact)
    for si, C in enumerate(cols):
        for a, b in itertools.combinations(C, 2):
            assert Q.is0(Q.inner(a, b)), si
    subs = subgroups6()
    print('subgroups (order>=3):', len(subs), [s[0] for s in subs], flush=True)
    mine = {}
    for si, s in enumerate(seeds):
        tag = '%s%d_%d' % (s['family'], s['k'], si)
        for nm, el in subs:
            mine[tag + ':' + nm] = {'seed': si, 'elems': el, 'bases_all': build(cols[si], el)}
    cfg = json.load(open(os.path.join(FAM, 'data', 'cfg_eis.json')))
    stored = {c['name']: c for c in cfg if ':Z6c_' in c['name']}
    print('mine', len(mine), 'stored Z6c', len(stored), 'name sets equal', set(mine) == set(stored), flush=True)
    # compare stored floats with exact rebuild (as lists of bases incl. duplicates order)
    mism = []
    for nm, c in stored.items():
        al = from_spec(c['alice'])
        if al != mine[nm]['bases_all']:
            if set(al) != set(mine[nm]['bases_all']):
                mism.append(nm)
    print('float/exact mismatches:', len(mism), flush=True)
    # queue copies
    qinfo = {}
    for qf in ('cfg_queue1.json', 'cfg_queue2.json'):
        q = [c for c in json.load(open(os.path.join(FAM, 'data', qf))) if ':Z6c_' in c['name']]
        diff = [c['name'] for c in q if c['name'] not in stored or c['alice'] != stored[c['name']]['alice']]
        qinfo[qf] = {'n_z6c': len(q), 'not_identical': diff}
    print('queue', qinfo, flush=True)
    # distinct bases and invariants
    for nm, r in mine.items():
        r['al'] = distinct(r['bases_all'])
        r['m'] = len(r['al'])
    print('m histogram', sorted(__import__('collections').Counter(r['m'] for r in mine.values()).items()), flush=True)
    for nm, r in mine.items():
        r['inv'] = invariants(r['al'])
    print('invariants done %.1fs' % (time.time() - t0), flush=True)
    # track classes
    cls = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    allmem = [m for c in cls for m in c['members']]
    print('track classes', len(cls), 'members', len(allmem), 'distinct', len(set(allmem)), 'cover all', set(allmem) == set(mine), flush=True)
    # (a) members equivalent to rep: exact monomial maps (own search)
    fails = []
    nmaps = 0
    for c in cls:
        rep = mine[c['rep']]['al']
        for mname in c['members']:
            mp = find_monomial_exact(rep, mine[mname]['al'])
            nmaps += 1
            if mp is None:
                fails.append((c['class'], mname))
    print('exact monomial maps rep->member: %d checked, %d failures %s  %.1fs' % (nmaps, len(fails), fails[:5], time.time() - t0), flush=True)
    # (b) class reps pairwise separated by exact invariants?
    sep = {}
    for level in (0, 1, 2):
        keys = {}
        for c in cls:
            keys.setdefault(inv_key(mine[c['rep']]['inv'], level), []).append(c['class'])
        ties = [v for v in keys.values() if len(v) > 1]
        sep[level] = {'n_keys': len(keys), 'tied_groups': ties}
        print('level', level, 'distinct invariant keys among reps', len(keys), 'tied groups', ties[:20], flush=True)
    # (c) are members of one class invariant-equal (sanity) ?
    bad_inv = []
    for c in cls:
        k0 = inv_key(mine[c['rep']]['inv'], 2)
        for mname in c['members']:
            if inv_key(mine[mname]['inv'], 2) != k0:
                bad_inv.append((c['class'], mname))
    print('members with invariant != rep:', len(bad_inv), flush=True)
    # (d) m of new classes
    newc = [c for c in cls if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    oldc = [c for c in cls if c not in newc]
    print('new classes', len(newc), 'members', sum(len(c['members']) for c in newc),
          'm values (exact)', sorted({mine[c['rep']]['m'] for c in newc}),
          '| old classes', len(oldc), 'members', sum(len(c['members']) for c in oldc), flush=True)
    m_track_vs_mine = [(c['class'], c['m'], mine[c['rep']]['m']) for c in cls if c['m'] != mine[c['rep']]['m']]
    out = {
        'n_mine': len(mine), 'name_sets_equal': set(mine) == set(stored), 'float_exact_mismatch': mism,
        'queue': qinfo, 'm_hist': dict(__import__('collections').Counter(r['m'] for r in mine.values())),
        'track_classes': len(cls), 'members_cover_all': set(allmem) == set(mine) and len(allmem) == len(set(allmem)),
        'exact_monomial_maps_checked': nmaps, 'exact_monomial_map_failures': fails,
        'invariant_separation': {str(k): v for k, v in sep.items()},
        'members_with_inv_mismatch': bad_inv,
        'n_new': len(newc), 'n_new_members': sum(len(c['members']) for c in newc),
        'new_m_values': sorted({mine[c['rep']]['m'] for c in newc}),
        'n_old': len(oldc), 'n_old_members': sum(len(c['members']) for c in oldc),
        'm_track_vs_mine_mismatch': m_track_vs_mine,
        'time_s': time.time() - t0,
    }
    json.dump(out, open(os.path.join(HERE, 'stage1.json'), 'w'), indent=1, default=str)
    # cache exact configs (as complex) for stage 2
    cache = {nm: [[[[Q.to_c(x).real, Q.to_c(x).imag] for x in r] for r in sorted(B)] for B in r_['al']] for nm, r_ in mine.items()}
    json.dump(cache, open(os.path.join(HERE, 'z6c_exact_rays_complex.json'), 'w'))
    import pickle
    pickle.dump({nm: {'al': [sorted(B) for B in r_['al']], 'm': r_['m']} for nm, r_ in mine.items()},
                open(os.path.join(HERE, 'z6c_exact.pkl'), 'wb'))
    print('done %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
