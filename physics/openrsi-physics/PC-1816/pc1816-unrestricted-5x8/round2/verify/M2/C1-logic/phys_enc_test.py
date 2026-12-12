#!/usr/bin/env python3
"""Physical-vector completeness test of the coincident-ray CNF (verifier for M2/C1; written independently).

For random STRUCTURED physical configurations (K diagonal PD, possibly degenerate; each Alice setting a
K-orthonormal basis built from eigenvectors, copied rays, duplicated settings, common perpendiculars of
existing rays), compute from the vectors:
  E = Hermitian orthogonal cross-setting pairs, C = coincident cross-setting pairs,
  credited same-setting orthogonality (q ⊥ n and q or n coincides with a ray of another setting).
Pick random physically valid T1/T2/T3 groups, compute directly from the vectors which words each group
excludes under the model's crediting rule (anchor outcome a^: zero with n iff a ⊥ n, credited if cross-
setting or same-setting credited; T1 perps: zero with n iff n ~ u; T2 perp: n ~ u or n ~ v), and require
the CNF of cmodel.build (no cardinality, word selectors) with e, c, group variables FIXED to the physical
values to be SAT when exactly those words are required.  UNSAT would mean the CNF over-constrains a
physical configuration (a completeness failure that could invalidate the UNSAT claim).
usage: phys_enc_test.py SAMPLES SEED OUT_JSON [test|control_overcredit|control_extra_word]
(the two controls must produce failures: they show the test is sensitive)
"""
import itertools
import json
import os
import random
import sys
import time

import numpy as np

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, TR)
import cmodel as M  # noqa: E402

P = 4
MODE = 'test'


def cross_conj(a, b):
    return np.conj(np.cross(a, b))      # Hermitian-orthogonal to a and b


def complete(K, v1, rng, v2=None):
    """K-orthonormal (up to scale) basis starting with v1 (and v2 if given)."""
    if v2 is None:
        w = rng.normal(size=3) + 1j * rng.normal(size=3)
        v2 = w - (v1.conj() @ K @ w) / (v1.conj() @ K @ v1) * v1
    v3 = np.linalg.solve(K, cross_conj(v1, v2))
    return [v1, v2, v3]


def make_config(rng, pyr):
    lam_choice = pyr.choice([(1, 2, 3), (1, 1, 2), (1, 1, 1), (1, 2, 2), (1, 1.7, 2.9)])
    K = np.diag(np.array(lam_choice, dtype=float))
    eig = [np.eye(3)[k].astype(complex) for k in range(3)]
    settings = []
    for x in range(P):
        rays = [v for s in settings for v in s]
        kinds = ['eig', 'eigvec', 'random'] + (['copy', 'dup', 'perp', 'perp2', 'copyperp'] if settings else [])
        kd = pyr.choice(kinds)
        if kd == 'eig':
            B = [eig[k] * np.exp(1j * rng.uniform(0, 6.3)) for k in pyr.sample(range(3), 3)]
            if lam_choice[0] == lam_choice[1] and pyr.random() < 0.5:     # rotate inside a degenerate eigenspace
                th = rng.uniform(0, 3.1)
                B = [np.cos(th) * eig[0] + np.sin(th) * eig[1], -np.sin(th) * eig[0] + np.cos(th) * eig[1], eig[2]]
        elif kd == 'eigvec':
            B = complete(K, eig[pyr.randrange(3)], rng)
        elif kd == 'random':
            B = complete(K, rng.normal(size=3) + 1j * rng.normal(size=3), rng)
        elif kd == 'copy':
            B = complete(K, pyr.choice(rays) * np.exp(1j * rng.uniform(0, 6.3)), rng)
        elif kd == 'dup':
            s = pyr.choice(settings)
            B = [s[k] * np.exp(1j * rng.uniform(0, 6.3)) for k in pyr.sample(range(3), 3)]
        elif kd == 'perp':
            a, b = pyr.sample(rays, 2)
            v1 = cross_conj(a, b)
            if np.linalg.norm(v1) < 1e-9:
                v1 = rng.normal(size=3) + 1j * rng.normal(size=3)
            B = complete(K, v1, rng)
        elif kd == 'perp2':
            a, b = pyr.sample(rays, 2)
            v1 = cross_conj(a, b)
            if np.linalg.norm(v1) < 1e-9:
                v1 = pyr.choice(rays)
            c = pyr.choice(rays)
            v2 = cross_conj(K @ v1, c)
            if np.linalg.norm(v2) < 1e-9:
                B = complete(K, v1, rng)
            else:
                B = complete(K, v1, rng, v2)
        else:  # copyperp: copy a ray r and choose v2 K-orthogonal to r and Hermitian-orthogonal to another ray
            r = pyr.choice(rays)
            c = pyr.choice(rays)
            v2 = cross_conj(K @ r, c)
            if np.linalg.norm(v2) < 1e-9:
                B = complete(K, r, rng)
            else:
                B = complete(K, r, rng, v2)
        B = [v / np.linalg.norm(v) for v in B]
        pyr.shuffle(B)
        settings.append(B)
    return K, settings


def check_basis(K, settings):
    for B in settings:
        for i, j in itertools.combinations(range(3), 2):
            assert abs(B[i].conj() @ K @ B[j]) < 1e-9


def main():
    global MODE
    nsamp, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    MODE = sys.argv[4] if len(sys.argv) > 4 else 'test'
    rng = np.random.default_rng(seed)
    pyr = random.Random(seed)
    from pysat.solvers import Solver
    clauses, pool, info = M.build(P, 1, coinc=True, card=False, word_selectors=True)
    V = M.verts(P)
    cross = info['cross']
    evar = {p: pool.id(('e',) + p) for p in cross}
    cvar = {p: pool.id(('c',) + p) for p in cross}
    gvar = {}
    for u, g in info['g1'].items():
        gvar[(u,)] = g
    for k, g in info['g2'].items():
        gvar[tuple(k)] = g
    for k, g in info['g3'].items():
        gvar[tuple(k)] = g
    words = list(itertools.product(range(3), repeat=P))
    req = {t: pool.id(('req', t)) for t in words}
    sv = Solver(name='cadical195', bootstrap_with=clauses)
    st = {'samples': 0, 'ok': 0, 'fail': 0, 'E_total': 0, 'C_total': 0, 'credited_same_total': 0,
          'groups_total': 0, 'T3_same_setting_groups': 0, 'groups_on_coincident_vertex': 0,
          'words_required_total': 0, 'all_words_required_samples': 0, 'fail_examples': []}
    t0 = time.time()
    while st['samples'] < nsamp:
        K, S = make_config(rng, pyr)
        check_basis(K, S)
        X = {(x, i): S[x][i] for x in range(P) for i in range(3)}

        def ip(u, v):
            return abs(X[u].conj() @ X[v])
        orth = {frozenset((u, v)): ip(u, v) < 1e-9 for u, v in itertools.combinations(V, 2)}
        coin = {frozenset((u, v)): (u[0] != v[0] and ip(u, v) > 1 - 1e-9) for u, v in itertools.combinations(V, 2)}

        def same_ray(u, v):
            return u == v or coin[frozenset((u, v))]

        def has_partner_elsewhere(q):
            return any(coin[frozenset((q, r))] for r in V if r[0] != q[0])

        def credited(u, v):
            """credited Hermitian orthogonality of steered rays u, v (u != v)"""
            if not orth[frozenset((u, v))]:
                return False
            if u[0] != v[0]:
                return True
            if MODE == 'control_overcredit':      # negative control: credit every same-setting orthogonality
                return True
            return has_partner_elsewhere(u) or has_partner_elsewhere(v)
        _cr = {(u, v): credited(u, v) for u in V for v in V if u != v}
        _sr = {(u, v): same_ray(u, v) for u in V for v in V}
        credited = lambda u, v: _cr[(u, v)]          # noqa: E731  (cached)
        same_ray = lambda u, v: _sr[(u, v)]          # noqa: E731
        E = [p for p in cross if orth[frozenset(p)]]
        C = [p for p in cross if coin[frozenset(p)]]
        st['E_total'] += len(E)
        st['C_total'] += len(C)
        st['credited_same_total'] += sum(1 for u, v in itertools.combinations(V, 2)
                                         if u[0] == v[0] and credited(u, v))
        cand = [(u,) for u in V] + [p for p in cross if orth[frozenset(p)]]
        cand += [T for T in itertools.combinations(V, 3) if all(credited(a, b) for a, b in itertools.combinations(T, 2))]
        k = pyr.randint(1, min(12, len(cand)))
        chosen = pyr.sample(cand, k)
        # prefer groups with structure: add all T3 sometimes
        if pyr.random() < 0.3:
            chosen = list(set(chosen) | {g for g in cand if len(g) == 3})

        def outcomes(g):
            if len(g) == 1:
                u = g[0]
                return [lambda n, u=u: credited(u, n) if n != u else False,
                        lambda n, u=u: same_ray(n, u), lambda n, u=u: same_ray(n, u)]
            if len(g) == 2:
                u, v = g
                return [lambda n, u=u: credited(u, n) if n != u else False,
                        lambda n, v=v: credited(v, n) if n != v else False,
                        lambda n, u=u, v=v: same_ray(n, u) or same_ray(n, v)]
            return [lambda n, a=a: credited(a, n) if n != a else False for a in g]

        covered = []
        for t in words:
            w = [(x, t[x]) for x in range(P)]
            if any(all(any(f(n) for n in w) for f in outcomes(g)) for g in chosen):
                covered.append(t)
        st['groups_total'] += len(chosen)
        st['T3_same_setting_groups'] += sum(1 for g in chosen if len(g) == 3 and len({v[0] for v in g}) < 3)
        st['groups_on_coincident_vertex'] += sum(1 for g in chosen if any(has_partner_elsewhere(v) for v in g))
        st['words_required_total'] += len(covered)
        if len(covered) == len(words):
            st['all_words_required_samples'] += 1
        Es, Cs, ch = set(E), set(C), set(chosen)
        assum = [evar[p] if p in Es else -evar[p] for p in cross]
        assum += [cvar[p] if p in Cs else -cvar[p] for p in cross]
        assum += [gvar[g] if g in ch else -gvar[g] for g in gvar]
        assum += [req[t] for t in covered]
        if MODE == 'control_extra_word':          # negative control: also require one physically uncovered word
            unc = [t for t in words if t not in set(covered)]
            if not unc:
                continue
            assum += [req[pyr.choice(unc)]]
        r = sv.solve(assumptions=assum)
        st['samples'] += 1
        if r:
            st['ok'] += 1
        else:
            # diagnose: rules alone?
            r2 = sv.solve(assumptions=assum[:2 * len(cross)])
            st['fail'] += 1
            if len(st['fail_examples']) < 5:
                st['fail_examples'].append({'E': E, 'C': C, 'groups': chosen, 'ncovered': len(covered),
                                            'rules_and_config_alone_sat': bool(r2)})
    st['seconds'] = round(time.time() - t0, 1)
    print(json.dumps({k: v for k, v in st.items() if k != 'fail_examples'}))
    if st['fail_examples']:
        print('FAIL', json.dumps(st['fail_examples'][0], default=str)[:3000])
    json.dump(st, open(out, 'w'), default=str, indent=1)


if __name__ == '__main__':
    main()
