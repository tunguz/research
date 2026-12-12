#!/usr/bin/env python3
"""Controls for pairdist.py (verifier C5-stress).
 1. word/ray indexing agrees with the track's Config (read-only import of its lib)
 2. positive controls at G = I/3: greedy pairwise-incompatible sets (my pair test)
    must not exceed the known covers: Cabello orbit (9) and the seven-basis
    all-six configuration (7)
 3. negative controls for the exact checker: random Hermitian Z must be rejected;
    pairs with dist ~ 0 must not certify
 4. borderline pairs flagged by pairdist: primal decomposition residual
    (is G really in K(w,s)?) and the track's own Cone.feasible verdict
Writes controls.json.
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairdist as PD  # noqa: E402

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'


def pair_dist(bases, words, G3, i, j, Gq=None, exact=False):
    lines_q, shared_q = PD.pair_structure(words[i], words[j], bases)
    lines_c = []
    for p in lines_q:
        c = np.array([PD.to_complex(e) for e in p])
        lines_c.append(c / np.linalg.norm(c))
    planes_U = []
    for a in shared_q:
        c = np.array([PD.to_complex(e) for e in a])
        c = c / np.linalg.norm(c)
        _, _, vh = np.linalg.svd(c.conj()[None, :])
        planes_U.append(np.array([vh[1].conj(), vh[2].conj()]).T)
    val, z, st = PD.solve_pair(G3, lines_c, planes_U)
    out = {'dist': -val, 'status': st}
    if exact:
        ok, info = PD.exact_check(z, max(-val, 0) / 6.0, lines_q, shared_q, Gq)
        out['exact_ok'] = ok
    return out, lines_c, planes_U, z


def primal_residual(G3, lines_c, planes_U):
    import cvxpy as cp
    c = cp.Variable(len(lines_c), nonneg=True) if lines_c else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes_U]
    expr = 0
    if lines_c:
        expr = expr + sum(c[k] * np.outer(p, p.conj()) for k, p in enumerate(lines_c))
    for X, U in zip(Xs, planes_U):
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G3, 'fro')), [X >> 0 for X in Xs])
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value), prob.status


def exact_G(Glist):
    from fractions import Fraction
    Gq = [[None] * 3 for _ in range(3)]
    for j in range(3):
        for k in range(3):
            gr = (Fraction(Glist[j][k][0]) + Fraction(Glist[k][j][0])) / 2
            gi = (Fraction(Glist[j][k][1]) - Fraction(Glist[k][j][1])) / 2
            Gq[j][k] = (gr, gi)
    return Gq


def greedy_clique(bases, words, G3, tries, seed, tmax):
    rng = np.random.default_rng(seed)
    nb = len(words)
    best = []
    cache = {}
    t0 = time.time()
    for t in range(tries):
        S = []
        for w in rng.permutation(nb):
            w = int(w)
            ok = True
            for s in S:
                key = (min(w, s), max(w, s))
                if key not in cache:
                    o, _, _, _ = pair_dist(bases, words, G3, w, s)
                    cache[key] = o['dist'] > 1e-7 and (o['status'].startswith('Solved') or o['status'].startswith('AlmostSolved'))
                if not cache[key]:
                    ok = False
                    break
            if ok:
                S.append(w)
        if len(S) > len(best):
            best = S
        if time.time() - t0 > tmax:
            break
    return best, t + 1, len(cache)


def main():
    res = {}
    specs = PD.load_specs()
    # 1. indexing agreement with the track's Config
    sys.path.insert(0, os.path.join(TRACK, 'lib'))
    import fam_common as FC
    import run_eval as RE
    agree = {}
    for nm in ['mubF6_s6:000|001|002|004|010|011', 'mubF6_s5:000|001|002|003|004', 'mubF6_s4:000|003|012|015',
               'mubF6_s6:000|001|002|010|011|015']:
        C = FC.Config(FC.distinct_bases(RE.to_alice(specs[nm])))
        bases = PD.exact_rays(specs[nm])
        mine = [[np.array([PD.to_complex(e) for e in r]) for r in B] for B in bases]
        ok = len(mine) == C.m
        for x in range(C.m):
            for o in range(3):
                a = mine[x][o] / np.linalg.norm(mine[x][o])
                ok = ok and abs(abs(np.vdot(a, C.alice[x][o])) - 1) < 1e-9
        words = list(itertools.product(*[range(3) for _ in bases]))
        ok = ok and words == C.words
        agree[nm] = bool(ok)
    res['indexing_agrees_with_track_Config'] = agree
    print('indexing', agree, flush=True)

    # 2. positive controls at G = I/3
    G3 = np.eye(3, dtype=complex)
    pc = {}
    for nm, cap, tries, tmax in [('mubF6_s4:000|003|012|015', 9, 30, 60), ('mubF6_s6:000|001|002|003|004|005', 7, 4, 150)]:
        bases = PD.exact_rays(specs[nm])
        words = list(itertools.product(*[range(3) for _ in bases]))
        S, nt, npairs = greedy_clique(bases, words, G3, tries, 1, tmax)
        pc[nm] = {'known_cover_at_I': cap, 'greedy_incompatible_set_size': len(S), 'tries': nt, 'pair_tests': npairs,
                  'ok': len(S) <= cap}
        print('positive control', nm, pc[nm], flush=True)
    res['positive_controls_G_eq_I'] = pc

    # 3. negative controls for the exact checker
    recs = [json.loads(l) for l in open(os.path.join(PD.FAM, 'points2_near.jsonl'))]
    r = [x for x in recs if x['name'] == 'mubF6_s6:000|001|002|004|010|011' and x['point'] == 'D210_t0.10'][0]
    bases = PD.exact_rays(specs[r['name']])
    words = list(itertools.product(*[range(3) for _ in bases]))
    Gf = np.array([[complex(*z) for z in row] for row in r['G']])
    Gh = (Gf + Gf.conj().T) / 2
    G3p = 3 * Gh / np.trace(Gh).real
    Gq = exact_G(r['G'])
    rng = np.random.default_rng(5)
    S = r['indep_set']
    rej = 0
    ntest = 0
    for i, j in itertools.combinations(S, 2):
        lines_q, shared_q = PD.pair_structure(words[i], words[j], bases)
        for _ in range(20):
            z = rng.normal(size=9)
            z /= np.linalg.norm(z)
            ok, _ = PD.exact_check(z, 0.0, lines_q, shared_q, Gq)
            ntest += 1
            rej += (not ok)
    # sign-flipped genuine certificates
    flip_rej = 0
    nflip = 0
    for i, j in itertools.combinations(S, 2):
        o, lc, pu, z = pair_dist(bases, words, G3p, i, j)
        lines_q, shared_q = PD.pair_structure(words[i], words[j], bases)
        ok, _ = PD.exact_check(-z, 0.0, lines_q, shared_q, Gq)
        nflip += 1
        flip_rej += (not ok)
    # compatible pairs at G = I for the seven-basis all-six configuration: random pairs with dist ~ 0
    nm7 = 'mubF6_s6:000|001|002|003|004|005'
    b7 = PD.exact_rays(specs[nm7])
    w7 = list(itertools.product(*[range(3) for _ in b7]))
    GqI = exact_G([[[1 / 3, 0], [0, 0], [0, 0]], [[0, 0], [1 / 3, 0], [0, 0]], [[0, 0], [0, 0], [1 / 3, 0]]])
    comp = 0
    comp_cert = 0
    for _ in range(300):
        i, j = [int(x) for x in rng.choice(len(w7), 2, replace=False)]
        o, lc, pu, z = pair_dist(b7, w7, np.eye(3, dtype=complex), i, j)
        if o['dist'] < 1e-7:
            comp += 1
            lines_q, shared_q = PD.pair_structure(w7[i], w7[j], b7)
            ok, _ = PD.exact_check(z, 0.0, lines_q, shared_q, GqI)
            ok2, _ = PD.exact_check(z, 1e-9, lines_q, shared_q, GqI)
            comp_cert += (ok or ok2)
    res['negative_controls'] = {'random_Z_rejected': [rej, ntest], 'sign_flipped_certificates_rejected': [flip_rej, nflip],
                                'compatible_pairs_at_I_found': comp, 'compatible_pairs_wrongly_certified': comp_cert}
    print('negative controls', res['negative_controls'], flush=True)

    # 4. borderline pairs from pairdist_all.jsonl: primal residual and the track's Cone verdict
    import povm_check as PC
    bl = []
    allrecs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(PD.FAM, fn)):
            x = json.loads(l)
            allrecs[(x['name'], x['point'], fn)] = x
    for l in open(os.path.join(HERE, 'pairdist_all.jsonl')):
        x = json.loads(l)
        for (i, j, d, st) in x['failed_numeric']:
            rec = allrecs[(x['name'], x['point'], x['file'])]
            bases = PD.exact_rays(specs[x['name']])
            words = list(itertools.product(*[range(3) for _ in bases]))
            Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
            Gh = (Gf + Gf.conj().T) / 2
            G3p = 3 * Gh / np.trace(Gh).real
            o, lc, pu, z = pair_dist(bases, words, G3p, i, j)
            resid, pst = primal_residual(G3p, lc, pu)
            # track's own verdict
            C = FC.Config(FC.distinct_bases(RE.to_alice(specs[x['name']])))
            cone = PC.Cone(C, G3p)
            E = 0
            for g, mk in enumerate(cone.masks):
                if (mk >> i) & 1 and (mk >> j) & 1:
                    E |= 1 << g
            tv = bool(E) and cone.feasible(E)
            bl.append({'name': x['name'], 'point': x['point'], 'file': x['file'], 'pair': [i, j],
                       'dual_dist': o['dist'], 'dual_status': o['status'],
                       'primal_residual_fro': resid, 'primal_status': pst, 'track_cone_feasible': tv,
                       'n_lines': len(lc), 'n_planes': len(pu)})
            print('borderline', bl[-1], flush=True)
    res['borderline_pairs'] = bl
    json.dump(res, open(os.path.join(HERE, 'controls.json'), 'w'), indent=1)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    main()
