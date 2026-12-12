#!/usr/bin/env python3
"""Class 0 (Fourier 7-basis) at G = I/3: a word set S in which no Bob setting
excludes three words ("cap 2"), so every perfect game at I/3 needs at least
|S|/2 settings.  Greedy growth with numerical tests (conservative cone);
then exact separators (tr H < 0, H >= 0 on every line perp(x, y) of two
distinct rays of the words that hits all words of the triple, H >= 0 on a^perp
for rays common to the triple) for every pairwise-compatible triple, and pair
separators for incompatible pairs.  Writes certs/cap2_c000.json (kind cap2).
Usage: triples_c000.py [--want 13] [--minutes 20]
"""
import argparse
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import cert_gen as CG  # noqa: E402
import clique_lb as CL  # noqa: E402
import qw  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def set_generators(EC, words):
    """exact lines perp(x, y) (x != y rays of the words) hitting every word,
    and rays common to all words."""
    R = [EC.word_rays(w) for w in words]
    allr = []
    for rr in R:
        for a in rr:
            if not any(qw.same_ray(a, b) for b in allr):
                allr.append(a)
    lines = []
    for x, y in itertools.combinations(allr, 2):
        v = qw.perp(x, y)
        if all(any(qw.is_zero(qw.hdot(r, v)) for r in rr) for rr in R):
            if not any(qw.same_ray(v, l) for l in lines):
                lines.append(v)
    common = [a for a in R[0] if all(any(qw.same_ray(a, b) for b in rr) for rr in R[1:])]
    return lines, common


def certify_set(EC, words):
    import cvxpy as cp
    lines, common = set_generators(EC, words)
    for bound in (50.0, 2000.0, 100000.0):
        H = cp.Variable((3, 3), hermitian=True)
        eps = cp.Variable()
        cons = [cp.real(CG.fl_vec(v).conj() @ H @ CG.fl_vec(v)) >= eps for v in lines]
        for a in common:
            U = CG.U_of(a)
            cons.append(U.conj().T @ H @ U - eps * np.eye(2) >> 0)
        cons += [cp.real(cp.trace(H)) <= -1, cp.abs(cp.real(H)) <= bound, cp.abs(cp.imag(H)) <= bound]
        prob = cp.Problem(cp.Maximize(eps), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            continue
        if eps.value is None or eps.value <= 1e-9:
            continue
        for den in CG.DENS:
            Hq = CG.round_herm(H.value, den)
            ok = all(qw.form(Hq, v, v)[0] >= 0 for v in lines)
            ok = ok and all(qw.psd2(Hq, *qw.plane(a)) for a in common)
            tr = qw.trace(Hq)
            if ok and tr[1] == 0 and tr[0] < 0:
                return {'words': [list(map(int, w)) for w in words], 'H': CG.enc_herm(Hq), 'den': den}
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--want', type=int, default=13)
    ap.add_argument('--minutes', type=float, default=20)
    args = ap.parse_args()
    t0 = time.time()
    EC = CG.ExactClass(0, (0, 1))
    C = Config(EC.al)
    nb = len(C.words)
    orc = CL.PairOracle(C, np.eye(3, dtype=complex), 1e-7)
    tri_cache = {}

    def triple_feasible(u, v, w):
        key = tuple(sorted((u, v, w)))
        if key not in tri_cache:
            E = orc.elig[u] & orc.elig[v] & orc.elig[w]
            tri_cache[key] = orc.cone.feasible(E) if E else False
        return tri_cache[key]

    rng = np.random.default_rng(0)
    ngen = np.array([bin(e).count('1') for e in orc.elig])
    best = []
    tries = 0
    while time.time() - t0 < args.minutes * 60 * 0.6:
        tries += 1
        key = ngen + rng.uniform(0, 1 + 2 * ngen.std(), nb)
        S = []
        for w in np.argsort(key):
            w = int(w)
            ok = True
            for u, v in itertools.combinations(S, 2):
                if orc.compatible(u, w) and orc.compatible(v, w) and orc.compatible(u, v) and triple_feasible(u, v, w):
                    ok = False
                    break
            if ok:
                S.append(w)
                if len(S) >= args.want:
                    break
        if len(S) > len(best):
            best = S
            print('try', tries, 'cap-2 set size', len(best), '%.0fs' % (time.time() - t0), flush=True)
        if len(best) >= args.want:
            break
    out = {'kind': 'cap2', 'name': 'eis3_0:Z6c_01 at I/3', **CG.class_header(EC), 'numerical_size': len(best)}
    # exact certificates: incompatible pairs, and pairwise-compatible triples
    pairs, triples = [], []
    ok = True
    for u, v in itertools.combinations(sorted(best), 2):
        if not orc.compatible(u, v):
            c = certify_set(EC, [C.words[u], C.words[v]])
            if c is None:
                # treat as compatible: then every triple containing it must be certified
                orc.cache[(min(u, v), max(u, v))] = True
            else:
                pairs.append(c)
    for u, v, w in itertools.combinations(sorted(best), 3):
        if orc.compatible(u, v) and orc.compatible(u, w) and orc.compatible(v, w):
            c = certify_set(EC, [C.words[u], C.words[v], C.words[w]])
            if c is None:
                ok = False
                print('triple not certified', u, v, w, flush=True)
                break
            triples.append(c)
    if ok:
        out.update({'words': [list(map(int, C.words[x])) for x in sorted(best)], 'pair_certs': pairs,
                    'triple_certs': triples, 'lower_bound_settings': -(-len(best) // 2)})
        json.dump(out, open(os.path.join(CM.HERE, 'certs', 'cap2_c000.json'), 'w'))
    print(json.dumps({'size': len(best), 'pairs': len(pairs), 'triples': len(triples), 'ok': ok,
                      'bound': -(-len(best) // 2) if ok else None, 'time': round(time.time() - t0, 1)}))


if __name__ == '__main__':
    main()
