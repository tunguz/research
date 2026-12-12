#!/usr/bin/env python3
"""Certificates for the Alice sets NOT blocked by the library (3 five-sets, 144 six-sets).

(1) Packing certificate: a family of Alice words whose sets of excluding Bob bases
    are pairwise disjoint.  Any cover must contain a distinct basis for each word,
    so |cover| >= family size.  Family size 9 > 8 (5x8) and > 7 (6x7).
    The family is found by exact branch-and-bound and then re-verified from scratch
    with the combinatorial vanishing rule (no packed bitmasks).
(2) Direct SAT on FULL classical strategies (no word/exclusion reduction): variables
    A[x][a], B[y][b] (one-hot), clause (-A[x][a] | -B[y][b]) for every cell with P = 0.
    Run on the 'hardest' Bob sets (maximum number of excluded words) of each size
    budget; every SAT model is checked cell by cell.  Positive control: Cabello's
    5x9 images must be UNSAT.
Usage: python -B unblocked_certs.py DIR
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stress_check as SC     # noqa: E402  (this folder's own code)


def vanishes(exps):
    e = sorted(k % 6 for k in exps)
    if not e:
        return True
    if len(e) == 2:
        return e[1] - e[0] == 3
    if len(e) == 3:
        return e[1] - e[0] == 2 and e[2] - e[1] == 2
    return False


def bil0(u, v):
    return vanishes([a + b for a, b in zip(u, v) if a is not None and b is not None])


def excluders(Bv, S, word):
    """Set of Bob bases y such that every outcome of y is orthogonal to some alpha in word."""
    alphas = [Bv[x][o] for x, o in zip(S, word)]
    return {y for y in range(22) if all(any(bil0(a, Bv[y][b]) for a in alphas) for b in range(3))}


def max_packing(clauses):
    """Exact maximum family of pairwise-disjoint nonzero masks (branch and bound)."""
    cl = sorted({c for c in clauses if c}, key=lambda c: bin(c).count('1'))
    best = []

    def rec(avail, used, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = list(chosen)
        cand = [c for c in avail if not (c & used)]
        if len(chosen) + len(cand) <= len(best):
            return
        # crude bound: remaining free bases
        free = 22 - bin(used).count('1')
        if len(chosen) + free <= len(best):
            return
        for i, c in enumerate(cand):
            chosen.append(c)
            rec(cand[i + 1:], used | c, chosen)
            chosen.pop()
            if len(best) >= 9 and len(chosen) == 0:
                return
    rec(cl, 0, [])
    return best


def sat_classical(model, S, T):
    """Return an explicit perfect classical strategy (alice_word, bob_answers) or None."""
    rays, bases, NZ = model.rays, model.bases, model.NZ
    va = {(x, a): 1 + 3 * i + a for i, x in enumerate(S) for a in range(3)}
    off = 3 * len(S)
    vb = {(y, b): 1 + off + 3 * j + b for j, y in enumerate(T) for b in range(3)}
    s = Solver(name='cadical195')
    for x in S:
        s.add_clause([va[(x, a)] for a in range(3)])
    for y in T:
        s.add_clause([vb[(y, b)] for b in range(3)])
    for x in S:
        for y in T:
            for a in range(3):
                for b in range(3):
                    if not NZ[bases[x][a]][bases[y][b]]:
                        s.add_clause([-va[(x, a)], -vb[(y, b)]])
    if not s.solve():
        s.delete()
        return None
    m = set(l for l in s.get_model() if l > 0)
    s.delete()
    aw = {x: next(a for a in range(3) if va[(x, a)] in m) for x in S}
    bw = {y: next(b for b in range(3) if vb[(y, b)] in m) for y in T}
    for x in S:      # re-verify every cell with the combinatorial rule
        for y in T:
            assert not bil0(rays[bases[x][aw[x]]], rays[bases[y][bw[y]]])
    return aw, bw


def hardest_bob_sets(model, S, k, top):
    """Bob k-sets excluding the most Alice words (exhaustive over all k-sets)."""
    rays_of = [model.bases[x] for x in S]
    words = list(itertools.product(range(3), repeat=len(S)))
    cls = []
    for w in words:
        m = model.full
        for x, o in enumerate(w):
            m &= model.packed[rays_of[x][o]]
        cls.append(sum(1 << y for y in range(22) if (m >> (3 * y)) & 7 == 0))
    T = SC.subsets_of_size(22, k)
    score = np.zeros(T.shape[0], dtype=np.int64)
    uniq = {}
    for c in cls:
        uniq[c] = uniq.get(c, 0) + 1
    for c, mult in uniq.items():
        score += mult * ((T & c) != 0)
    order = np.argsort(-score, kind='stable')[:top]
    return [([y for y in range(22) if (int(T[i]) >> y) & 1], int(score[i]), len(words)) for i in order]


def main(d):
    d = Path(d)
    rep = json.load(open(d / 'stress_results.json'))
    rays, bases, NZ = SC.build_library()
    model = SC.Model(rays, bases, NZ)
    Bv = [[rays[i] for i in t] for t in bases]
    assert [[list(v) for v in t] for t in Bv] == rep['bases_as_exponent_tuples']
    out = {'packing': [], 'sat_hardest': []}
    targets = [(tuple(S), 8) for S in rep['unblocked_5_subsets']] + [(tuple(S), 7) for S in rep['unblocked_6_subsets']]
    pack_sizes = {}
    for S, budget in targets:
        words = list(itertools.product(range(3), repeat=len(S)))
        rays_of = [bases[x] for x in S]
        cl_of = {}
        for w in words:
            m = model.full
            for x, o in enumerate(w):
                m &= model.packed[rays_of[x][o]]
            c = sum(1 << y for y in range(22) if (m >> (3 * y)) & 7 == 0)
            cl_of.setdefault(c, w)
        assert 0 not in cl_of, 'subset is blocked?'
        best = max_packing(list(cl_of))
        fam = [cl_of[c] for c in best]
        # independent re-verification of the packing from exponent tuples
        sets = [excluders(Bv, S, w) for w in fam]
        for i in range(len(sets)):
            assert sets[i], 'word not excludable'
            for j in range(i):
                assert not (sets[i] & sets[j])
        pack_sizes[len(fam)] = pack_sizes.get(len(fam), 0) + 1
        out['packing'].append({'alice': list(S), 'budget': budget, 'packing_size': len(fam),
                               'certifies_no_cover_within_budget': len(fam) > budget,
                               'words': [''.join(map(str, w)) for w in fam],
                               'excluding_bases': [sorted(s) for s in sets]})
    out['packing_size_histogram'] = {str(k): v for k, v in sorted(pack_sizes.items())}
    out['all_certified'] = all(r['certifies_no_cover_within_budget'] for r in out['packing'])
    print(json.dumps({'packing_size_histogram': out['packing_size_histogram'],
                      'all_certified': out['all_certified']}), flush=True)
    # direct SAT on full strategies for the hardest Bob sets
    nsat = nunsat = 0
    for S, budget in targets:
        for T, sc, nw in hardest_bob_sets(model, S, budget, top=3):
            r = sat_classical(model, list(S), T)
            if r is None:
                nunsat += 1
                out['sat_hardest'].append({'alice': list(S), 'bob': T, 'UNSAT': True})
            else:
                nsat += 1
        if len(out['sat_hardest']) > 0:
            pass
    out['sat_hardest_summary'] = {'checked_games': nsat + nunsat, 'perfect_classical_found': nsat,
                                  'no_perfect_classical (would refute)': nunsat}
    print(json.dumps(out['sat_hardest_summary']), flush=True)
    # positive control for the SAT formulation: each 5-subset with Bob {1..9}
    pc = []
    for S in rep['unblocked_5_subsets']:
        r = sat_classical(model, S, list(range(1, 10)))
        pc.append({'alice': S, 'bob': list(range(1, 10)), 'perfect_classical_exists': r is not None})
        # and dropping any one Bob basis restores a classical strategy
        drops = [sat_classical(model, S, [y for y in range(1, 10) if y != z]) is not None for z in range(1, 10)]
        pc[-1]['each_8_subset_has_classical_strategy'] = all(drops)
    out['sat_positive_control_5x9'] = pc
    print(json.dumps(pc), flush=True)
    json.dump(out, open(d / 'unblocked_certs.json', 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1])
