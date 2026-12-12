#!/usr/bin/env python3
"""Independent checker for blocked_certificates.txt (written by stress_check.py).

A certificate line  "S | word | responses"  claims: Alice settings S (indices into
the basis list stored in stress_results.json) with Alice outcome word[i] at
setting S[i], and Bob outcome responses[y] at each of the 22 library bases y,
satisfy P(word_x, responses_y | x, y) > 0 for EVERY pair (x, y) at Phi_3.
That is an explicit perfect classical strategy for the game (S, all 22 bases),
hence for (S, T) for every Bob set T of library bases: no game exists with these
Alice settings, whatever the number of Bob settings.

This checker uses only the combinatorial vanishing rule for <= 3 sixth roots of
unity (empty / antipodal pair / equilateral triple) and re-derives the library
itself to confirm the stored basis list is exactly the 22 orthonormal bases.
Usage: python -B cert_check.py DIR   (DIR contains stress_results.json and the txt)
"""
import itertools
import json
import sys
from math import comb
from pathlib import Path


def vanishes(exps):
    e = sorted(k % 6 for k in exps)
    if not e:
        return True
    if len(e) == 2:
        return e[1] - e[0] == 3
    if len(e) == 3:
        return e[1] - e[0] == 2 and e[2] - e[1] == 2
    return False


def herm0(u, v):
    return vanishes([b - a for a, b in zip(u, v) if a is not None and b is not None])


def bil0(u, v):
    return vanishes([a + b for a, b in zip(u, v) if a is not None and b is not None])


def same_ray(u, v):
    if [c is None for c in u] != [c is None for c in v]:
        return False
    d = {(b - a) % 6 for a, b in zip(u, v) if a is not None}
    return len(d) == 1


def main(d):
    d = Path(d)
    rep = json.load(open(d / 'stress_results.json'))
    B = [[tuple(c) for c in t] for t in rep['bases_as_exponent_tuples']]
    # re-derive the library: projective classes of {0, zeta^k}^3 \ 0
    reps = []
    for v in itertools.product([None, 0, 1, 2, 3, 4, 5], repeat=3):
        if all(c is None for c in v):
            continue
        if not any(same_ray(v, r) for r in reps):
            reps.append(v)
    assert len(reps) == 57
    mine = set()
    for t in itertools.combinations(range(57), 3):
        u, v, w = (reps[i] for i in t)
        if herm0(u, v) and herm0(u, w) and herm0(v, w):
            mine.add(frozenset(t))
    assert len(mine) == 22
    stored = set()
    for t in B:
        idx = []
        for vec in t:
            js = [j for j, r in enumerate(reps) if same_ray(vec, r)]
            assert len(js) == 1
            idx.append(js[0])
        stored.add(frozenset(idx))
    assert stored == mine, 'stored basis list is not the 22-basis library'
    seen = {a: set() for a in range(1, 7)}
    nlines = 0
    for ln in open(d / 'blocked_certificates.txt'):
        if ln.startswith('#'):
            continue
        s, w, r = (p.strip() for p in ln.split('|'))
        S = tuple(int(z) for z in s.split())
        word = [int(c) for c in w]
        resp = [int(c) for c in r]
        assert len(word) == len(S) and len(resp) == 22 and len(set(S)) == len(S)
        for x, o in zip(S, word):
            alpha = B[x][o]
            for y in range(22):
                beta = B[y][resp[y]]
                assert not bil0(alpha, beta), (S, x, y)
        seen[len(S)].add(S)
        nlines += 1
    unb = {5: {tuple(s) for s in rep['unblocked_5_subsets']},
           6: {tuple(s) for s in rep['unblocked_6_subsets']}}
    out = {'certificate_lines_verified': nlines}
    for a in range(1, 7):
        allS = set(itertools.combinations(range(22), a))
        u = unb.get(a, set())
        assert not (seen[a] & u)
        assert seen[a] | u == allS
        out[f'alice_size_{a}'] = {'all_subsets': comb(22, a), 'certified_blocked': len(seen[a]),
                                  'remaining_unblocked': len(u)}
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main(sys.argv[1])
