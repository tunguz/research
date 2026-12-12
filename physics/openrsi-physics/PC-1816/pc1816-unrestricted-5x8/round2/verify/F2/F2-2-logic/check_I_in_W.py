#!/usr/bin/env python3
"""Exact check that G = I/3 lies in W for the seven-basis Fourier configuration:
for every word w (one ray from each of the 7 bases; 3^7 = 2187 words) we look
for an orthogonal triple of vectors v1, v2, v3, each orthogonal to some ray of w
(candidates: the special lines = common perpendiculars of two configuration rays).
Then I = sum_i v_i v_i^+ / |v_i|^2 with v_i v_i^+ in PSD(a_i^perp), a_i in w, so
I lies in sum_{a in w} PSD(a^perp), i.e. w is excludable by one Bob setting at I.
Exact arithmetic in Q(i sqrt3) (Fractions).  Imports only the arithmetic of
indep_check_cuts.py (this folder).
Also re-checks that every orthogonal triple used really sums to a multiple of I
(exact), and lists the words for which no triple exists (if any).
"""
import json
import sys
from itertools import combinations, product

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from indep_check_cuts import (configuration, inner, line_key, qc, qm, qa, qs, Z0, Z1, qabs2)  # noqa: E402


def cross_perp(a, b):
    c = (qs(qm(a[1], b[2]), qm(a[2], b[1])),
         qs(qm(a[2], b[0]), qm(a[0], b[2])),
         qs(qm(a[0], b[1]), qm(a[1], b[0])))
    return tuple(qc(x) for x in c)


def main():
    bases = configuration()
    rays = [a for B in bases for a in B]
    slot = [(x, o) for x in range(7) for o in range(3)]
    lines = {}
    for i, j in combinations(range(21), 2):
        p = cross_perp(rays[i], rays[j])
        assert any(x != Z0 for x in p)
        assert inner(rays[i], p) == Z0 and inner(rays[j], p) == Z0
        lines.setdefault(line_key(p), p)
    L = list(lines.values())
    nl = len(L)
    # incidence: which rays each line is orthogonal to
    orth = [frozenset(s for s in range(21) if inner(rays[s], v) == Z0) for v in L]
    # orthogonality between lines
    perp = [[inner(L[i], L[j]) == Z0 for j in range(nl)] for i in range(nl)]
    triples = [(i, j, k) for i, j, k in combinations(range(nl), 3) if perp[i][j] and perp[i][k] and perp[j][k]]
    # check each triple sums (normalised) to I exactly
    for (i, j, k) in triples:
        S = [[Z0] * 3 for _ in range(3)]
        for v in (L[i], L[j], L[k]):
            n2 = qabs2(v[0]) + qabs2(v[1]) + qabs2(v[2])
            for r in range(3):
                for c in range(3):
                    t = qm(v[r], qc(v[c]))
                    S[r][c] = qa(S[r][c], (t[0] / n2, t[1] / n2))
        assert all(S[r][c] == (Z1 if r == c else Z0) for r in range(3) for c in range(3))
    nwords = 0
    missing = []
    used = {}
    for word in product(range(3), repeat=7):
        nwords += 1
        S = frozenset(3 * x + o for x, o in enumerate(word))
        hit = [bool(orth[l] & S) for l in range(nl)]
        found = None
        for t in triples:
            if hit[t[0]] and hit[t[1]] and hit[t[2]]:
                found = t
                break
        if found is None:
            missing.append(word)
        else:
            used[word] = found
    res = {'special_lines': nl, 'orthogonal_triples_of_special_lines': len(triples), 'words': nwords,
           'words_with_exact_orthogonal_triple': len(used), 'words_without': len(missing),
           'missing_words': missing[:50],
           'example': {str(k): v for k, v in list(used.items())[:3]},
           'w0_(0,1,1,1,1,1,1)_triple': used.get((0, 1, 1, 1, 1, 1, 1))}
    print(json.dumps(res, indent=1, default=str))
    json.dump(res, open(sys.argv[1], 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
