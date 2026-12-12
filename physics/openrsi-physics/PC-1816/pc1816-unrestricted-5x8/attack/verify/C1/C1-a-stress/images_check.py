#!/usr/bin/env python3
"""Are the three 5x9 library games images of one another under local symmetries
U (x) conj(U) of Phi_3 with U monomial (coordinate permutation times sixth-root phases)?
Usage: python -B images_check.py DIR"""
import itertools, json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stress_check as SC
rays, bases, NZ = SC.build_library()
rid = {r: i for i, r in enumerate(rays)}
def canon(v):
    orbit = {tuple(None if c is None else (c + s) % 6 for c in v) for s in range(6)}
    return min(orbit, key=lambda t: tuple(-1 if c is None else c for c in t))
bidx = {frozenset(t): k for k, t in enumerate(bases)}
def act(perm, ph, sign, r):
    v = [None] * 3
    for i in range(3):
        c = rays[r][i]
        # Alice: U = D P (sign=+1); Bob: conj(U) = conj(D) P applied to the ray itself (sign=-1 flips only the phase)
        v[perm[i]] = None if c is None else (c + sign * ph[perm[i]]) % 6
    return rid[canon(tuple(v))]
def basis_img(perm, ph, sign, k):
    return bidx[frozenset(act(perm, ph, sign, r) for r in bases[k])]
rep = json.load(open(Path(sys.argv[1]) / 'stress_results.json'))
games = [(tuple(r['alice']), tuple(r['example_cover_9'])) for r in rep['cover_enumeration']
         if len(r['alice']) == 5 and r.get('covers_of_size_9')]
res = {}
for i, j in [(0, 1), (0, 2)]:
    found = None
    for perm in itertools.permutations(range(3)):
        for ph in itertools.product(range(6), repeat=3):
            A = sorted(basis_img(perm, ph, 1, k) for k in games[i][0])      # Alice by U
            B = sorted(basis_img(perm, ph, -1, k) for k in games[i][1])     # Bob by conj(U)
            if A == sorted(games[j][0]) and B == sorted(games[j][1]):
                found = {'perm': perm, 'phase_exponents': ph}
                break
        if found:
            break
    res[f'{i}->{j}'] = found
print(json.dumps({'games': games, 'symmetries': res}))
