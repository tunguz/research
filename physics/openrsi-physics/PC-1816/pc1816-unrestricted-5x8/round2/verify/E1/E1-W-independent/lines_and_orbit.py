#!/usr/bin/env python3
"""Exact: which membership POVMs use only 'lines' (v orthogonal to >= 2 distinct
Alice rays; this includes the 18 Alice rays themselves, as in the track's 108
line generators), and is the complement the stabilizer orbit of (0,0,0,1,0,0)?
For those words, is every non-line vector in the kernel of the word's tight dual?"""
import json, os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import check_W_exact as C
from fractions import Fraction as Fr
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
M = json.load(open(SRC + '/cert_member.json'))
cb = [[C.vec_from_exps(v) for v in B] for B in M['bases']]
rays, vecs, bases, seen = C.build_e57()
idx = [10, 11, 12, 14, 16, 19]
ray_of = {C.canon(r): i for i, r in enumerate(rays)}
def act(ex, perm, ph, conj):
    out = []
    for i in range(3):
        e = ex[perm[i]]
        if e is not None:
            e = (e + ph[i]) % 6
            if conj: e = (-e) % 6
        out.append(e)
    return tuple(out)
bidx = {tuple(sorted(b)): n for n, b in enumerate(bases)}
stab = []
for perm in itertools.permutations(range(3)):
    for ph in itertools.product(range(6), repeat=3):
        if ph[0]: continue
        for conj in (False, True):
            rp = tuple(ray_of[C.canon(act(r, perm, ph, conj))] for r in rays)
            if {bidx[tuple(sorted(rp[x] for x in bases[b]))] for b in idx} == set(idx):
                stab.append(rp)
pos = {r: (k, p) for k, b in enumerate(idx) for p, r in enumerate(bases[b])}
def aw(w, rp):
    out = [None]*6
    for k, b in enumerate(idx):
        k2, p2 = pos[rp[bases[b][w[k]]]]; out[k2] = p2
    return tuple(out)
orb1 = {aw((0, 0, 0, 1, 0, 0), g) for g in stab}
nonline_words = []
for item in M['words']:
    for vv, c in item['terms']:
        v = [(Fr(p), Fr(q)) for p, q in vv]
        n = sum(1 for k in range(6) for p in range(3) if C.iszero(C.herm_ip(cb[k][p], v)))
        if n < 2:
            nonline_words.append(tuple(item['word'])); break
print('stabilizer', len(stab), '; |orbit(0,0,0,1,0,0)| =', len(orb1))
print('words using only lines:', 729 - len(nonline_words), '; words using a non-line vector:', len(nonline_words),
      '; these equal orbit(0,0,0,1,0,0):', set(nonline_words) == orb1)
json.dump({'stabilizer': len(stab), 'orbit_000100': sorted(orb1), 'line_only_words': 729 - len(nonline_words),
           'nonline_words': nonline_words, 'nonline_equals_orbit_000100': set(nonline_words) == orb1},
          open(os.path.join(HERE, 'lines_and_orbit.json'), 'w'), indent=1)
