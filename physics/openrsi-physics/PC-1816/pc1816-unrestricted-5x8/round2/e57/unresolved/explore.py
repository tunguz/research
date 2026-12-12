import os, sys, time, itertools, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'families'))
import library_sweep as LS
from evaluator import Config, same_ray, is_orth, perp
from cover import popcount
import povm_check as PC

IDX = [10, 11, 12, 14, 16, 19]
LS.init('e57')
alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in IDX]
for b in IDX:
    print(b, LS.BASES[b], [np.round(LS.RAYS[i] * np.sqrt(3), 3) for i in LS.BASES[b]])
C = Config(alice)
S = C.special_lines()
inc = [C.incidence(s) for s in S]
from collections import Counter
print('rays', len(C.rays), 'special lines', len(S), 'incidence hist', Counter(len(i) for i in inc))
# incidence by settings
def settings(I):
    return tuple(sorted(Counter(C.slot[s][0] for s in I).values()))
print(Counter((len(I), settings(I)) for I in inc))
# Gram matrix of rays abs values
R = np.array(C.rays)
Gm = np.abs(R.conj() @ R.T) ** 2
print('distinct |<a,b>|^2 values', sorted(set(np.round(Gm.flatten(), 6))))
cone = PC.Cone(C, None)
print('generators', len(cone.masks), 'lines', cone.nl)
print('mask sizes hist', Counter(popcount(m) for m in cone.masks))
import cg_sym
t=time.time()
perms = cg_sym.symmetry_word_perms(C)
print('stabilizer word perms', len(perms), '%.1fs' % (time.time()-t))
nb = len(C.words)
orb = [-1]*nb
orbits = []
for w in range(nb):
    if orb[w] >= 0: continue
    o = sorted(set(p[w] for p in perms))
    for u in o: orb[u] = len(orbits)
    orbits.append(o)
print('word orbits', len(orbits), sorted(Counter(len(o) for o in orbits).items()))
# generator orbits: action on generators via word perms on masks
masks = cone.masks
mi = {m: i for i, m in enumerate(masks)}
def ap(m, wp):
    out = 0
    x = m
    while x:
        low = x & -x
        out |= 1 << wp[low.bit_length()-1]
        x ^= low
    return out
gorb = []
seen = set()
for i, m in enumerate(masks):
    if i in seen: continue
    o = set()
    for p in perms:
        j = mi.get(ap(m, p))
        if j is None:
            print('mask image not a generator mask!', i); break
        o.add(j)
    seen |= o
    gorb.append(sorted(o))
print('generator orbits', len(gorb), [(len(o), popcount(masks[o[0]])) for o in gorb])
