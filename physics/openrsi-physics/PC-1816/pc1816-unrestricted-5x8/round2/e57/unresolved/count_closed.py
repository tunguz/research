"""Enumerate all intersections of generator masks restricted to S (union of
word orbits) with at least k words; report counts and the minimal ones."""
import sys, time, json, numpy as np, core
eng = core.Engine()
orbs = [int(t) for t in sys.argv[1].split(',')]
k = int(sys.argv[2])
S = 0
for o in orbs:
    S |= eng.orbmask[o]
t = time.time()
masks = [m & S for m in eng.masks]
fam = {S}
frontier = [S]
while frontier:
    nxt = []
    for T in frontier:
        for m in masks:
            T2 = T & m
            if T2 != T and T2.bit_count() >= k and T2 not in fam:
                fam.add(T2)
                nxt.append(T2)
    frontier = nxt
print('closed sets with >= %d words: %d (%.1fs)' % (k, len(fam), time.time() - t))
# minimal: no proper subset in fam  <=> every single-mask intersection T & m (proper) has < k words
mins = [T for T in fam if all((T & m) == T or (T & m).bit_count() < k for m in masks)]
from collections import Counter
print('minimal ones:', len(mins), 'size hist', sorted(Counter(T.bit_count() for T in mins).items()))
json.dump({'orbits': orbs, 'k': k, 'n_closed': len(fam), 'minimal': [hex(T) for T in mins]}, open('closed_S_%s_k%d.json' % ('-'.join(map(str, orbs)), k), 'w'))
