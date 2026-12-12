"""Independent numerical cross-check (cvxpy + Clarabel via povm_check.Cone,
not the direct SOCP of core.py): every inclusion-minimal closed 6-subset of
the 72-word test set S72 (orbits 2,4,6) is NOT excludable by one Bob POVM at
G = I.  Orbit representatives under the 36 word permutations are tested.
Usage: xcheck_min6.py closed_S_2-4-6_k6.json part nparts"""
import sys, json, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
import core
import povm_check as PC
d = json.load(open(sys.argv[1]))
part, nparts = int(sys.argv[2]), int(sys.argv[3])
eng = core.Engine()
mins = [int(h, 16) for h in d['minimal']]
# orbit representatives
reps = {}
for T in mins:
    key = min(eng.apply_wperm(T, wp) for wp in eng.wperms)
    reps.setdefault(key, T)
keys = sorted(reps)
print('minimal sets', len(mins), 'orbit reps', len(keys), flush=True)
cone = PC.Cone(eng.C, None)
assert cone.masks == eng.masks
t = time.time()
nfeas = 0
nrank = 0
mine = keys[part::nparts]
feas_list = []
for i, T in enumerate(mine):
    E = 0
    for g, m in enumerate(cone.masks):
        if (T & ~m) == 0:
            E |= 1 << g
    ok = cone.feasible(E)
    if ok:
        nfeas += 1
        feas_list.append(hex(T))
    if (i + 1) % 500 == 0:
        print('  %d/%d feasible so far %d  %.0fs' % (i + 1, len(mine), nfeas, time.time() - t), flush=True)
print('RESULT part %d/%d: tested %d orbit representatives, feasible %d, %.0fs' % (part, nparts, len(mine), nfeas, time.time() - t), flush=True)
json.dump({'part': part, 'nparts': nparts, 'tested': len(mine), 'feasible': feas_list}, open('xcheck_min6_part%d.json' % part, 'w'))
