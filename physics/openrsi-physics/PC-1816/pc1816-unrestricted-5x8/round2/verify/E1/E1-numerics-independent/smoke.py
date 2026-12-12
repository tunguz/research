import time, json, collections, numpy as np
import e1lib as L
t=time.time()
print('lines', L.NL, 'planes', L.NP, 'gap_min %.4f zero_max %.2e' % (L.GAP_MIN, L.ZERO_MAX))
print('incidence sizes', collections.Counter(len(s) for s in L.INC))
print('bases of 4-inc lines', [sorted({L.RAYS[r][0] for r in s}) for s in L.INC if len(s)==4][:3])
print('hit sizes', collections.Counter(bin(m).count('1') for m in L.HIT))
perms, tested = L.symmetry_group()
print('symmetry maps tested', tested, 'distinct word perms', len(perms))
orb, orbits = L.word_orbits(perms)
print('orbits', len(orbits), collections.Counter(len(o) for o in orbits))
reps = {o[0]: L.WORDS[o[0]] for o in orbits}
for k,o in enumerate(orbits): print(k, L.WORDS[o[0]], len(o))
json.dump({'perms': perms}, open('sym_perms.json','w'))
O = L.Oracle('SCS')
# single words
vals=[]
t1=time.time()
for w in range(L.NW):
    E = L.ELIG[w]
    v,h = O.value(E)
    vals.append(v)
print('single words: min value %.3e max %.3e  (%.1fs)' % (min(vals), max(vals), time.time()-t1))
# 144 set: four Alice rays of four bases
E = 0
for r in [0, 3, 6, 9]:   # ray j=0 of bases 0..3
    E |= 1 << r if False else 0
# build T: words with w_x != 0 for x in 0..3
T = 0
for i,w in enumerate(L.WORDS):
    if all(w[x]!=0 for x in range(4)): T |= 1<<i
E = L.gens_of(T)
print('|T|', bin(T).count('1'), 'gens', L.bits(E), 'SDP value', O.value(E)[0], 'LP dual', L.lp_value(E), 'LP primal', L.lp_primal(E)[:2])
# is it a weighted tight frame of the 4 rays?
from scipy.optimize import nnls
A = np.array([np.outer(L.RV[r], L.RV[r].conj()).ravel() for r in [0,3,6,9]]).T
c, res = nnls(np.vstack([A.real, A.imag]), np.concatenate([np.eye(3).ravel().real, np.zeros(9)]))
print('tight frame weights', c, 'resid', res)
print('time %.1f' % (time.time()-t))
