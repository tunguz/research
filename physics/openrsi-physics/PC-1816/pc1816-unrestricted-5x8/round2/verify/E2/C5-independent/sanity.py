import json, time, sys
import numpy as np
sys.path.insert(0, '.')
import myoracle as MO
rays, bases = MO.e57()
print('rays', len(rays), 'bases', len(bases))
D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
L = [json.loads(l) for l in open(D + 'dead7_exact.jsonl')]
bad = 0
for r in L[:60]:
    cw = r['certified_word']
    w = cw['word']; ri = cw['ray_indices']
    mine = [bases[b][o] for b, o in zip(r['idx'], w)]
    if mine != ri:
        bad += 1
print('ray-index mismatches in first 60 dead records:', bad)
t = time.time()
C = MO.Config(rays, bases, L[0]['idx'])
print('lines', C.nl, 'planes', len(C.planes), 'setup %.2fs' % (time.time() - t))
w = L[0]['certified_word']['word']
i = sum(o * 3 ** (6 - x) for x, o in enumerate(w))
assert C.words[i] == tuple(w)
t = time.time()
print('certified dead word feasible?', C.decide(C.elig[i]), C.cache[C.elig[i]], '%.3fs' % (time.time() - t))
t = time.time()
nd = sum(1 for j in range(200) if not C.decide(C.elig[j]))
print('first 200 words: infeasible', nd, '%.2fs' % (time.time() - t), C.stats)
