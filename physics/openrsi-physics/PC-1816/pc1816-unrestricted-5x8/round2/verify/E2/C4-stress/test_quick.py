import json, time, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
rays, bases = L.load_library()
print('rays', len(rays), 'bases', len(bases))
orc = L.Oracle(rays)
rows = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(E2 + 'wset7.jsonl')}
idx = (0, 1, 4, 10, 11, 13, 15)
B7 = [bases[b] for b in idx]
r = rows[idx]
Gw = np.array([[complex(*z) for z in row] for row in r['witness']['G']])
I3 = np.eye(3) / 3
for t in [0.0, 0.5, 1.0, 1.2]:
    G = I3 + t * (Gw - I3)
    t0 = time.time()
    leaves, nc = L.max_violation(orc, B7, L.coords(G))
    print('t', t, 'nleaves>1e-9', len(leaves), 'worst', leaves[:3], 'calls', nc, '%.1fs' % (time.time() - t0))
# positive control: a dead orbit at I/3
dead = [json.loads(l) for l in open(E2 + 'dead7_exact.jsonl')][:1]
print(dead[0].keys())
