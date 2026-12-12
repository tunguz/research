import json, time, sys
import numpy as np
sys.path.insert(0, '.')
from myfit import FixedStateCore, fd_check
cores = json.load(open('../../../../nonmax/results/cegar_P4B11_state.json'))['cores']
c = FixedStateCore(cores[0])
g = np.array([1.0, 1.0, 1/900])
print('fd err', fd_check(c, np.array([1.0, 0.7, 0.2])))
t0 = time.time()
vals = []
for s in range(12):
    v, x = c.solve_fixed(g, 5000 + s)
    vals.append(v)
print('time per run', (time.time()-t0)/12)
print(sorted(vals)[:6])
print('2g3^3', 2/900**3, '2g3^3/(1+g3)^1.5', 2/900**3/(1+1/900)**1.5)
