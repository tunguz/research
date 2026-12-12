import json, time, sys
import numpy as np
sys.dont_write_bytecode = True
from rlm import solve_batch, check_jacobian
C = json.load(open('core342.json'))['edges']
P = 5
g0 = [1.0, 0.9**2, 0.3**2]
print('jac err', check_jacobian(P, C, g0))
def run(s, B=64, iters=3000, seed=0):
    g = [1.0, s[1]**2, s[2]**2]
    t0 = time.time()
    c, U = solve_batch(P, C, g, B=B, iters=iters, seed=seed)
    return float(np.min(c)), np.sort(c)[:5], time.time()-t0
s3 = 1/26
for name, s in [('outside slack .1', (1, 1-s3+0.1, s3)), ('corner', (1, 25/26, 1/26)),
                ('inside d=1e-2', (1, 1-s3+1e-2, s3)), ('inside d=1e-4', (1, 1-s3+1e-4, s3))]:
    m, best5, dt = run(s)
    print(name, s, 'min', m, 'best5', best5, f'{dt:.1f}s', flush=True)
