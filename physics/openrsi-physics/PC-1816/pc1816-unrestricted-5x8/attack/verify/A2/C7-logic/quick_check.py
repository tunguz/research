import sys, time, json
sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C7-logic')
import free_g_test as F
import numpy as np
from scipy.optimize import approx_fprime
cores = json.load(open(F.SRC['4x11'][0]))['cores']
# Jacobian check of the free parametrization
ce, P = F.compress([tuple(map(tuple, e)) for e in cores[3]])
pb = F.make_problem(P, ce)
z = pb.start(np.random.default_rng(1))
J = pb.jac(z)
eps = 1e-7
Jn = np.zeros_like(J)
for i in range(len(z)):
    dz = np.zeros_like(z); dz[i] = eps
    Jn[:, i] = (pb.fun(z + dz) - pb.fun(z - dz)) / (2 * eps)
print('max jac err', np.max(np.abs(J - Jn)))
t0 = time.time()
print(F.run_graph(('t', cores[3], 4, 2500, 1)), time.time() - t0)
t0 = time.time()
print(F.run_graph(('t', cores[3][:-1], 4, 2000, 1)), time.time() - t0)
