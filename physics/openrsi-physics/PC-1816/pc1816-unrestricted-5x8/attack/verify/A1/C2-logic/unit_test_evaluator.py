import sys, numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A1/C2-logic')
import probe_bad_set as P
# unit tests of the hard evaluator against brute-force Monte Carlo
rng = np.random.default_rng(3)
pts = P.hemi_points(400000, np.random.default_rng(8))
worst = 0
for trial in range(12):
    K = int(rng.integers(2, 6)); s = np.array([1.0, rng.uniform(0.1, 1), rng.uniform(0.02, 0.3)])
    x = rng.normal(size=5*K) * 1.5
    p, ph, q, W = P.frame_from_params(x, K, s)
    bq, err = P.bad_measure_quad(p, ph, q)
    good = ((pts @ ph.T) > q[None, :]).any(axis=1)
    bmc = 1 - good.mean()
    worst = max(worst, abs(bq - bmc))
    print(K, s.round(3), 'quad %.5f  MC %.5f  cons %.1e' % (bq, bmc, P.check_constraints(p, ph, q, s)))
print('max |quad-MC| =', worst, ' (MC std err ~ 1e-3 at b~0.3 with 4e5 pts)')
# extremal
s = np.array([1.0, 0.6, 0.05]); p = np.array([1.0, 0.6]); ph = np.array([[0,0,1.0],[0,0,-0.6]]); q = np.array([0.05, 0])
print('extremal', P.bad_measure_quad(p, ph, q))
