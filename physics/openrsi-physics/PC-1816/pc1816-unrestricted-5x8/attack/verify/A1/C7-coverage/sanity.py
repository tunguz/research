import numpy as np, time
import badset as bs
rng = np.random.default_rng(5)
G = bs.hemisphere_grid(400000)
out = []
for s in ([1,1,0.05],[1,0.6,0.05],[1,0.05,0.05],[1,1,0.5]):
    s = np.array(s, float)
    a, q = bs.extremal(s)
    out.append(('extremal', list(s), bs.bad_measure_exact(a, q), bs.bad_measure_grid(a, q, G), s[2]/s[0]))
maxdiff = 0
for it in range(300):
    K = int(rng.integers(2, 9))
    s = np.array([1.0, rng.uniform(0.05, 1), 0.0]); s[2] = rng.uniform(0.01, s[1])
    x = rng.normal(size=5*K) * rng.uniform(0.3, 3)
    a, q = bs.config_from_x(x, K, s)
    assert bs.check_config(a, q, s)
    e = bs.bad_measure_exact(a, q); g = bs.bad_measure_grid(a, q, G)
    maxdiff = max(maxdiff, abs(e-g))
for o in out: print(o)
print('max |exact - grid400k| over 300 random configs:', maxdiff)
t=time.time()
for _ in range(200): bs.bad_measure_exact(a, q, 1024)
print('time per exact eval (npsi=1024): %.2e s' % ((time.time()-t)/200))
