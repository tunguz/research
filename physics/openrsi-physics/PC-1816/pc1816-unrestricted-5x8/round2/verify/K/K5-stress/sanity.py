import sys, time, json
import numpy as np
import measure as M
sys.path.insert(0, 'repro')
import core as C
rng = np.random.default_rng(1)
out = {}
s = np.array([1.0, 17/19, 2/19])
V = M.frame_from_data([(s[0], [0,0,1], 0.0), (s[1], [0,0,-1], s[2])], s)
p,P,q = M.frame_data(V)
t0=time.time(); em = M.exact_measure(p,P,q,s); t1=time.time()
out['band_vertex_5x8'] = dict(exact_zslice=em, closed_form=M.band_value(s), target=19/160, sec=t1-t0)
print(out['band_vertex_5x8'])
# direct r vs Bloch r
mx = 0
for it in range(200):
    n = rng.normal(size=3); n/=np.linalg.norm(n)
    K = 4
    x = rng.normal(size=5*K)
    VV = C.structured_frame(x, K, s)
    pp,PP,qq = M.frame_data(VV)
    rb = (pp + PP@n)/(2*(pp+qq))
    rd = M.r_direct(VV, n)
    rd = rd[np.abs(VV[:,0])**2+np.abs(VV[:,1])**2>1e-300]
    mx = max(mx, np.max(np.abs(rb-rd)))
out['max_diff_direct_vs_bloch'] = float(mx)
print('direct vs bloch', mx)
# cross-check against core.exact_measure on random frames at several spectra
rows = []
for it in range(12):
    ss = [np.array([1.0, 17/19, 2/19]), np.array([1.0, 0.9, 0.15]), np.array([1.0,1.0,0.2])][it%3]
    K = int(rng.integers(2,6))
    VV = C.structured_frame(rng.normal(size=5*K), K, ss)
    pp,PP,qq = M.frame_data(VV)
    a = M.exact_measure(pp,PP,qq,ss)
    b = C.exact_measure(VV,'pdF',ss,6000)
    g = M.grid_measure(pp,PP,qq,ss,M.fib_grid(200000))
    rows.append((a,b,g))
    print('%.7f %.7f %.7f'%(a,b,g))
out['cross_check_vs_trackK_meridian'] = dict(rows=rows, max_abs_diff=float(max(abs(a-b) for a,b,g in rows)))
# positive control E' at s1=s2
s0 = np.array([1.0,1.0,0.2])
V0 = M.frame_from_data([(1.0,[0,0,1],0.0),(1.0,[0,0,-1],0.2)], s0)
p0,P0,q0 = M.frame_data(V0)
out['Eprime_s1_eq_s2'] = dict(exact=M.exact_measure(p0,P0,q0,s0), bound=M.pdF_bound(s0))
print(out['Eprime_s1_eq_s2'])
json.dump(out, open('results/sanity.json','w'), indent=1)
