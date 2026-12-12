import sys, time, numpy as np
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
for nm in ['mubF6_s4:000|003|012|015','gauss13_18:S5','eis21_23:S5']:
    M=L.Model(L.load_config(F,nm))
    M.set_G(np.eye(3))
    t=time.time()
    un=[w for w in range(M.nw) if not M.feasible(M.E[w])]
    print(nm, 'm',M.m,'rays',len(M.rays),'lines',M.nl,'unexc',len(un),un,'time/test %.4f'%((time.time()-t)/M.nw), M.stats, flush=True)
    # orth incidence hist
    from collections import Counter
    print(' line incidence hist', Counter(len(s) for s in M.line_orth))
