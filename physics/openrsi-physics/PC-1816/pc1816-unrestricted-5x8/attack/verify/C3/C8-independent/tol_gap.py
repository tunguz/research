import sys, numpy as np
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
for nm in ['eis21_23:S5','gauss13_18:S5','mubF6_s4:000|001|002|004','mubF6_s4:000|003|012|015','mubF6_s5:000|001|002|004|010','mubF6_s5:000|001|002|004|011','mubF6_s5:000|001|002|003|004']:
    M = L.Model(L.load_config(F, nm))
    vals = np.array([abs(np.vdot(a, l)) for a in M.rays for l in M.lines])
    zero = vals[vals < 1e-9]; nz = vals[vals >= 1e-9]
    pv = np.array([abs(abs(np.vdot(a, b)) - 1) for i, a in enumerate(M.rays) for b in M.rays[i+1:]])
    lv = np.array([abs(abs(np.vdot(a, b)) - 1) for i, a in enumerate(M.lines) for b in M.lines[i+1:]])
    print(nm, 'm', M.m, 'rays', len(M.rays), 'lines', M.nl, 'max |<a,l>| counted zero %.2e' % zero.max(), 'min nonzero %.2e' % nz.min(),
          'min ray-pair 1-|<,>| %.2e' % pv.min(), 'min line-pair %.2e' % lv.min())
