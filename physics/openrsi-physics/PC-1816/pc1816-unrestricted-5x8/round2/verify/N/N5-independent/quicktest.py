import sys, time, json
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/N/N5-independent')
import numpy as np
import n5lib as N
if __name__ == '__main__':
    # identity checks of the two reference configurations
    al = N.library_alice('e57', [0, 10, 13, 18, 21])
    w = np.exp(2j*np.pi/3)
    axes = [np.eye(3)[k].astype(complex) for k in range(3)]
    four = [np.array([1, w, w*w]), np.array([1, 1, 1]), np.array([w*w, w, 1])]
    cab = [axes]
    for fl in [None, 2, 1, 0]:
        cab.append([np.array([-z if i == fl else z for i, z in enumerate(v)]) for v in four])
    def key(B):
        return sorted([tuple(np.round(np.outer(v, v.conj()).ravel() / np.vdot(v, v).real, 8)) for v in B])
    print('cabello match', sorted(key(B) for B in al) == sorted(key(B) for B in cab))
    al2 = N.library_alice('real2', [0, 22, 23, 24, 25])
    M = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]]) / 3
    ra = [axes]
    for s2 in (1, -1):
        for s3 in (1, -1):
            D = np.diag([1, s2, s3])
            ra.append([(D @ M)[:, k].astype(complex) for k in range(3)])
    print('real analogue match', sorted(key(B) for B in al2) == sorted(key(B) for B in ra))
    cfg = N.Cfg(al)
    print('nl', cfg.nl, 'np', len(cfg.prays), 'nw', cfg.nw)
    t = time.time()
    res = N.cg_fixed(cfg, np.eye(3), seconds=120)
    ct = res.pop('ct'); res.pop('cols')
    print(json.dumps(res), time.time() - t)
    d = np.array(ct.dists)
    print('dist histogram: <=1e-8', (d <= 1e-8).sum(), '(1e-8,1e-6]', ((d > 1e-8) & (d <= 1e-6)).sum(), '(1e-6,1e-3]', ((d > 1e-6) & (d <= 1e-3)).sum(), '>1e-3', (d > 1e-3).sum())
