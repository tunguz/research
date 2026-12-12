import sys, numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS
import indep_cover as IC
for lib in ['real2', 'e57']:
    LS.init(lib)
    r = IC.library(lib); B = IC.bases(r)
    same = len(r) == len(LS.RAYS) and all(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a, b in zip(r, LS.RAYS)) and B == LS.BASES
    print(lib, len(r), len(B), 'matches track library order:', same)
