"""Cross-check that my own E57 ray/base enumeration matches the archived library order
(read-only import of the archived library module, used only for this comparison)."""
import sys, json, numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import wlib
R = wlib.e57_rays(); B = wlib.e57_bases(R)
import library_sweep as LS
LS.init('e57')
ok_rays = len(R) == len(LS.RAYS) and all(abs(abs(np.vdot(np.asarray(a)/np.linalg.norm(a), b)) - 1) < 1e-9 for a, b in zip(LS.RAYS, R))
ok_bases = [tuple(x) for x in LS.BASES] == B
res = {'n_rays': len(R), 'n_bases': len(B), 'rays_match_archived_order': bool(ok_rays), 'bases_match_archived_order': bool(ok_bases)}
print(res)
json.dump(res, open('xcheck_lib.json', 'w'), indent=1)
