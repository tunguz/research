#!/usr/bin/env python3
"""Core 83 (5x8): directional derivative along the triangle edge at the track's reported point,
and a free-state box-bounded TRF polish started from the track's own point (decoded)."""
import json, sys
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core, decode_track_z
TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/core83_freepolish.json'
if __name__ == '__main__':
    r = [r for r in json.load(open(TABLE))['cores'] if r['source'] == '5x8' and r['index'] == 83][0]
    c = Core(r['edges'], r['m'])
    V, s2, s3 = decode_track_z(c, r['z_best'], r['m'])
    res = c.res_V(V, s2, s3); J, Js = c.jac_V(V, s2, s3)
    g = 2 * Js.T @ res
    out = {'track_point': [s2, s3], 'F': float(res @ res), 'dF_ds2': float(g[0]), 'dF_ds3': float(g[1]),
           'dir_deriv_toward_corner_along_triangle_(+1,-1)': float(g[0] - g[1])}
    print(out)
    z0 = np.concatenate([c.pack_V(V), [s3, c.tau_of(s2, s3)]])
    for nf in (3000, 20000):
        F, z, s, nfev = c.solve_free(z0=z0.copy(), max_nfev=nf)
        out['free_polish_%d' % nf] = {'F': F, 's': [float(v) for v in s], 's3_over_h': float(s[2] / c.h),
                                      'triangle_slack': float(s[1] + s[2] - 1), 'active': c.active(s), 'nfev': nfev}
        print(nf, out['free_polish_%d' % nf])
    json.dump(out, open(OUT, 'w'), indent=1)
