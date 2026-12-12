import json, time, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
rays, bases = L.load_library()
orc = L.Oracle(rays)
for idx in [(0, 1, 2, 3, 10, 12, 14), (0, 1, 4, 10, 11, 13, 15)]:
    B7 = [bases[b] for b in idx]
    t0 = time.time()
    ms = L.minimal_raysets(B7)
    print(idx, 'minimal raysets', len(ms), 'sizes', sorted(set(len(s) for s in ms)), '%.1fs' % (time.time() - t0))
    Ds = L.gellmann()
    for k in [0]:
        for sg in [1, -1]:
            t0 = time.time()
            val, G, st = L.full_W_max(orc, ms, sg * Ds[k])
            print('  k', k, 'sg', sg, 'ext %.3e' % val, st, '%.1fs' % (time.time() - t0))
