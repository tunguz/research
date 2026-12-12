#!/usr/bin/env python3
"""W of the nine-basis configuration: is it larger than {I/3}?  Maximum of lambda_min(G) over W, then the support
function of W in the 16 directions +-lambda_k (Gell-Mann matrices).   NUMERICAL (track N's SOCP, 19,683 words)."""
import common
import time

import numpy as np
import core

common.check_nine()
geo = core.Geo(core.alice_from('e57', common.NINE))
t0 = time.time()
r = core.solve_W(geo, objective='lmin')
print('max lambda_min(G) over W: %s %s (%.0f s)' % (r['status'], r.get('t'), time.time() - t0), flush=True)
for k, D in enumerate(core.gellmann()):
    for sg in (1, -1):
        rr = core.solve_W(geo, objective='support', D=sg * D)
        if rr['status'] in core.SOLVED:
            print('direction %d sign %+d: support %.6f, eigenvalues of the maximizer %s'
                  % (k, sg, rr['value'], np.round(np.linalg.eigvalsh(rr['G']), 4)), flush=True)
        else:
            print('direction %d sign %+d: %s' % (k, sg, rr['status']), flush=True)
