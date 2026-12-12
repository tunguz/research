"""Timing probe: Cabello's E57 configuration plus a sixth E57 basis."""
import sys
import time
import warnings
warnings.filterwarnings('ignore')
from common import *   # noqa

if __name__ == '__main__':
    base = [0, 10, 13, 18, 21]
    extra = [int(t) for t in sys.argv[1:]] or [1]
    for b6 in extra:
        idx = sorted(base + [b6])
        t = time.time()
        C = Config(alice_from('e57', idx))
        ms, st = projective_masks(C, realizable=False)
        t1 = time.time() - t
        mm = maximal_masks(list(ms))
        lp = lp_cover_bound(mm, len(C.words))
        t2 = time.time() - t
        k, sol = milp_min_cover(mm, len(C.words), time_limit=120)
        t3 = time.time() - t
        sizes = sorted((popcount(m) for m in mm), reverse=True)
        print(b6, idx, 'masks', len(ms), 'maximal', len(mm), 'top sizes', sizes[:8], st,
              'LP %.3f' % lp, 'min', k, 'times %.1f %.1f %.1f' % (t1, t2, t3), flush=True)
