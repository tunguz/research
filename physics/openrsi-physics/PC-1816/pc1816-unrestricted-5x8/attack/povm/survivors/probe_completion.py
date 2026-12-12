"""Probe: partial covers, completion tests and CEGAR for one configuration."""
import sys
import time
import warnings
warnings.filterwarnings('ignore')
from common import *   # noqa
from completion import Completion

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    k = int(sys.argv[3])
    t = time.time()
    Co = Completion(alice_from(lib, idx), realizable=True)
    print('masks', len(Co.ms), 'maximal', len(Co.masks), Co.free_stats, 'generators', Co.ng,
          '%.1fs' % (time.time() - t), flush=True)
    pcs = Co.partial_covers(k, n=5)
    for cov, ch, S in pcs:
        ok = Co.completion_test(S)
        big, comp = Co.largest_excludable(S)
        print('cover', cov, 'survivors', len(S), 'POVM completes' if ok else 'no POVM', 'largest excludable', big, comp,
              '%.1fs' % (time.time() - t), flush=True)
    r = Co.cegar(k, verbose=True, time_limit=600)
    print('CEGAR', r['status'], r['iters'], r['ncores'], r['core_sizes'], r['single_bad'], '%.0fs' % r['time'])
