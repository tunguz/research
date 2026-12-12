"""Timing probe: fractional POVM cover (column generation over all Bob POVMs,
G = I) for one configuration given as lib and comma-separated basis indices."""
import sys
import time
import warnings
warnings.filterwarnings('ignore')
from common import *   # noqa

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    nl = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
    t = time.time()
    alice = alice_from(lib, idx)
    tstar, done = PC.column_generation(alice, verbose=True, node_limit=nl)
    print(lib, idx, 'fractional POVM cover %.4f' % tstar, 'converged' if done else 'NOT converged',
          '%.0fs' % (time.time() - t), flush=True)
