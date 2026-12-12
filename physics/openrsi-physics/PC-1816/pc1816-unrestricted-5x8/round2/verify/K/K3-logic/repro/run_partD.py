#!/usr/bin/env python3
"""Re-run only part D of the track's test_bounds.py (copied unchanged into this folder)
with the same grids (Gf = 200k hemisphere / 400k sphere Fibonacci points); writes
repro/results/partD_repro.json.  Does not touch the track folder."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import test_bounds as TB
if __name__ == '__main__':
    t0 = time.time()
    Gf = TB.grids(200000, 400000)
    out = TB.part_D(Gf)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(D_meridian_coverings=out, seconds=time.time() - t0),
              open(os.path.join(HERE, 'results', 'partD_repro.json'), 'w'), indent=1, default=float)
    print('seconds', time.time() - t0)
