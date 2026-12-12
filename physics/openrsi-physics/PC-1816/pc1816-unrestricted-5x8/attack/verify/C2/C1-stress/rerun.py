#!/usr/bin/env python3
"""Rerun the track's column generation (cgx.column_generation_x, unchanged)
with the robust oracle, for a list of [lib, idx]; same node limit and
stop_lb as the track (8.0) so that, absent overturned verdicts, the run
reproduces the track's path.  One JSON line per configuration."""
import json
import sys
import time
import warnings
warnings.filterwarnings('ignore')
import robust_oracle as RO


def main():
    infile, out = sys.argv[1], sys.argv[2]
    stop = float(sys.argv[3]) if len(sys.argv) > 3 else 8.0
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 1200
    RO.install()
    import cgx
    from common import alice_from
    jobs = json.load(open(infile))
    done = set()
    try:
        for l in open(out):
            r = json.loads(l); done.add(tuple(r['idx']))
    except FileNotFoundError:
        pass
    with open(out, 'a') as f:
        for lib, idx in jobs:
            if tuple(idx) in done:
                continue
            RO.reset()
            t = time.time()
            res, cols, cone, C = cgx.column_generation_x(alice_from(lib, idx), node_limit=400_000,
                                                          time_limit=tl, stop_lb=stop)
            res.update({'lib': lib, 'idx': list(idx), 'oracle_stats': dict(RO.STATS),
                        'overturned_examples': [[str(e), m] for e, m in RO.OVERTURNED[:5]],
                        'wall': time.time() - t})
            f.write(json.dumps(res) + '\n'); f.flush()
            print(lib, idx, 'lb %.4f' % res['lb'], res['status'], 'iters', res['iters'], RO.STATS,
                  '%.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
