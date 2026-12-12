#!/usr/bin/env python3
"""C4 stress test (verifier): rerun the "k projective + 1 POVM" CEGAR on the 5
Cabello-type E57 six-basis orbits with CONSERVATIVE projective masks (every
free triple counted as realizable; removes the dependence on the numerical
free-basis realizability check), from scratch (no stored cores), and a
positive control (k=8 with realizable masks must be 'found' since the minimum
projective cover is 9).  Imports the track's code read-only."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
os.makedirs(OUT, exist_ok=True)

def main():
    from common import alice_from, popcount
    from completion import Completion
    cab = [[1, 4, 10, 13, 18, 21], [1, 4, 11, 14, 16, 19], [0, 1, 10, 13, 18, 21],
           [0, 10, 11, 13, 18, 21], [0, 10, 11, 12, 16, 19]]
    mode = sys.argv[1] if len(sys.argv) > 1 else 'cons'
    fn = os.path.join(OUT, 'cegar_%s.jsonl' % mode)
    done = set()
    if os.path.exists(fn):
        for l in open(fn):
            r = json.loads(l); done.add((tuple(r['idx']), r['k']))
    if mode == 'cons':
        todo = [(idx, 6, False) for idx in cab]
    else:  # positive controls
        todo = [([0, 1, 10, 13, 18, 21], 8, True), ([1, 4, 10, 13, 18, 21], 8, True),
                ([0, 1, 10, 13, 18, 21], 7, True)]
    for idx, k, real in todo:
        if (tuple(idx), k) in done:
            continue
        t = time.time()
        Co = Completion(alice_from('e57', idx), realizable=real)
        tinit = time.time() - t
        r = Co.cegar(k, time_limit=900, verbose=True)
        rec = {'idx': idx, 'k': k, 'realizable_masks': real, 'nmax': len(Co.masks),
               'free_stats': Co.free_stats, 'status': r['status'], 'iters': r['iters'],
               'ncores': r['ncores'], 'core_sizes': r['core_sizes'], 'single_bad': r['single_bad'],
               'cegar_time': r['time'], 'init_time': tinit, 'cores': r['cores']}
        if r['solution'] is not None:
            ch = r['solution']['chosen']
            rec['solution'] = {'survivors': r['solution']['survivors'],
                               'kinds': [Co.ms[Co.masks[j]][0] for j in ch],
                               'masks': [hex(Co.masks[j]) for j in ch]}
        with open(fn, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print('DONE', idx, k, real, r['status'], r['iters'], r['ncores'], r['core_sizes'],
              '%.0fs' % (time.time() - t), flush=True)

if __name__ == '__main__':
    main()
