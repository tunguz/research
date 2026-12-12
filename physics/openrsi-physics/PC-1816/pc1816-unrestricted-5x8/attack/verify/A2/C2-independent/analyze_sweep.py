#!/usr/bin/env python3
"""Summarize the independent sweep against the track's table."""
import collections
import json
import sys

import numpy as np

P = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/sweep_free_5_1000_3000.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/sweep_summary.json'

if __name__ == '__main__':
    res = json.load(open(P))
    print('cores done:', len(res))
    summ = {}
    for src in ('4x11', '5x8'):
        rr = [o for o in res if o['source'] == src]
        if not rr:
            continue
        on2m = [o for o in rr if o['s3_over_h'] - 1 < 1e-6]
        off = [(o['index'], o['s3_over_h'], o['my_min'], o['track_min']) for o in rr if o['s3_over_h'] - 1 >= 1e-6]
        ratio = np.array([o['my_min'] / o['track_min'] for o in rr])
        reached = [o for o in rr if o['my_min'] <= 1.05 * o['track_min']]
        lower = [(o['index'], o['my_min'], o['track_min'], o['my_s'], o['active_1e-6'], o['track_active'])
                 for o in rr if o['my_min'] < 0.98 * o['track_min']]
        cls_mine = collections.Counter(tuple(sorted(set(o['active_1e-6']) & {'2m', 'triangle'})) for o in rr)
        cls_reached = collections.Counter(tuple(sorted(set(o['active_1e-6']) & {'2m', 'triangle'})) for o in reached)
        agree = sum(1 for o in reached if ('triangle' in o['active_1e-6']) == ('triangle' in o['track_active']))
        all_starts_2m = sum(1 for o in rr for v in o['start_s3_over_h'] if v - 1 < 1e-6)
        n_starts = sum(len(o['start_s3_over_h']) for o in rr)
        g23 = [o['g2/g3'] for o in rr]
        print('== %s: %d cores; best point on 2m edge (s3/h-1<1e-6): %d; off-edge: %s' % (src, len(rr), len(on2m), off))
        print('   individual starts ending on the 2m edge: %d of %d' % (all_starts_2m, n_starts))
        print('   my_min/track_min: min %.3f median %.3f max %.3g; reached within 5%%: %d' % (ratio.min(), np.median(ratio), ratio.max(), len(reached)))
        print('   my class (2m/triangle at 1e-6), all: %s ; among reached: %s' % (dict(cls_mine), dict(cls_reached)))
        print('   among reached, triangle-corner flag agrees with track: %d of %d' % (agree, len(reached)))
        print('   my minimizers g2/g3 range: %.1f .. %.1f' % (min(g23), max(g23)))
        print('   cores where my min < 0.98 x track min:', lower)
        summ[src] = {'n': len(rr), 'best_on_2m_edge': len(on2m), 'off_edge': off,
                     'starts_on_2m': [all_starts_2m, n_starts],
                     'ratio_min_median_max': [float(ratio.min()), float(np.median(ratio)), float(ratio.max())],
                     'reached_within_5pct': len(reached), 'class_all': {str(k): v for k, v in cls_mine.items()},
                     'class_reached': {str(k): v for k, v in cls_reached.items()},
                     'corner_flag_agree_reached': [agree, len(reached)], 'g23_range': [min(g23), max(g23)],
                     'lower_than_track': lower}
    json.dump(summ, open(OUT, 'w'), indent=1)
