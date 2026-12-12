#!/usr/bin/env python3
"""Do distinct-ray exact cores that resist realization get certified by Astra's metric-power
checker with coincident rays allowed once the power limit is raised?

Runs followup/check_metric_power_cores.find_obstruction(distinct_rays=False) at power limits
4, 6, 8, 10, 12, 16, 24 on the given cores (and, as a sanity check, distinct_rays=True at limit 6).

Usage: python -B coinc_power_check.py --cores 193,94 --out coinc_power_check.json
"""
import argparse
import json
import os
import sys
import time

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
from check_metric_power_cores import find_obstruction  # noqa: E402
import cegar as CG  # noqa: E402

STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cores', required=True)
    ap.add_argument('--limits', default='4,6,8,10,12,16,24')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(STATE))
    out = []
    for k in [int(c) for c in a.cores.split(',') if c]:
        C = [tuple(map(tuple, e)) for e in st['cores'][k]]
        ce, Pc, _ = CG.compress(C)
        row = {'core': k, 'settings': Pc,
               'distinct_limit6': find_obstruction(5, C, 6, True) is not None,
               'distinct_limit6_compressed': find_obstruction(Pc, ce, 6, True) is not None}
        for L in [int(x) for x in a.limits.split(',')]:
            t0 = time.time()
            r = find_obstruction(5, C, L, False)
            row['coincident_limit_%d' % L] = (r is not None, None if r is None else {kk: (list(v) if isinstance(v, tuple) else v) for kk, v in r.items()}, round(time.time() - t0, 3))
        out.append(row)
        print(json.dumps(row), flush=True)
    json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
