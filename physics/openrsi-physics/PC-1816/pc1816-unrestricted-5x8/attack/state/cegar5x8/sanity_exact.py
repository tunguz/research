#!/usr/bin/env python3
"""Consistency check of the exact (metric-power) cores against the region realizer.

An exact core is a contradiction under the model's distinct-ray assumption.  The region
realizer allows coincident rays, so a core whose certificate needs distinct rays may still
be realizable with two rays of different settings coinciding.  For each selected core this
runs the region test (m = 13) and reports: realized or not, least squared residual, and for
realized ones the least ray distance across settings (0 = coincident rays).

Usage: python -B sanity_exact.py results/state.json --max 40 --starts 63 --out results/sanity_exact.json
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from cegar5x8 import Tester, RR, CG, find_obstruction, Pool  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--max', type=int, default=40)
    ap.add_argument('--starts', type=int, default=63)
    ap.add_argument('--nfev', type=int, default=1200)
    ap.add_argument('--polish', type=int, default=2)
    ap.add_argument('--polish-nfev', type=int, default=8000)
    ap.add_argument('--workers', type=int, default=7)
    ap.add_argument('--m', type=int, default=13)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    sel = [(k, C, i) for k, (C, i) in enumerate(zip(st['cores'], st['core_info'])) if i['kind'] == 'exact']
    # spread the sample over the run; certificates needing distinct rays first
    sel.sort(key=lambda r: (r[2].get('exact_coincident', False), r[0]))
    sel = sel[:a.max]
    rows = []
    t0 = time.time()
    with Pool(a.workers) as pool:
        T = Tester(pool, a.workers, a.m)
        for k, C, inf in sel:
            ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in C])
            r = T.test(ce, Pc, a.starts, a.nfev, a.polish, a.polish_nfev, seed0=91_000 + 1000 * k)
            row = {'core': k, 'n_edges': len(C), 'settings': Pc, 'rule': (inf.get('certificate') or {}).get('rule'),
                   'exact_coincident': inf.get('exact_coincident'), 'realized': r['ok'], 'residual2': r['cost'],
                   'state': (r['info'] or {}).get('amplitudes_s1_1'), 'active': (r['info'] or {}).get('active')}
            if r['ok']:
                d = RR.Problem(Pc, ce, a.m).describe(r['z'], ce)
                row['min_ray_distance_across_settings'] = d['min_ray_distance_across_settings']
                row['closest_rays'] = d['closest_rays']
            rows.append(row)
            print(json.dumps(row), flush=True)
    out = {'tested': len(rows), 'realized': sum(r['realized'] for r in rows),
           'realized_with_coincident_rays': sum(r['realized'] and r.get('min_ray_distance_across_settings', 1) < 1e-6
                                                for r in rows),
           'realized_but_cert_survives_coincident': sum(r['realized'] and bool(r['exact_coincident']) for r in rows),
           'time_s': time.time() - t0, 'budget': vars(a), 'rows': rows}
    json.dump(out, open(a.out, 'w'), indent=1)
    print({k: v for k, v in out.items() if k != 'rows'})


if __name__ == '__main__':
    main()
