#!/usr/bin/env python3
"""Re-test the borderline numerical cores of results/state.json whose archived minimizer is NOT on the
2m edge (active set without '2m'), plus the lowest-residual core overall, with fresh seeds and a budget
above A2's standard (300 starts x 1200 nfev, polish 8 x 30000); 2 workers.  Writes retest_borderline.json."""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from coverage_checks import STATE, tup, run_test, Pool  # noqa

if __name__ == '__main__':
    st = json.load(open(STATE))
    ci = st['core_info']
    idx = [k for k, c in enumerate(ci) if c['kind'] != 'exact' and '2m' not in (c['active'] or [])]
    out = []
    with Pool(2) as pool:
        for k in idx:
            r = run_test(pool, tup(st['cores'][k]), 300, 1200, 8, 30000, seed0=77_000_000 + 7919 * k)
            r.update({'core_index': k, 'it': ci[k]['it'], 'archived_residual2': ci[k]['residual2'],
                      'archived_active': ci[k]['active'], 'archived_state': ci[k]['state'], 'stage': ci[k].get('confirm_stage')})
            print('borderline', k, 'ok', r['ok'], 'cost %.2e (archived %.2e)' % (r['cost'], r['archived_residual2']),
                  r['active'], 'state', [round(x, 5) for x in (r['state'] or [])], '%.0fs' % r['time'], flush=True)
            out.append(r)
            json.dump(out, open(os.path.join(HERE, 'retest_borderline.json'), 'w'), indent=1)
    print('SUMMARY', len(out), 'realizable', sum(r['ok'] for r in out))
