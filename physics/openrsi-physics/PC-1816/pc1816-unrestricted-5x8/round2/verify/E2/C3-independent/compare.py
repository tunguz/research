#!/usr/bin/env python3
"""Compare the independent rescan (lp_scan_*.jsonl, own exact masks + HiGHS
dual simplex) with the track's scan + the round-one skeptic's scan and the
archived near list / lp_hist.  Writes compare_out.json."""
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def main():
    reps = {tuple(r) for r in json.load(open(os.path.join(ROOT, 'search/results/reps_gauss2.json')))}
    rec = {}
    for fn in (os.path.join(ROOT, 'round2/e57/seven/results/gauss2_scan.jsonl'),
               os.path.join(ROOT, 'attack/verify/C2/C3-coverage/scan_gauss2.jsonl')):
        for l in open(fn):
            r = json.loads(l)
            rec[tuple(r['idx'])] = r
    arch = json.load(open(os.path.join(ROOT, 'search/results/orbits_gauss2.json')))
    near = {tuple(x[0]): x[1] for x in arch['near']}
    mine = {}
    for k in (0, 1):
        fn = os.path.join(HERE, 'lp_scan_%d.jsonl' % k)
        if os.path.exists(fn):
            for l in open(fn):
                try:
                    r = json.loads(l)
                except Exception:
                    continue
                mine[tuple(r['idx'])] = r
    inf = float('inf')
    out = {'reps': len(reps), 'covered_by_independent_scan': len(mine & reps.keys() if False else set(mine) & reps)}
    # agreement with recorded values where both exist
    mism = []
    both = 0
    bigmis = 0
    for k, r in mine.items():
        o = rec.get(k)
        if o is None:
            continue
        if o['big'] != r['big']:
            bigmis += 1
        if o['lp'] is None:
            continue
        both += 1
        a, b = r['lp'], o['lp']
        if isinstance(a, str):
            mism.append((list(k), a, b)); continue
        if (a == inf) != (b == inf) or (a != inf and abs(a - b) > 1e-6):
            mism.append((list(k), a, b))
    out['compared_with_recorded_lp'] = both
    out['lp_mismatches_gt_1e-6'] = mism[:50]
    out['n_lp_mismatches'] = len(mism)
    out['big_mismatches'] = bigmis
    fin = {k: r['lp'] for k, r in mine.items() if not isinstance(r['lp'], str)}
    le = sorted(k for k, v in fin.items() if v <= 12.5 + 1e-6)
    out['indep_lp_le_12.5(+1e-6)'] = len(le)
    out['indep_round3_eq_12.5'] = sum(1 for v in fin.values() if v != inf and round(v, 3) == 12.5)
    out['indep_le_not_in_near'] = [list(k) for k in le if k not in near]
    out['near_not_le_indep'] = [list(k) for k in near if k in fin and fin[k] > 12.5 + 1e-6]
    out['near_covered'] = sum(1 for k in near if k in fin)
    pre = {k: r for k, r in mine.items() if r['pre']}
    out['indep_prefiltered'] = len(pre)
    pl = [r['lp'] for r in pre.values() if not isinstance(r['lp'], str)]
    out['indep_prefiltered_min_lp'] = min(pl) if pl else None
    out['indep_prefiltered_lp_le_12.5'] = [list(k) for k, r in pre.items() if not isinstance(r['lp'], str) and r['lp'] <= 12.5 + 1e-6]
    h = Counter(round(v, 3) for v in fin.values() if v != inf)
    out['indep_lp_hist_head'] = sorted(h.items())[:12]
    out['indep_inf'] = sum(1 for v in fin.values() if v == inf)
    out['indep_nonopt_status'] = [(list(k), r['lp']) for k, r in mine.items() if isinstance(r['lp'], str)][:20]
    ah = dict(arch['lp_hist'])
    nonpre = Counter(round(r['lp'], 3) for k, r in mine.items() if not r['pre'] and not isinstance(r['lp'], str) and r['lp'] != inf)
    out['archived_hist_vs_indep_nonprefiltered_first_bins'] = [(b, ah.get(b), nonpre.get(b)) for b in sorted(set(ah) | set(nonpre))[:12]]
    json.dump(out, open(os.path.join(HERE, 'compare_out.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
