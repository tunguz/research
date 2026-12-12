#!/usr/bin/env python3
"""Audit of the gauss2 rescan bookkeeping behind claim C3 (track E2).
Read-only on all inputs; writes audit_scan.json next to this script.
  1. archived orbits_gauss2.json: sum of lp_hist bins <= 12.5 versus the size
     of the near list (strict test lp <= 12.5), same run;
  2. merged rescan (round-one skeptic scan + E2 scan): coverage of
     reps_gauss2.json, duplicates, set equality {lp <= 12.5} == near list,
     the boundary set {|lp - 12.5| < 5e-4} minus near list, prefiltered/None
     counts and the lower bound nw/big on their LP;
  3. the six claimed orbits are canonical representatives, pairwise in
     distinct orbits (checked with the archived 192-element group), and not in
     the near list."""
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SIX = [(1, 9, 23, 37, 39), (1, 39, 45, 63, 68), (3, 9, 17, 19, 23), (3, 9, 17, 19, 24),
       (3, 15, 35, 38, 62), (3, 15, 36, 37, 62)]


def main():
    out = {}
    arch = json.load(open(os.path.join(ROOT, 'search/results/orbits_gauss2.json')))
    bins = [(k, v) for k, v in arch['lp_hist']]
    out['archive_lp_hist_bins_le_12.5'] = [[k, v] for k, v in bins if k <= 12.5]
    out['archive_count_round3_le_12.5'] = sum(v for k, v in bins if k <= 12.5)
    out['archive_near_size'] = len(arch['near'])
    out['archive_hist'] = arch['hist']
    out['archive_lp_hist_total'] = sum(v for k, v in bins)
    near = {tuple(x[0]): x[1] for x in arch['near']}
    out['archive_near_max_lp'] = max(near.values())
    out['archive_near_lp_counts'] = sorted(Counter(round(v, 6) for v in near.values()).items())
    reps = [tuple(r) for r in json.load(open(os.path.join(ROOT, 'search/results/reps_gauss2.json')))]
    out['reps'] = len(reps)
    out['reps_unique'] = len(set(reps))
    # merged rescan
    sk = [json.loads(l) for l in open(os.path.join(ROOT, 'attack/verify/C2/C3-coverage/scan_gauss2.jsonl'))]
    e2 = [json.loads(l) for l in open(os.path.join(ROOT, 'round2/e57/seven/results/gauss2_scan.jsonl'))]
    out['skeptic_rows'] = len(sk)
    out['e2_rows'] = len(e2)
    allr = {}
    dup_conflicts = 0
    for r in sk + e2:
        k = tuple(r['idx'])
        if k in allr:
            a, b = allr[k]['lp'], r['lp']
            if (a is None) != (b is None) or (a is not None and abs(a - b) > 1e-9):
                dup_conflicts += 1
        allr.setdefault(k, r)
    out['merged_unique'] = len(allr)
    out['e2_rows_overlapping_skeptic'] = len({tuple(r['idx']) for r in e2} & {tuple(r['idx']) for r in sk})
    out['duplicate_conflicts'] = dup_conflicts
    rs = set(reps)
    out['missing_reps'] = len(rs - set(allr))
    out['extra_non_reps'] = len(set(allr) - rs)
    lpnone = [k for k, r in allr.items() if r['lp'] is None]
    out['lp_none'] = len(lpnone)
    out['lp_none_all_prefiltered'] = all(allr[k]['prefiltered'] for k in lpnone)
    pref = [k for k, r in allr.items() if r['prefiltered']]
    out['prefiltered_total'] = len(pref)
    out['prefiltered_with_lp_known'] = sum(1 for k in pref if allr[k]['lp'] is not None)
    out['prefiltered_lp_known_min'] = min((allr[k]['lp'] for k in pref if allr[k]['lp'] is not None), default=None)
    # crude lower bound on LP for prefiltered unknowns: LP >= 243/big
    lbs = sorted((243.0 / allr[k]["big"]) if allr[k]["big"] else float("inf") for k in lpnone)
    out['lp_none_min_lower_bound_243_over_big'] = lbs[0] if lbs else None
    out['lp_none_with_lower_bound_le_12.5'] = sum(1 for x in lbs if x <= 12.5)
    out['lp_none_big_hist'] = sorted(Counter(allr[k]['big'] for k in lpnone).items())
    le = {k for k, r in allr.items() if r['lp'] is not None and r['lp'] <= 12.5}
    out['rescan_lp_le_12.5'] = len(le)
    out['rescan_le_equals_near_set'] = le == set(near)
    out['near_not_le_in_rescan'] = [list(k) for k in set(near) - le]
    out['le_not_near'] = [list(k) for k in le - set(near)]
    r3 = {k for k, r in allr.items() if r['lp'] is not None and round(r['lp'], 3) <= 12.5}
    out['rescan_round3_le_12.5'] = len(r3)
    out['rescan_round3_le_minus_near'] = sorted(list(k) for k in r3 - set(near))
    out['rescan_round3_eq_12.5'] = sum(1 for k, r in allr.items() if r['lp'] is not None and round(r['lp'], 3) == 12.5)
    bnd = sorted(k for k, r in allr.items() if r['lp'] is not None and abs(r['lp'] - 12.5) < 5e-4 and k not in near)
    out['boundary_not_near'] = [[list(k), repr(allr[k]['lp'])] for k in bnd]
    out['boundary_equals_claimed_six'] = bnd == sorted(SIX)
    # rescan values for near members vs archived values
    diffs = [abs(allr[k]['lp'] - v) for k, v in near.items() if k in allr and allr[k]['lp'] is not None]
    out['near_rescan_vs_archive_max_absdiff'] = max(diffs)
    # next LP values above 12.5 in the rescan (gap check)
    vals = sorted(r['lp'] for r in allr.values() if r['lp'] is not None and r['lp'] > 12.5 + 5e-4)
    out['smallest_lp_above_12.5005'] = vals[:5]
    out['rescan_lp_hist_le_12.5'] = sorted(Counter(round(r['lp'], 3) for r in allr.values()
                                               if r['lp'] is not None and round(r['lp'], 3) <= 12.5).items())
    # compare the full rescan histogram with the archived lp_hist (all bins)
    h = Counter(round(r['lp'], 3) for r in allr.values() if r['lp'] is not None and not r['prefiltered'])
    ah = Counter({k: v for k, v in bins})
    out['rescan_hist_nonprefiltered_equals_archive_lp_hist'] = h == ah
    if h != ah:
        dk = sorted(set(h) | set(ah))
        out['hist_diffs'] = [[k, h.get(k, 0), ah.get(k, 0)] for k in dk if h.get(k, 0) != ah.get(k, 0)][:50]
    # six: canonical reps & distinct orbits under the archived group
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import numpy as np
    import library_sweep as LS
    import orbit_sweep as OS
    LS.init('gauss2')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 4)
    out['group_order'] = int(len(perms))
    canon = {}
    for s in SIX:
        img = np.sort(perms[:, list(s)], axis=1)
        mn = min(tuple(int(t) for t in row) for row in img)
        canon[s] = mn
    out['six_are_canonical'] = all(canon[s] == s for s in SIX)
    out['six_in_reps'] = all(s in rs for s in SIX)
    out['six_distinct_orbits'] = len(set(canon.values())) == 6
    out['six_not_in_near'] = all(s not in near for s in SIX)
    out['six_rescan_lp'] = {str(list(s)): repr(allr[s]['lp']) for s in SIX}
    out['six_rescan_big_prefiltered'] = {str(list(s)): [allr[s]['big'], allr[s]['prefiltered']] for s in SIX}
    json.dump(out, open(os.path.join(HERE, 'audit_scan.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
