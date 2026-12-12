#!/usr/bin/env python3
"""Exact bookkeeping on the 144 unblocked 6-subsets (from indep_unblocked6_results.json):
max overlap |S & C| with the three unblocked (Cabello) 5-subsets, which Cabello
basis is missing, what replaces it; and how many 6-subsets of the library have
max overlap >= 4 at all (to see how special the 93 are).  Also: uniqueness of
the minimum library cover (exact enumeration of all 9-subsets of Bob bases
that cover, done by checking all C(22,9) = 497420 candidates against the
minimal clause rows).
Usage: python -B intersect_check.py OUT.json"""
import itertools, json, sys
from collections import Counter
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import indep_unblocked6 as I

here = Path(__file__).resolve().parent
res = json.load(open(here / 'indep_unblocked6_results.json'))
cab = [frozenset(c) for c in res['unblocked_5_subsets']]
recs = res['records']
out = {}
prof = Counter(); missing = Counter(); repl = Counter()
for r in recs:
    S = frozenset(r['alice'])
    ov = [len(S & c) for c in cab]
    prof[str(sorted(ov))] += 1
    if max(ov) == 4:
        c = cab[ov.index(4)]
        missing[str(sorted(c - S))] += 1
        repl[str(sorted(S - c))] += 1
out['overlap_profile_all_144'] = dict(prof)
out['non_cabello_missing_cabello_basis'] = dict(missing)
out['non_cabello_replacement_pairs'] = dict(repl)
n4 = sum(1 for S in itertools.combinations(range(22), 6)
         if max(len(set(S) & c) for c in cab) >= 4)
out['library_6_subsets_with_overlap_ge_4'] = n4
out['library_6_subsets_with_overlap_exactly_4'] = sum(
    1 for S in itertools.combinations(range(22), 6) if max(len(set(S) & c) for c in cab) == 4)

# uniqueness of the min cover (exact, exhaustive over all 9-subsets)
rays, bm, Bz = I.build_library()
perm = I.lib_check_order(rays, bm, here.parents[3] / 'attack' / 'povm' / 'verify' / 'lib_check_results.json')
bases = [bm[perm[k]] for k in range(22)]
K = I.kill_masks(rays, bases, Bz)
combos9 = np.array([sum(1 << y for y in c) for c in itertools.combinations(range(22), 9)], dtype=np.int64)
ncov = Counter()
for r in recs:
    E = I.exclusion_masks(r['alice'], K)
    rows = np.array(I.minimal_rows(sorted({int(e) for e in E})), dtype=np.int64)
    ok = np.ones(len(combos9), dtype=bool)
    for m in rows:
        ok &= (combos9 & m) != 0
    covers = combos9[ok]
    ncov[len(covers)] += 1
    # every found cover verified against all words
    for c in covers:
        assert all(int(e) & int(c) for e in E)
out['number_of_minimum_9_covers_histogram'] = {str(k): v for k, v in sorted(ncov.items())}
json.dump(out, open(sys.argv[1], 'w'), indent=1)
print(json.dumps(out, indent=1))
