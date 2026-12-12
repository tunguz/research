#!/usr/bin/env python3
"""Third exact method for the cap: enumerate EVERY subset T of the weighted words
whose generator set E(T) is not separated (the family is closed under taking
subsets, so a DFS that only extends unseparated sets reaches all of them).
Reports the number of such subsets and the maximum weight.  Uses the exact
masks of indep_ball_check.py (own code)."""
import json
import sys
sys.path.insert(0, '.')
import indep_ball_check as ic

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/cert/'
out = {}
for name in sys.argv[1:]:
    ic.main(CERT + name, None, extra_controls=False)
    elig, wts, masks, ng = ic.main.data
    n = len(wts)
    cache = {}

    def separated(E):
        r = cache.get(E)
        if r is None:
            r = any(E & ~m == 0 for m in masks)
            cache[E] = r
        return r
    count = 0
    best = 0
    maxsize = 0
    stack = [(0, (1 << ng) - 1, 0, 0)]      # (next index, E, weight, size)
    LIMIT = 20_000_000
    while stack:
        i, E, w, k = stack.pop()
        count += 1
        if count > LIMIT:
            break
        if w > best:
            best = w
        if k > maxsize:
            maxsize = k
        for j in range(i, n):
            E2 = E & elig[j]
            if not separated(E2):
                stack.append((j + 1, E2, w + wts[j], k + 1))
    out[name] = {'unseparated_subsets_including_empty': count, 'complete': count <= LIMIT,
                 'max_weight': best, 'max_size': maxsize, 'total_weight': sum(wts),
                 'six_times_cap_lt_total': 6 * best < sum(wts)}
    print(name, out[name], flush=True)
json.dump(out, open('enumerate_unseparated.json', 'w'), indent=1)
