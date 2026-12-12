#!/usr/bin/env python3
"""Supplementary checks for C1-cap (uses cap_audit.py from this folder).

  * brute-force counts of unseparated collections of weight 1..4 (separate code
    path from the DFS profile) for 13 and 6 seeds;
  * cap as a function of the seed prefix SEEDS[:k], k = 1..13, and with each single
    seed left out (shows which seeds matter, i.e. that the negative control is
    meaningful and not an artefact of a particular truncation);
  * Astra's own DP (imported, read-only) on the same seed subsets, for agreement.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cap_audit as C  # noqa: E402

sys.path.insert(0, str(C.FOLLOWUP))
import verify_real_analogue as V  # noqa: E402


def astra_cap(seeds):
    try:
        r = V.verify(tuple(seeds))
        return r['max_unseparated_weight']
    except AssertionError as e:
        msg = str(e)
        return msg


def dp_cap(sep):
    """Max weight of an unseparated collection: DP keyed by eligible set (own code)."""
    states = {frozenset(C.SPACES): 0}
    for j in range(len(C.WORDS)):
        new = {}
        for E, w in states.items():
            E2 = E & C.ELIG[j]
            if sep(E2):
                continue
            w2 = w + C.WT[j]
            if w2 > max(states.get(E2, -1), new.get(E2, -1)):
                new[E2] = w2
        states.update(new)
    return max(states.values()), len(states)


def my_cap(seeds, dfs=False):
    forms, psd_sets, maximal = C.certificate(seeds)
    sep = C.Sep(maximal)
    cap, nstates = dp_cap(sep)
    res = {'dp_cap': cap, 'dp_states': nstates}
    if dfs and cap <= 6:
        prof, best = C.profile(sep)
        res['dfs_cap'] = best[0]
        res['dfs_profile'] = prof
    return res


def main():
    out = {}
    for label, seeds in (('all13', C.SEEDS), ('first6', C.SEEDS[:6])):
        forms, psd_sets, maximal = C.certificate(seeds)
        sep = C.Sep(maximal)
        out[label + '_bruteforce_unseparated_by_exact_weight'] = {
            w: C.weight_exact(sep, w)[1] for w in (1, 2, 3, 4)}
    print('bruteforce done', file=sys.stderr, flush=True)
    prefix = {}
    for k in range(13, 0, -1):
        r = my_cap(C.SEEDS[:k], dfs=(k >= 6))
        r['astra'] = astra_cap(C.SEEDS[:k])
        prefix[k] = r
        print('prefix', k, r['dp_cap'], r['astra'], file=sys.stderr, flush=True)
    out['prefix_caps'] = prefix
    loo = {}
    for i in range(13):
        seeds = C.SEEDS[:i] + C.SEEDS[i + 1:]
        r = my_cap(seeds, dfs=True)
        r.pop('dfs_profile', None)
        r['astra'] = astra_cap(seeds)
        loo[i + 1] = r
        print('loo', i + 1, r['dp_cap'], r['astra'], file=sys.stderr, flush=True)
    out['leave_one_out_caps'] = loo
    print(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
