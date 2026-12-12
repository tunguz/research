#!/usr/bin/env python3
"""Driver for the independent C8 re-check.
usage: run_c8.py CFGFILE NAME STATE SIZE SEEDS OUTJSON [RESFILE]
  STATE = I  or  W  (W = the W_G point stored in RESFILE for NAME)
Subset rule replicates the track's stated rule (critical words = words not
excludable at I, then size-|crit| random others via numpy default_rng(seed)).
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8lib as L  # noqa: E402


def main():
    cfgfile, name, state, size, seeds, outp = sys.argv[1:7]
    resfile = sys.argv[7] if len(sys.argv) > 7 else None
    size = int(size)
    seeds = [int(s) for s in seeds.split(',')]
    M = L.Model(L.load_config(cfgfile, name))
    rec = {'name': name, 'm': M.m, 'words': M.nw, 'distinct_rays': len(M.rays), 'special_lines': M.nl}
    t0 = time.time()
    # single-word excludability at I
    M.set_G(np.eye(3))
    unexc_I = [w for w in range(M.nw) if not M.feasible(M.E[w])]
    rec['unexcludable_at_I'] = unexc_I
    rec['unexcludable_at_I_words'] = [list(M.words[w]) for w in unexc_I]
    rec['sep_values_unexc_I'] = [M.sep_value(M.E[w]) for w in unexc_I]
    M.set_G(np.eye(3))
    rec['stats_I_single'] = dict(M.stats)
    print(name, 'unexcludable at I:', len(unexc_I), unexc_I, flush=True)
    if state == 'W':
        R = [json.loads(l) for l in open(resfile)]
        r = [x for x in R if x['name'] == name][0]
        G = np.array([[complex(*z) for z in row] for row in r['W_G']])
        Gn = G / np.trace(G).real
        ev = np.linalg.eigvalsh(Gn)
        rec['W_G_eigs_trace1'] = ev.tolist()
        rec['W_G_lambda_min'] = float(ev.min())
        M.set_G(G)
        unexc_W = [w for w in range(M.nw) if not M.feasible(M.E[w])]
        rec['unexcludable_at_W'] = unexc_W
        rec['max_sep_value_crit_at_W'] = max([M.sep_value(M.E[w]) for w in unexc_I], default=None)
        rec['min_sep_value_crit_at_W'] = min([M.sep_value(M.E[w]) for w in unexc_I], default=None)
        M.set_G(G)
        print(name, 'W point lambda_min', ev.min(), 'unexcludable at W:', len(unexc_W), flush=True)
    crit = unexc_I
    rec['subsets'] = []
    for sd in seeds:
        rng = np.random.default_rng(sd)
        others = [w for w in range(M.nw) if w not in crit]
        S = sorted(set(crit + [int(x) for x in rng.choice(others, size=max(0, size - len(crit)), replace=False)]))
        t = time.time()
        st0 = dict(M.stats)
        try:
            sets, nodes = L.closed_feasible_sets(M, S)
            val, mu, maxi = L.cover_lp(S, [s for s, _ in sets])
            ok = True
        except RuntimeError as e:
            val, mu, maxi, nodes, ok = None, None, [], None, False
            sets = []
        sub = {'seed': sd, 'size': len(S), 'S': S, 'complete': ok, 'closed_feasible_sets': len(sets),
               'maximal_sets': len(maxi), 'max_set_size': max((len(s) for s in maxi), default=0),
               'lp': val, 'dual_support': int((np.asarray(mu) > 1e-9).sum()) if mu is not None else None,
               'nodes': nodes, 'time': round(time.time() - t, 1),
               'stats_delta': {k: M.stats[k] - st0.get(k, 0) for k in M.stats}}
        if mu is not None:
            sub['dual_mu'] = [float(x) for x in mu]
            # sanity: dual weight of every maximal set <= 1
            sub['max_dual_set_weight'] = float(max(sum(mu[i] for i in s) for s in maxi))
        rec['subsets'].append(sub)
        print(name, state, 'seed', sd, 'size', len(S), 'lp', val, 'maxsets', len(maxi), 'maxsize', sub['max_set_size'],
              'time', sub['time'], sub['stats_delta'], flush=True)
        rec['time'] = round(time.time() - t0, 1)
        json.dump(rec, open(outp, 'w'), indent=1)
    rec['time'] = round(time.time() - t0, 1)
    rec['stats_total'] = dict(M.stats)
    json.dump(rec, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
