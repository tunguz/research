#!/usr/bin/env python3
"""C3: numerical soundness control (consistency only) for c3_check.derive, the one-step rule function that
validated the 25 certificates.  On random realizable configurations (same generator as
c3_numeric_soundness.py) the true facts are collected (closure facts, all numerically verified), then
derive() is called on
   - every PROP+REL and PROP+PROP premise pair (random premise order),
   - every single self-PROP,
   - every perp-shaped 4-tuple REL{a,b}^m, REL{a,c}^(m+j), REL{d,b}^p, REL{d,c}^(p+j) with a true
     REL{b,c}^r as declared independence (random premise order), plus random 4-tuples of RELs,
and EVERY conclusion it returns is checked numerically in the configuration.

usage: c3_derive_soundness.py [--trials 300] [--seed 11] [--L 2]
"""
import itertools
import json
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3_check as C3  # noqa: E402
from c3_closure import saturate  # noqa: E402
from c3_numeric_soundness import build, herm_power  # noqa: E402


def holds(key, X, evals, U):
    if key[0] == 'R':
        lst = sorted(key[1])
        a, b = (lst[0], lst[0]) if len(lst) == 1 else (lst[0], lst[1])
        w = herm_power(evals, U, key[2]) @ X[b]
        return abs(np.vdot(X[a], w)) / (np.linalg.norm(X[a]) * np.linalg.norm(w)) < 1e-6
    (_, (a, b), k) = key
    w = herm_power(evals, U, k) @ X[b]
    return 1 - abs(np.vdot(X[a], w)) / (np.linalg.norm(X[a]) * np.linalg.norm(w)) < 1e-6


def main(argv):
    trials = int(argv[argv.index('--trials') + 1]) if '--trials' in argv else 300
    seed = int(argv[argv.index('--seed') + 1]) if '--seed' in argv else 11
    L = int(argv[argv.index('--L') + 1]) if '--L' in argv else 2
    rng = np.random.default_rng(seed)
    prng = random.Random(seed)
    st = {'configs': 0, 'calls': 0, 'conclusions_checked': 0, 'false_conclusions': 0, 'perp_calls': 0,
          'perp_conclusions': 0, 'premise_facts_false': 0}
    bad = []
    for t in range(trials):
        P = int(rng.integers(3, 5))
        evals, U, K, X = build(rng, P)
        V = sorted(X)
        edges = []
        skip = False
        for i in range(len(V)):
            for j in range(i + 1, len(V)):
                u, v = V[i], V[j]
                if u[0] == v[0]:
                    continue
                c = abs(np.vdot(X[u], X[v])) / (np.linalg.norm(X[u]) * np.linalg.norm(X[v]))
                if c < 1e-9:
                    edges.append((u, v))
                elif c < 1e-5:
                    skip = True
        if skip:
            continue
        r = saturate(P, edges, L=L)
        if r['contradiction']:
            bad.append({'trial': t, 'what': 'closure contradiction'})
            continue
        st['configs'] += 1
        rels = [C3.rel_key(*(sorted(pr) * 2)[:2], m) if len(pr) == 1 else C3.rel_key(*sorted(pr), m)
                for pr, ms in r['rel'].items() for m in ms]
        props = [C3.prop_key(a, b, k) for (a, b, k) in r['prop']]
        for f in rels + props:
            if not holds(f, X, evals, U):
                st['premise_facts_false'] += 1

        def run(prem, ind=None):
            out = C3.derive(prem, None, ind)
            st['calls'] += 1
            for ccl in out:
                st['conclusions_checked'] += 1
                if not holds(ccl, X, evals, U):
                    st['false_conclusions'] += 1
                    bad.append({'trial': t, 'prem': [str(p) for p in prem], 'ind': str(ind), 'concl': str(ccl)})
            return out
        # pairs
        for p in props:
            for q in rels:
                run([p, q] if prng.random() < 0.5 else [q, p])
            for q in props:
                run([p, q])
            if p[1][0] == p[1][1]:
                run([p])
        # perp-shaped 4-tuples
        relmap = {}
        for key in rels:
            relmap.setdefault(key[1], set()).add(key[2])
        for pair, rs in relmap.items():
            if len(pair) != 2:
                continue
            b0, c0 = sorted(pair)
            ind = C3.rel_key(b0, c0, min(rs))
            for (bb, cc) in ((b0, c0), (c0, b0)):
                for j in range(-2 * L, 2 * L + 1):
                    W = [(a, m) for a in V for m in relmap.get(frozenset((a, bb)), ())
                         if m + j in relmap.get(frozenset((a, cc)), ())]
                    for (a, m), (d, p) in itertools.combinations(W, 2):
                        prem = [C3.rel_key(a, bb, m), C3.rel_key(a, cc, m + j),
                                C3.rel_key(d, bb, p), C3.rel_key(d, cc, p + j)]
                        prng.shuffle(prem)
                        out = run(prem, ind)
                        st['perp_calls'] += 1
                        st['perp_conclusions'] += len(out)
        # random 4-tuples of true RELs with a random true REL as independence
        if len(rels) >= 5:
            for _ in range(300):
                prem = prng.sample(rels, 4)
                ind = prng.choice(rels)
                run(prem, ind)
    st['bad'] = len(bad)
    print(json.dumps(st, indent=1))
    print(json.dumps(bad[:10]))


if __name__ == '__main__':
    main(sys.argv[1:])
