#!/usr/bin/env python3
"""Cross-check of the expansion refutation of witness 1 of sat_witness_P5B8_d.json with a second,
independent closure implementation that records justifications (B1's exact_engine.Closure, imported
read-only).  Prints the derivations:
  (T) the two vanishing expansion terms on the witness graph (no branch);
  (B1) branch  (0,1)^* K^2 (2,2) = 0      -> contradiction;
  (B2) branch  (2,2)^* K^-1 (3,2) = 0     -> contradiction.
Expansion identity (setting 2 is K-orthonormal, sum_i X_i X_i^* = K^-1), p = 2, q = -1, m = 0:
  (0,1)^* (3,2) = sum_i [(0,1)^* K^2 (2,i)] [(2,i)^* K^-1 (3,2)].
Writes trace_refutation.json.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
import exact_engine as EE  # noqa: E402

TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))


def show(cl, ids):
    out = []
    for i in ids:
        f = cl.facts[i]
        if f['type'] == 'REL':
            s = f"#{i} REL {f['a']}^* K^{f['m']} {f['b']} = 0   [{f['rule']} {f['premises']}]"
        else:
            s = f"#{i} PROP {f['a']} ~ K^{f['k']} {f['b']}   [{f['rule']} {f['premises']}]"
        if 'pair' in f:
            s += f"  perp of {f['pair']} j={f['j']} indep={f['indep']}"
        out.append(s)
    return out


def main():
    d = json.load(open(os.path.join(TRACK, 'sat_witness_P5B8_d.json')))
    w = d['witnesses'][1]
    edges = [(tuple(u), tuple(v)) for u, v in w['cover_edges']]
    res = {}
    PL = 6
    cl = EE.Closure(5, edges, distinct_rays=True, power_limit=PL)
    c = cl.saturate(max_rounds=200)
    res['base_contradiction'] = c
    v, wv = (0, 1), (3, 2)
    terms = {}
    for i in range(3):
        X = (2, i)
        r1 = cl.rel.get((v, X, 2))
        r2 = cl.rel.get((X, wv, -1))
        terms[str(X)] = {'(0,1)^*K^2 X': r1, 'X^*K^-1 (3,2)': r2}
    res['terms'] = terms
    need = set()
    for t in terms.values():
        for r in t.values():
            if r is not None:
                need |= set(cl.needed([r]))
    res['term_derivations'] = show(cl, sorted(need))
    res['edge_(0,1)(3,2)_present'] = ((0, 1), (3, 2)) in edges
    for name, (a, b, m) in (('branch1', ((0, 1), (2, 2), 2)), ('branch2', ((2, 2), (3, 2), -1))):
        cl2 = EE.Closure(5, edges, distinct_rays=True, power_limit=PL)
        cl2.add_rel(a, b, m, 'branch_assumption', [])
        c2 = cl2.saturate(max_rounds=200)
        rec = {'contradiction': c2}
        if c2 is not None:
            rec['derivation'] = show(cl2, cl2.needed(EE.contra_roots(c2)))
        # also without distinct rays
        cl3 = EE.Closure(5, edges, distinct_rays=False, power_limit=PL)
        cl3.add_rel(a, b, m, 'branch_assumption', [])
        rec['contradiction_without_distinct'] = cl3.saturate(max_rounds=200)
        res[name] = rec
    for k, val in res.items():
        if isinstance(val, list):
            print(k)
            for s in val:
                print('   ', s)
        elif isinstance(val, dict) and 'derivation' in val:
            print(k, 'contradiction', val['contradiction'], 'without distinct:', val['contradiction_without_distinct'])
            for s in val['derivation']:
                print('   ', s)
        else:
            print(k, val)
    json.dump(res, open(os.path.join(HERE, 'trace_refutation.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
