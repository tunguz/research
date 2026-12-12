#!/usr/bin/env python3
"""Stronger zero-pattern reasoning on M1's witness graphs: the expansion rule with case splits.

Expansion through a K-orthonormal setting X (sum_i X_i X_i^* = K^-1):
    v^* K^m w = sum_i (v^* K^p X_i)(X_i^* K^q w),   q = m - p + 1.
If v^*K^m w = 0 and the terms i, j vanish (each through one of its factors), then
    v^* K^p X_k = 0   or   X_k^* K^q w = 0.
This is a sound zero-pattern rule that is NOT part of B1's closure or of M1's CNF (closure_enc.py has
it only as an optional 'expand' schema, unused by sat_witness.py).

Procedure (failed-literal probing on top of the power-unbounded closure of indep_closure.py):
  repeat: enumerate all expansion disjunctions (|p|, |q| <= W) not yet satisfied; for each disjunct,
  add it as a fact and run the closure; if it is contradictory, adopt the other disjunct; if both
  are contradictory, the graph is refuted.  Optional depth 2: a disjunct is also rejected when,
  after adding it, some other disjunction has both of its disjuncts contradictory.
Every adopted fact is valid in every realization, so a refutation is a sound unrealizability proof.
Usage: expansion_probe.py [W] [depth]
Writes expansion_probe.json.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_closure import ClassClosure  # noqa: E402

TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
FILES = ['sat_witness_P5B3_d.json', 'sat_witness_P5B8_d.json', 'sat_witness_P6B7_d.json',
         'sat_witness_P7B6_d.json']


class Prober:
    def __init__(self, P, edges, distinct, W):
        self.P, self.edges, self.distinct, self.W = P, list(edges), distinct, W
        self.extra = []          # adopted facts (u, v, m)

    def closure(self, facts):
        cl = ClassClosure(self.P, self.edges, self.distinct, extended=True)
        for f in facts:
            cl.base.append(f)
        c = cl.run()
        return c, cl

    @staticmethod
    def holds(cl, rel, u, v, m):
        if u == v:
            return False          # u^*K^m u > 0
        A, pu = cl.find(u)
        B, pv = cl.find(v)
        S = rel.get((A, B), ())
        return ('*' in S) or ((pu + pv + m) in S)

    def disjunctions(self, cl):
        rel = cl.class_rel()
        V = cl.V
        W = self.W
        out = set()
        for v, w in itertools.permutations(V, 2):
            for m in range(-W, W + 1):
                if not self.holds(cl, rel, v, w, m):
                    continue
                for x in range(self.P):
                    X = [(x, i) for i in range(3)]
                    for p in range(-W, W + 1):
                        q = m - p + 1
                        if abs(q) > W:
                            continue
                        van = [self.holds(cl, rel, v, X[i], p) or self.holds(cl, rel, X[i], w, q) for i in range(3)]
                        for k in range(3):
                            i, j = [t for t in range(3) if t != k]
                            if van[i] and van[j] and not van[k]:
                                d1 = (v, X[k], p) if v != X[k] else None
                                d2 = (X[k], w, q) if w != X[k] else None
                                out.add((d1, d2))
        return sorted(out, key=str)

    def contradictory(self, facts):
        c, _ = self.closure(facts)
        return c is not None

    def run(self, depth=1, time_cap=600):
        t0 = time.time()
        rounds = 0
        stats = {'disjunction_checks': 0}
        while True:
            rounds += 1
            c, cl = self.closure(self.extra)
            if c is not None:
                return {'refuted': True, 'reason': c, 'adopted': self.extra, 'rounds': rounds, **stats}
            D = self.disjunctions(cl)
            progress = False
            for d1, d2 in D:
                if time.time() - t0 > time_cap:
                    return {'refuted': False, 'timeout': True, 'adopted': self.extra, 'rounds': rounds,
                            'n_disjunctions': len(D), **stats}
                stats['disjunction_checks'] += 1
                bad1 = d1 is None or self.contradictory(self.extra + [d1])
                bad2 = d2 is None or self.contradictory(self.extra + [d2])
                if depth >= 2:
                    if not bad1:
                        bad1 = self.depth2_bad(self.extra + [d1])
                    if not bad2:
                        bad2 = self.depth2_bad(self.extra + [d2])
                if bad1 and bad2:
                    return {'refuted': True, 'reason': {'both_disjuncts_contradictory': [d1, d2]},
                            'adopted': self.extra, 'rounds': rounds, **stats}
                if bad1:
                    self.extra.append(d2)
                    progress = True
                    break
                if bad2:
                    self.extra.append(d1)
                    progress = True
                    break
            if not progress:
                return {'refuted': False, 'adopted': self.extra, 'rounds': rounds,
                        'n_open_disjunctions': len(D), 'seconds': round(time.time() - t0, 1), **stats}

    def depth2_bad(self, facts):
        c, cl = self.closure(facts)
        if c is not None:
            return True
        for e1, e2 in self.disjunctions(cl):
            b1 = e1 is None or self.contradictory(facts + [e1])
            if not b1:
                continue
            b2 = e2 is None or self.contradictory(facts + [e2])
            if b2:
                return True
        return False


def main():
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    out = {'W': W, 'depth': depth, 'results': []}
    for fn in FILES:
        d = json.load(open(os.path.join(TRACK, fn)))
        P = d['P']
        for idx, w in enumerate(d['witnesses']):
            if 'model_edges' not in w:
                continue
            for gname in ('cover_edges', 'model_edges'):
                E = [(tuple(u), tuple(v)) for u, v in w[gname]]
                t = time.time()
                r = Prober(P, E, True, W).run(depth=depth)
                r['file'], r['witness'], r['graph'] = fn, idx, gname
                r['seconds'] = round(time.time() - t, 1)
                r['adopted'] = [[list(a), list(b), m] for a, b, m in r['adopted']]
                out['results'].append(r)
                print(json.dumps({k: v for k, v in r.items() if k != 'adopted'} | {'n_adopted': len(r['adopted'])},
                                 default=str), flush=True)
                json.dump(out, open(os.path.join(HERE, f'expansion_probe_W{W}_d{depth}.json'), 'w'), indent=1,
                          default=str)


if __name__ == '__main__':
    main()
