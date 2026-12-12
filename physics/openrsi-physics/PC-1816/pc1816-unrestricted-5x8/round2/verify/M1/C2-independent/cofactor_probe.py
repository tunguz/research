#!/usr/bin/env python3
"""A second family of zero-pattern rules beyond the metric-power closure: cofactor (2x2 minor) rules.

For settings X, Y (X == Y allowed) and an integer n, M = X^* K^n Y has inverse Y^* K^(2-n) X
(because Y Y^* = K^-1 and X^* K X = I).  By the adjugate formula,
    Y_j^* K^(2-n) X_i = 0   <=>   minor_ij(M) = M_ab M_cd - M_ad M_cb = 0,
with {a,c} = {0,1,2} - {i} and {b,d} = {0,1,2} - {j}, M_ab = X_a^* K^n Y_b.  Zero-pattern consequences:
  if Y_j^*K^(2-n)X_i = 0 and one product vanishes through a zero factor, then the other product has a zero
  factor:  (M_ab = 0 or M_cd = 0)  ->  (M_ad = 0 or M_cb = 0), and symmetrically;
  if both products have a zero factor, then Y_j^*K^(2-n)X_i = 0.
Probing as in expansion_probe.py (failed-literal probing on top of the power-unbounded closure, together
with the expansion disjunctions).  Usage: cofactor_probe.py [W] [depth] [calib_seconds]
Writes cofactor_probe_W{W}_d{depth}.json.
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from expansion_probe import Prober, TRACK, FILES  # noqa: E402


class Prober2(Prober):
    def disjunctions(self, cl):
        out = set(super().disjunctions(cl))
        rel = cl.class_rel()
        W = self.W
        P = self.P
        H = self.holds

        def M(X, Y, a, b, n):          # is X_a^* K^n Y_b known to vanish?
            return H(cl, rel, (X, a), (Y, b), n)

        for X in range(P):
            for Y in range(P):
                for n in range(-W, W + 1):
                    if abs(2 - n) > W:
                        continue
                    for i in range(3):
                        for j in range(3):
                            a, c = [t for t in range(3) if t != i]
                            b, d = [t for t in range(3) if t != j]
                            minor0 = H(cl, rel, (Y, j), (X, i), 2 - n)
                            p1 = M(X, Y, a, b, n) or M(X, Y, c, d, n)
                            p2 = M(X, Y, a, d, n) or M(X, Y, c, b, n)
                            if p1 and p2 and not minor0:
                                f = ((Y, j), (X, i), 2 - n)
                                if (Y, j) != (X, i):
                                    out.add((f, None))
                                else:
                                    out.add((None, None))
                            if minor0 and p1 and not p2:
                                d1 = ((X, a), (Y, d), n) if (X, a) != (Y, d) else None
                                d2 = ((X, c), (Y, b), n) if (X, c) != (Y, b) else None
                                out.add((d1, d2))
                            if minor0 and p2 and not p1:
                                d1 = ((X, a), (Y, b), n) if (X, a) != (Y, b) else None
                                d2 = ((X, c), (Y, d), n) if (X, c) != (Y, d) else None
                                out.add((d1, d2))
        return sorted(out, key=str)


def calibrate(seconds, W):
    from test_closure import random_config, graph_of, mpow
    rng = np.random.default_rng(11)
    st = {'runs': 0, 'false_refutations': 0, 'false_adopted_facts': 0, 'adopted_total': 0}
    t0 = time.time()
    while time.time() - t0 < seconds:
        P = int(rng.choice([3, 4, 5]))
        K, vecs = random_config(rng, P)
        edges, coinc = graph_of(vecs)
        r = Prober2(P, edges, not coinc, W).run(depth=1, time_cap=30)
        st['runs'] += 1
        if r['refuted']:
            st['false_refutations'] += 1
            continue
        for u, v, m in r['adopted']:
            a, b = vecs[tuple(u)], vecs[tuple(v)]
            val = abs(a.conj() @ mpow(K, m) @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
            st['adopted_total'] += 1
            if val > 1e-6:
                st['false_adopted_facts'] += 1
    return st


def main():
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    cal = int(sys.argv[3]) if len(sys.argv) > 3 else 120
    out = {'W': W, 'depth': depth, 'calibration': calibrate(cal, W), 'results': []}
    print('calibration', out['calibration'], flush=True)
    fn_out = os.path.join(HERE, f'cofactor_probe_W{W}_d{depth}.json')
    for fn in FILES:
        d = json.load(open(os.path.join(TRACK, fn)))
        P = d['P']
        for idx, w in enumerate(d['witnesses']):
            if 'model_edges' not in w:
                continue
            for gname in ('cover_edges', 'model_edges'):
                for distinct in (True, False):
                    E = [(tuple(u), tuple(v)) for u, v in w[gname]]
                    t = time.time()
                    r = Prober2(P, E, distinct, W).run(depth=depth, time_cap=300)
                    r.update({'file': fn, 'witness': idx, 'graph': gname, 'distinct': distinct,
                              'seconds': round(time.time() - t, 1)})
                    r['adopted'] = [[list(a), list(b), m] for a, b, m in r['adopted']]
                    out['results'].append(r)
                    print(json.dumps({k: v for k, v in r.items() if k != 'adopted'} | {'n_adopted': len(r['adopted'])},
                                     default=str), flush=True)
                    json.dump(out, open(fn_out, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
