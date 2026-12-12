#!/usr/bin/env python3
"""Independent re-implementation (written from the mathematical rule statement, not from
followup/check_metric_power_cores.py) of the 'metric-power propagation' closure.

Model: vertices v = (x, i), x an Alice setting, i in {0,1,2}; each vertex is a NONZERO vector
in C^3; K is Hermitian positive definite.  Axioms:
    Par(v, v, 0)                         v = K^0 v
    Orth(u, v, 1)  u != v same setting   u^* K v = 0   (K-orthogonality inside a setting)
    Orth(u, v, 0)  for each input edge   u^* v = 0
Facts: Orth(a,b,m): a^* K^m b = 0 (symmetric);  Par(a,b,k): a = lambda K^k b, lambda != 0.
Rules (all sound for K > 0, nonzero vectors):
  R1  Par(a,b,k) & Orth(b,c,q)  => Orth(a,c,q-k)
  R2  Par(a,b,k) & Par(b,c,l)   => Par(a,c,k+l)
  R3  Orth(a,b,m) & Orth(a,c,n) & Orth(d,b,p) & Orth(d,c,p+n-m) & Indep(b, K^(n-m) c)
                                 => Par(a,d,p-m)
      (K^m a and K^p d both lie in the 1-dim complement of span{b, K^(n-m) c})
      Indep is established iff  some Orth(b,c,r) is known  [b = mu K^j c would give
      c^* K^(j+r) c = 0], or (distinct-ray mode and n == m and b != c).
Contradictions:
  positivity: Orth(a,b,m) & Par(a,b,k)   => b^* K^(m+k) b = 0, impossible
  distinct  : (distinct mode) Par(a,b,0) with a != b.
Exponents are kept only if |e| <= L (power limit).  All rules are monotone, so the closure
(least fixpoint) is unique; it is computed here by a semi-naive worklist, and contradictions
are evaluated on the complete closure.  Each fact stores one justification so that a
certificate (derivation tree) can be printed and re-checked by verify_trace().
"""
import json
import sys as _s
_s.setrecursionlimit(1000000)
import sys
from collections import defaultdict, deque


class Closure:
    def __init__(self, P, edges, L=4, distinct=True):
        self.P, self.L, self.distinct = P, L, distinct
        self.n = 3 * P
        self.O = defaultdict(set)    # (a,b) -> {m}
        self.Pa = defaultdict(set)   # (a,b) -> {k}
        self.just = {}               # fact -> justification
        self.queue = deque()
        n = self.n
        for v in range(n):
            self._add(('P', v, v, 0), ('axiom-self',))
        for x in range(P):
            for i in range(3):
                for j in range(i + 1, 3):
                    self._add(('O', 3 * x + i, 3 * x + j, 1), ('axiom-setting',))
        for (x, i), (y, j) in edges:
            u, v = 3 * x + i, 3 * y + j
            if u == v or not (0 <= u < n and 0 <= v < n):
                raise ValueError('bad edge')
            self._add(('O', u, v, 0), ('axiom-edge',))

    # canonical storage: Orth stored both orientations, Par stored both with opposite sign
    def _has(self, f):
        t, a, b, e = f
        return e in (self.O if t == 'O' else self.Pa)[(a, b)]

    def _add(self, f, why):
        t, a, b, e = f
        if abs(e) > self.L or self._has(f):
            return
        if t == 'O':
            self.O[(a, b)].add(e)
            self.O[(b, a)].add(e)
            self.just[('O', a, b, e)] = why
            self.just.setdefault(('O', b, a, e), ('sym', ('O', a, b, e)))
        else:
            self.Pa[(a, b)].add(e)
            self.Pa[(b, a)].add(-e)
            self.just[('P', a, b, e)] = why
            self.just.setdefault(('P', b, a, -e), ('inv', ('P', a, b, e)))
        self.queue.append(f)

    def _contra_pair(self, a, b):
        if self.Pa[(a, b)] and self.O[(a, b)]:
            return ('positivity', ('O', a, b, min(self.O[(a, b)])), ('P', a, b, min(self.Pa[(a, b)])))
        if self.distinct and a != b and 0 in self.Pa[(a, b)]:
            return ('distinct', ('P', a, b, 0))
        return None

    def run(self):
        """Semi-naive closure: R1/R2 driven by a fact queue; R3 batched over 'dirty' pairs.
        Stops as soon as a contradiction is present (verdict = closure has a contradiction)."""
        n = self.n
        self.found = None
        dirty = set((min(u, v), max(u, v)) for u in range(n) for v in range(n) if u != v)
        while True:
            while self.queue:
                f = self.queue.popleft()
                t, a, b, e = f
                c0 = self._contra_pair(a, b)
                if c0 is not None:
                    self.found = c0
                    return self
                if t == 'P':
                    for (p, q, k) in ((a, b, e), (b, a, -e)):
                        for c in range(n):
                            for r in list(self.O[(q, c)]):
                                self._add(('O', p, c, r - k), ('R1', ('P', p, q, k), ('O', q, c, r)))
                            for l in list(self.Pa[(q, c)]):
                                self._add(('P', p, c, k + l), ('R2', ('P', p, q, k), ('P', q, c, l)))
                        for z in range(n):
                            for j in list(self.Pa[(z, p)]):
                                self._add(('P', z, q, j + k), ('R2', ('P', z, p, j), ('P', p, q, k)))
                else:
                    for (p, q) in ((a, b), (b, a)):
                        for z in range(n):
                            for k in list(self.Pa[(z, p)]):
                                self._add(('O', z, q, e - k), ('R1', ('P', z, p, k), ('O', p, q, e)))
                    for w in (a, b):
                        for c in range(n):
                            if c != w:
                                dirty.add((min(w, c), max(w, c)))
            if not dirty:
                break
            todo, dirty = dirty, set()
            for (bb, cc) in sorted(todo):
                self._r3(bb, cc)
        # final full check on the complete closure
        for (a, b) in list(self.Pa.keys()):
            c0 = self._contra_pair(a, b)
            if c0 is not None:
                self.found = c0
                break
        return self

    def _r3(self, b, c):
        n = self.n
        indep_any = len(self.O[(b, c)]) > 0
        groups = defaultdict(list)
        for a in range(n):
            for m in self.O[(a, b)]:
                for nn in self.O[(a, c)]:
                    if indep_any or (self.distinct and m == nn):
                        groups[nn - m].append((a, m, nn))
        for diff, hits in groups.items():
            if len(hits) < 2:
                continue
            if indep_any:
                r = min(self.O[(b, c)])
                ind = ('indep-orth', ('O', b, c, r))
            else:
                ind = ('indep-distinct',)
            for i1 in range(len(hits)):
                a, m, nn = hits[i1]
                for i2 in range(i1 + 1, len(hits)):
                    d, p, pn = hits[i2]
                    self._add(('P', a, d, p - m),
                              ('R3', ('O', a, b, m), ('O', a, c, nn), ('O', d, b, p), ('O', d, c, pn), ind))

    def contradictions(self):
        if getattr(self, 'found', None) is not None:
            return [self.found]
        out = []
        for (a, b), ks in self.Pa.items():
            ms = self.O[(a, b)]
            for k in ks:
                for m in ms:
                    out.append(('positivity', ('O', a, b, m), ('P', a, b, k)))
            if self.distinct and a != b and 0 in ks:
                out.append(('distinct', ('P', a, b, 0)))
        return out


def verify_trace(cl, fact, P, edges, L, distinct, seen=None):
    """Re-check (separately from the closure loop) that `fact` follows from axioms by the rules."""
    if seen is None:
        seen = {}
    if fact in seen:
        return seen[fact]
    t, a, b, e = fact
    assert abs(e) <= L
    why = cl.just[fact]
    kind = why[0]
    ok = False
    if kind == 'axiom-self':
        ok = (t == 'P' and a == b and e == 0)
    elif kind == 'axiom-setting':
        ok = (t == 'O' and e == 1 and a != b and a // 3 == b // 3)
    elif kind == 'axiom-edge':
        es = {(3 * x + i, 3 * y + j) for (x, i), (y, j) in edges}
        ok = (t == 'O' and e == 0 and ((a, b) in es or (b, a) in es))
    elif kind == 'sym':
        g = why[1]
        ok = (t == 'O' and g == ('O', b, a, e)) and verify_trace(cl, g, P, edges, L, distinct, seen)
    elif kind == 'inv':
        g = why[1]
        ok = (t == 'P' and g == ('P', b, a, -e)) and verify_trace(cl, g, P, edges, L, distinct, seen)
    elif kind == 'R1':
        (_, p, q, k), (_, q2, c, r) = why[1], why[2]
        ok = (t == 'O' and q == q2 and p == a and c == b and e == r - k)
        ok = ok and verify_trace(cl, why[1], P, edges, L, distinct, seen) and verify_trace(cl, why[2], P, edges, L, distinct, seen)
    elif kind == 'R2':
        (_, p, q, k), (_, q2, c, l) = why[1], why[2]
        ok = (t == 'P' and q == q2 and p == a and c == b and e == k + l)
        ok = ok and verify_trace(cl, why[1], P, edges, L, distinct, seen) and verify_trace(cl, why[2], P, edges, L, distinct, seen)
    elif kind == 'R3':
        f1, f2, f3, f4, ind = why[1:]
        (_, a1, b1, m), (_, a2, c1, nn), (_, d1, b2, p), (_, d2, c2, pn) = f1, f2, f3, f4
        ok = (t == 'P' and a1 == a2 == a and d1 == d2 == b and b1 == b2 and c1 == c2 and b1 != c1
              and pn - p == nn - m and e == p - m)
        if ind[0] == 'indep-orth':
            g = ind[1]
            ok = ok and g[0] == 'O' and {g[1], g[2]} == {b1, c1} and verify_trace(cl, g, P, edges, L, distinct, seen)
        else:
            ok = ok and distinct and m == nn
        for g in (f1, f2, f3, f4):
            ok = ok and verify_trace(cl, g, P, edges, L, distinct, seen)
    seen[fact] = ok
    return ok


def run_file(path, P, L=4):
    cores = json.load(open(path))['cores']
    res = {}
    import time
    for k, core in enumerate(cores):
        t0 = time.time()
        row = {}
        for mode, distinct in (('distinct', True), ('coincident', False)):
            cl = Closure(P, core, L, distinct).run()
            cons = cl.contradictions()
            verified = None
            if cons:
                c0 = cons[0]
                verified = all(verify_trace(cl, f, P, core, L, distinct) for f in c0[1:])
            row[mode] = {'certified': bool(cons), 'n_contradictions': len(cons),
                         'first': [str(x) for x in cons[0]] if cons else None,
                         'trace_verified': verified,
                         'n_facts': sum(map(len, cl.O.values())) + sum(map(len, cl.Pa.values()))}
        res[k] = row
        print(f'  core {k}: dist={row["distinct"]["certified"]} coinc={row["coincident"]["certified"]} '
              f'({time.time()-t0:.2f}s)', flush=True)
    return res


if __name__ == '__main__':
    import os
    base = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../nonmax/results'))
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    out = {}
    tags = sys.argv[2].split(',') if len(sys.argv) > 2 else ['P4B11', 'B8']
    for tag, P in [(t, {'P4B11': 4, 'B8': 5}[t]) for t in tags]:
        r = run_file(os.path.join(base, f'cegar_{tag}_state.json'), P, L)
        d = sorted(k for k, v in r.items() if v['distinct']['certified'])
        c = sorted(k for k, v in r.items() if v['coincident']['certified'])
        tv = all(v[m]['trace_verified'] for v in r.values() for m in ('distinct', 'coincident')
                 if v[m]['certified'])
        print(f'{tag} L={L}: cores {len(r)}; distinct-ray certified {len(d)} {d}; '
              f'coincident-allowed certified {len(c)} {c}; all traces re-verified: {tv}', flush=True)
        out[tag] = {'power_limit': L, 'n_cores': len(r), 'distinct_certified': d, 'coincident_certified': c,
                    'all_traces_verified': tv, 'per_core': r}
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'mp_closure_L{L}_{"_".join(tags)}.json'), 'w'),
              indent=1)
