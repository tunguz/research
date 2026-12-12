#!/usr/bin/env python3
"""Independent metric-power closure engine with proof extraction (verifier A3/C2-independent).

Written from scratch (does not import followup/check_metric_power_cores.py).

Objects: one nonzero vector v_a in C^3 per vertex a = (x, i)  (x = Alice setting, i = outcome).
K: Hermitian positive definite (the inverse Schmidt metric G^-1 of the steering picture).
Facts:
  O(a,b,e):  v_a^H K^e v_b = 0                (symmetric in a, b)
  P(a,b,k):  v_a = lam K^k v_b with lam != 0  (a parallel to K^k b)
Axioms:
  AX_SELF  P(a,a,0)
  AX_SET   O(a,b,1) for distinct a, b of one setting (steered basis is K-orthogonal)
  AX_EDGE  O(a,b,0) for each input edge (cross-setting ordinary orthogonality)
Rules:
  SYM    P(a,b,k)                       => P(b,a,-k)
  TRANS  P(a,b,k), O(b,c,q)             => O(a,c,q-k)
  COMP   P(a,b,k), P(b,c,l)             => P(a,c,k+l)
  PERP   O(a,b,m), O(a,c,n), O(d,b,p), O(d,c,p+n-m), IND(b,c,n-m)  => P(a,d,p-m)
         IND(b,c,t) (v_b and K^t v_c independent) is justified either by a fact O(b,c,r)
         (any r), or, in distinct-ray mode only, by t == 0 and b != c.
Contradictions:
  POS    O(a,b,m), P(a,b,k)   (=> v_b^H K^(m+k) v_b = 0, impossible)
  DIST   P(a,b,0) with a != b (distinct-ray mode only)
Truncation: facts with |exponent| > L are not recorded (sound; affects completeness only).

The closure is computed by synchronous rounds over a snapshot (a different schedule from
the followup checker, which updates in place); the least fixpoint is schedule independent.
"""
from collections import defaultdict


def okey(a, b):
    return (a, b) if a <= b else (b, a)


class Closure:
    def __init__(self, nsettings, edges, L, distinct, stop_at_contradiction=True):
        self.P = nsettings
        self.n = 3 * nsettings
        self.L = L
        self.distinct = distinct
        self.stop = stop_at_contradiction
        self.facts = []          # dicts: kind, a, b, e, rule, prem, inst
        self.O = {}              # okey -> {e: fid}
        self.Pf = {}             # (a, b) directed -> {k: fid}
        self.contra = None
        self.rounds = 0
        self.edges = [(self.vid(u), self.vid(v)) for u, v in edges]
        for (a, b) in self.edges:
            if a == b or a // 3 == b // 3:
                raise ValueError('bad edge %r' % ((a, b),))
        for a in range(self.n):
            self._addP(a, a, 0, 'AX_SELF', (), {'a': a})
        for x in range(self.P):
            for i in range(3):
                for j in range(i + 1, 3):
                    a, b = 3 * x + i, 3 * x + j
                    self._addO(a, b, 1, 'AX_SET', (), {'a': a, 'b': b})
        for (a, b) in self.edges:
            self._addO(a, b, 0, 'AX_EDGE', (), {'a': a, 'b': b})

    @staticmethod
    def vid(u):
        x, i = u
        return 3 * int(x) + int(i)

    @staticmethod
    def vname(a):
        return [a // 3, a % 3]

    def _addO(self, a, b, e, rule, prem, inst):
        if abs(e) > self.L:
            return False
        key = okey(a, b)
        d = self.O.setdefault(key, {})
        if e in d:
            return False
        fid = len(self.facts)
        self.facts.append({'kind': 'O', 'a': key[0], 'b': key[1], 'e': e, 'rule': rule,
                           'prem': tuple(prem), 'inst': inst})
        d[e] = fid
        return True

    def _addP(self, a, b, k, rule, prem, inst):
        if abs(k) > self.L:
            return False
        d = self.Pf.setdefault((a, b), {})
        if k in d:
            return False
        fid = len(self.facts)
        self.facts.append({'kind': 'P', 'a': a, 'b': b, 'e': k, 'rule': rule,
                           'prem': tuple(prem), 'inst': inst})
        d[k] = fid
        self._addP(b, a, -k, 'SYM', (fid,), {'a': a, 'b': b, 'k': k})
        return True

    def find_contradiction(self):
        for (a, b), d in self.Pf.items():
            if not d:
                continue
            Od = self.O.get(okey(a, b))
            if Od:
                k = min(d, key=abs)
                m = min(Od, key=abs)
                return {'rule': 'POS', 'prem': (Od[m], d[k]), 'inst': {'a': a, 'b': b, 'm': m, 'k': k}}
        if self.distinct:
            for (a, b), d in self.Pf.items():
                if a != b and 0 in d:
                    return {'rule': 'DIST', 'prem': (d[0],), 'inst': {'a': a, 'b': b}}
        return None

    def one_round(self):
        Osnap = {key: dict(d) for key, d in self.O.items() if d}
        Psnap = {key: dict(d) for key, d in self.Pf.items() if d}
        Oadj = defaultdict(list)       # b -> [(c, q, fid)] meaning O(b,c,q)
        for (x, y), d in Osnap.items():
            for e, f in d.items():
                Oadj[x].append((y, e, f))
                if x != y:
                    Oadj[y].append((x, e, f))
        Pout = defaultdict(list)       # a -> [(b, k, fid)] meaning P(a,b,k)
        for (a, b), d in Psnap.items():
            for k, f in d.items():
                Pout[a].append((b, k, f))
        cand = []
        # TRANS and COMP
        for (a, b), d in Psnap.items():
            for k, f in d.items():
                if a == b and k == 0:
                    continue
                for (c, q, g) in Oadj[b]:
                    cand.append(('O', a, c, q - k, 'TRANS', (f, g), {'a': a, 'b': b, 'c': c, 'k': k, 'q': q}))
                for (c, l, g) in Pout[b]:
                    if b == c and l == 0:
                        continue
                    cand.append(('P', a, c, k + l, 'COMP', (f, g), {'a': a, 'b': b, 'c': c, 'k': k, 'l': l}))
        # PERP
        n = self.n
        for b in range(n):
            for c in range(b + 1, n):
                wit = Osnap.get((b, c))
                r = min(wit, key=abs) if wit else None
                groups = defaultdict(list)
                for a in range(n):
                    Ob = Osnap.get(okey(a, b))
                    Oc = Osnap.get(okey(a, c))
                    if not Ob or not Oc:
                        continue
                    for m, f1 in Ob.items():
                        for nn, f2 in Oc.items():
                            t = nn - m
                            if r is not None or (self.distinct and t == 0):
                                groups[t].append((a, m, nn, f1, f2))
                for t, hits in groups.items():
                    for i1 in range(len(hits)):
                        a, m, nn, f1, f2 = hits[i1]
                        for i2 in range(i1 + 1, len(hits)):
                            d_, p, p2, g1, g2 = hits[i2]
                            if r is not None:
                                prem = (f1, f2, g1, g2, wit[r])
                                ind = 'orth'
                            else:
                                prem = (f1, f2, g1, g2)
                                ind = 'distinct'
                            inst = {'a': a, 'b': b, 'c': c, 'd': d_, 'm': m, 'n': nn, 'p': p, 'p2': p2,
                                    'ind': ind, 'r': r}
                            cand.append(('P', a, d_, p - m, 'PERP', prem, inst))
        added = 0
        for kind, a, b, e, rule, prem, inst in cand:
            if kind == 'O':
                added += self._addO(a, b, e, rule, prem, inst)
            else:
                added += self._addP(a, b, e, rule, prem, inst)
        self.rounds += 1
        return added

    def run(self, max_rounds=10 ** 6):
        self.contra = self.find_contradiction()
        if self.contra is not None and self.stop:
            return self.contra
        while self.rounds < max_rounds:
            added = self.one_round()
            c = self.find_contradiction()
            if c is not None and self.contra is None:
                self.contra = c
            if self.contra is not None and self.stop:
                return self.contra
            if not added:
                break
        return self.contra

    def has_O(self, a, b, e):
        return e in self.O.get(okey(a, b), {})

    def has_P(self, a, b, k):
        return k in self.Pf.get((a, b), {})

    def proof(self):
        """Backward slice of the contradiction, as a self-describing list of steps."""
        if self.contra is None:
            return None
        need = set()
        stack = list(self.contra['prem'])
        while stack:
            f = stack.pop()
            if f in need:
                continue
            need.add(f)
            stack.extend(self.facts[f]['prem'])
        order = sorted(need)
        idx = {f: i for i, f in enumerate(order)}
        V = self.vname

        def conv_inst(inst):
            out = {}
            for k, v in inst.items():
                if k in ('a', 'b', 'c', 'd'):
                    out[k] = V(v)
                else:
                    out[k] = v
            return out
        steps = []
        for f in order:
            F = self.facts[f]
            steps.append({'kind': F['kind'], 'a': V(F['a']), 'b': V(F['b']), 'e': F['e'], 'rule': F['rule'],
                          'prem': [idx[p] for p in F['prem']], 'inst': conv_inst(F['inst'])})
        final = {'rule': self.contra['rule'], 'prem': [idx[p] for p in self.contra['prem']],
                 'inst': conv_inst(self.contra['inst'])}
        maxexp = max([abs(s['e']) for s in steps] + [0])
        return {'steps': steps, 'contradiction': final, 'max_abs_exponent': maxexp,
                'uses_distinct': any(s['rule'] == 'PERP' and s['inst']['ind'] == 'distinct' for s in steps)
                or final['rule'] == 'DIST'}


def certify(nsettings, edges, L, distinct, want_proof=False):
    C = Closure(nsettings, edges, L, distinct)
    c = C.run()
    if c is None:
        return (False, None) if want_proof else False
    return (True, C.proof()) if want_proof else True
