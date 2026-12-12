#!/usr/bin/env python3
"""Metric-power propagation with case splits on linear independence (exact).

Base rules: identical to followup/check_metric_power_cores.py (find_obstruction):
facts  a^* K^m b = 0  ('orthogonal[a,b] contains m') and  a ∝ K^k b  ('parallel');
same-setting pairs give m = 1, edges m = 0; positivity of every power of K (> 0 definite)
and, optionally, globally distinct rays give contradictions; parallel facts propagate;
and if K^m a and K^p d are both perpendicular to b and K^delta c, with b and K^delta c
linearly independent, then a ∝ K^(p-m) d (unique common perpendicular in C^3).

The base checker applies the last rule only when independence is known: delta = 0 with
distinct rays, or some b^* K^r c = 0 already derived.  Here, when a rule application is
blocked only by unknown independence of b and K^delta c, we may SPLIT:
   case A: b ∝ K^delta c          (add the parallel fact),
   case B: b, K^delta c independent (allow the rule for this (b, c, delta)).
The two cases are exhaustive (b, c nonzero), so a graph is unrealizable if every leaf of
the case tree ends in a contradiction.  Depth-limited; a False answer decides nothing.
"""
from collections import defaultdict
from itertools import combinations, product


class St:
    __slots__ = ('orth', 'par', 'indep')

    def __init__(self):
        self.orth = defaultdict(set)
        self.par = defaultdict(set)
        self.indep = set()

    def copy(self):
        s = St()
        for k, v in self.orth.items():
            if v:
                s.orth[k] = set(v)
        for k, v in self.par.items():
            if v:
                s.par[k] = set(v)
        s.indep = set(self.indep)
        return s


def _initial(settings, edges, L):
    V = list(product(range(settings), range(3)))
    s = St()
    for a in V:
        s.par[a, a].add(0)
    for a, b in combinations(V, 2):
        if a[0] == b[0]:
            s.orth[a, b].add(1)
            s.orth[b, a].add(1)
    for u, v in edges:
        a, b = tuple(u), tuple(v)
        s.orth[a, b].add(0)
        s.orth[b, a].add(0)
    return V, s


def _propagate(V, s, L, distinct):
    """Closure under the base rules (+ s.indep).  Returns ('contra', info) or ('open', blocked)
    where blocked = list of (b, c, delta) whose rule application waits on independence."""

    def add_o(a, b, m):
        if abs(m) <= L and m not in s.orth[a, b]:
            s.orth[a, b].add(m)
            s.orth[b, a].add(m)
            return True
        return False

    def add_p(a, b, k):
        if abs(k) <= L and k not in s.par[a, b]:
            s.par[a, b].add(k)
            s.par[b, a].add(-k)
            return True
        return False

    while True:
        changed = False
        for a, b in product(V, repeat=2):
            po, sh = s.orth.get((a, b)), s.par.get((a, b))
            if po and sh:
                return 'contra', {'rule': 'positivity', 'a': a, 'b': b, 'm': min(po), 'k': min(sh)}
            if distinct and a != b and sh and 0 in sh:
                return 'contra', {'rule': 'distinct_rays', 'a': a, 'b': b}
        for a, b in product(V, repeat=2):
            for k in sorted(s.par.get((a, b), ())):
                if a == b and k == 0:
                    continue
                for c in V:
                    for q in sorted(s.orth.get((b, c), ())):
                        changed |= add_o(a, c, q - k)
                    for sh in sorted(s.par.get((b, c), ())):
                        changed |= add_p(a, c, k + sh)
        blocked = set()
        for b, c in combinations(V, 2):
            groups = defaultdict(list)
            known = bool(s.orth.get((b, c)))
            for a in V:
                ob, oc = s.orth.get((a, b)), s.orth.get((a, c))
                if not ob or not oc:
                    continue
                for m, n in product(sorted(ob), sorted(oc)):
                    groups[n - m].append((a, m))
            for d, hits in groups.items():
                if len(hits) < 2:
                    continue
                if known or (distinct and d == 0) or (b, c, d) in s.indep:
                    for (a, m), (e, p) in combinations(hits, 2):
                        changed |= add_p(a, e, p - m)
                else:
                    # would the rule add anything new?
                    if any(abs(p - m) <= L and (p - m) not in s.par.get((a, e), ())
                           for (a, m), (e, p) in combinations(hits, 2)):
                        blocked.add((b, c, d))
        if not changed:
            return 'open', sorted(blocked)


def obstruction(settings, edges, L=6, distinct=True, depth=1, max_branch=40):
    """True (with a proof tree summary) if every case leads to a contradiction."""
    V, s0 = _initial(settings, edges, L)
    nodes = [0]

    def solve(s, dep):
        nodes[0] += 1
        res, info = _propagate(V, s, L, distinct)
        if res == 'contra':
            return {'contra': info}
        if dep == 0 or not info:
            return None
        for (b, c, d) in info[:max_branch]:
            sA = s.copy()
            if abs(d) <= L:
                sA.par[b, c].add(d)
                sA.par[c, b].add(-d)
            else:
                continue
            rA = solve(sA, dep - 1)
            if rA is None:
                continue
            sB = s.copy()
            sB.indep.add((b, c, d))
            sB.indep.add((c, b, -d))
            rB = solve(sB, dep - 1)
            if rB is None:
                continue
            return {'split': [list(b), list(c), d], 'A_dependent': rA, 'B_independent': rB}
        return None

    r = solve(s0, depth)
    return r, nodes[0]
