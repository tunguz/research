#!/usr/bin/env python3
"""Independent re-check of track M1's SAT witnesses (claim C2).

For every witness (cover graph and full model graph) in the given JSON files:
  1. coverage of all 3^P Alice words by the Bob groups, with exclusion rules written here from the
     steered-basis physics (T1/T2/T3 of nonmax/README.md section 2), not imported from cegar.py;
  2. validity of the groups (|groups| <= B, pairs are edges, triples are cross-setting triangles);
  3. graph_sat rules 1-3 on the graph (C4-free, <= 2 neighbours per other setting, no hexagon);
  4. B1's combinatorial closure (exact_engine.Closure) at power limits 4, 6, 8, run one round at a
     time to record the number of rounds to the fixed point (saturate() silently stops at 60 rounds);
  5. an independent re-implementation of the same metric-power rules (own code, below) at power
     limits 4, 8, 12, with and without the distinct-ray assumption.
Writes recheck_<name>.json in this folder.  Run with python -B.
"""
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
ROOT = os.path.abspath(os.path.join(TRACK, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))


def tup(e):
    u, v = tuple(e[0]), tuple(e[1])
    return (u, v) if u < v else (v, u)


# ------------------------------------------------------------------ 1-3: coverage, groups, rules
def nbrs(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def bob_excludes(word, grp, adj):
    """Bob basis built from steered states; word = set of Alice rays (one per setting).
    Each Bob vector must be orthogonal to some ray of the word.
      [u]      : vectors s_u, and two spanning u^perp      -> need nb(u) in word, and u in word
      [u,v]    : s_u, s_v (u ~ v), and perp(u, v)           -> need nb(u), nb(v), and (u or v) in word
      [u,v,w]  : s_u, s_v, s_w (triangle)                   -> need nb(u), nb(v), nb(w) in word
    (only cross-setting G-adjacency counts as orthogonality, as in the model)."""
    nb = lambda q: bool(adj.get(q, set()) & word)
    if len(grp) == 1:
        u = grp[0]
        return nb(u) and u in word
    if len(grp) == 2:
        u, v = grp
        return nb(u) and nb(v) and (u in word or v in word)
    return all(nb(q) for q in grp)


def coverage(edges, groups, P):
    adj = nbrs(edges)
    miss = 0
    for t in itertools.product(range(3), repeat=P):
        word = {(x, t[x]) for x in range(P)}
        if not any(bob_excludes(word, g, adj) for g in groups):
            miss += 1
    return miss


def groups_ok(edges, groups, B):
    es = set(edges)
    if len(groups) > B:
        return False, 'too many groups'
    for g in groups:
        g = [tuple(u) for u in g]
        if len({u[0] for u in g}) != len(g):
            return False, f'group {g} not cross-setting'
        for u, v in itertools.combinations(g, 2):
            if tup((u, v)) not in es:
                return False, f'group {g} pair {u},{v} not an edge'
    return True, ''


def rules123(edges, P):
    es = set(edges)
    adj = nbrs(edges)
    V = [(x, i) for x in range(P) for i in range(3)]
    bad = []
    # rule 2: at most two neighbours in any other setting
    for u in V:
        for x in range(P):
            if x != u[0] and sum(1 for i in range(3) if tup((u, (x, i))) in es) > 2:
                bad.append(('deg3', u, x))
    # rule 1: C4-free (two distinct vertices with >= 2 common neighbours)
    for a, b in itertools.combinations(V, 2):
        common = adj.get(a, set()) & adj.get(b, set())
        if len(common) >= 2:
            # a 4-cycle a-c-b-d-a needs all four edges cross-setting: they are, edges are cross by def
            bad.append(('C4', a, b, sorted(common)))
    # rule 3: no hexagon between two settings (all six edges of a perfect-matching complement)
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            if all(tup(((x, i), (y, j))) in es for i in range(3) for j in range(3) if j != perm[i]):
                bad.append(('hex', x, y, perm))
    return bad


# ------------------------------------------------------------------ 4: B1 closure, rounds counted
def b1_closure(P, edges, distinct, L):
    import exact_engine as E
    cl = E.Closure(P, edges, distinct, L)
    rounds = 0
    while True:
        n0 = len(cl.facts)
        c = cl.saturate(max_rounds=1)
        rounds += 1
        if c is not None:
            return {'contradiction': True, 'rule': c['rule'], 'rounds': rounds, 'facts': len(cl.facts)}
        if len(cl.facts) == n0:
            return {'contradiction': False, 'rounds': rounds, 'facts': len(cl.facts), 'fixpoint': True}
        if rounds > 2000:
            return {'contradiction': False, 'rounds': rounds, 'facts': len(cl.facts), 'fixpoint': False}


# ------------------------------------------------------------------ 5: own closure implementation
def own_closure(P, edges, distinct, L):
    """Facts: Z[(a,b)] = set of m with a^* K^m b = 0 (a != b, stored both orders);
    Q[(a,b)] = set of k with a = c K^k b, c != 0 (stored both orders with -k; includes (a,a) for
    eigenvectors).  Rules: transfer, chain, eigen, common perpendicular; contradictions:
    self-orthogonality, positivity, distinct rays (cross-setting proportional)."""
    V = [(x, i) for x in range(P) for i in range(3)]
    Z = {}
    Q = {}

    def addZ(a, b, m):
        if abs(m) > L:
            return False
        if a == b:
            raise Contra('self-orthogonal')
        s = Z.setdefault((a, b), set())
        if m in s:
            return False
        s.add(m)
        Z.setdefault((b, a), set()).add(m)
        return True

    def addQ(a, b, k):
        if abs(k) > L or (a == b and k == 0):
            return False
        s = Q.setdefault((a, b), set())
        if k in s:
            return False
        s.add(k)
        Q.setdefault((b, a), set()).add(-k)
        if distinct and a != b and k == 0 and a[0] != b[0]:
            raise Contra('distinct')
        if a == b:   # eigenvector of K^k, k != 0  =>  eigenvector of K (K positive definite)
            for kk in range(1, L + 1):
                if kk not in s:
                    s.add(kk)
                    Q[(a, a)].add(-kk)
        return True

    class Contra(Exception):
        pass

    try:
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                addZ((x, i), (x, j), 1)
        for u, v in edges:
            addZ(u, v, 0)
        rounds = 0
        while True:
            rounds += 1
            changed = False
            # positivity check
            for (a, b), ks in list(Q.items()):
                if a != b:
                    for k in ks:
                        for m in Z.get((a, b), ()):
                            raise Contra('positivity')
            for (a, b), ks in list(Q.items()):
                for k in list(ks):
                    # transfer: a = c K^k b and b^* K^q d = 0  ->  a^* K^(q-k) d = 0
                    for (b2, d), qs in list(Z.items()):
                        if b2 != b:
                            continue
                        for q in list(qs):
                            if d == a:
                                # a^* K^(q-k) a = 0 impossible
                                if abs(q - k) <= L:
                                    raise Contra('positivity-transfer')
                                continue
                            changed |= addZ(a, d, q - k)
                    # chain
                    for (b2, d), ls in list(Q.items()):
                        if b2 != b:
                            continue
                        for l in list(ls):
                            if d == a and k + l == 0:
                                continue
                            changed |= addQ(a, d, k + l)
            # common perpendicular: K^m a is orthogonal to b and to K^j c (j = n - m)
            for b, c in itertools.combinations(V, 2):
                indep_any = bool(Z.get((b, c)))     # some b^* K^r c = 0  => b, K^j c independent for all j
                hits = {}
                for a in V:
                    if a in (b, c):
                        continue
                    for m in Z.get((a, b), ()):
                        for n in Z.get((a, c), ()):
                            hits.setdefault(n - m, []).append((a, m))
                for j, hs in hits.items():
                    ok = indep_any or b[0] == c[0] or (distinct and j == 0)
                    if not ok or len(hs) < 2:
                        continue
                    for (a, m), (d, p) in itertools.combinations(hs, 2):
                        if a == d and m == p:
                            continue
                        changed |= addQ(a, d, p - m)
            if not changed:
                return {'contradiction': False, 'rounds': rounds,
                        'Z': sum(len(s) for s in Z.values()) // 2, 'Q': sum(len(s) for s in Q.values())}
            if rounds > 5000:
                return {'contradiction': False, 'rounds': rounds, 'fixpoint': False}
    except Contra as e:
        return {'contradiction': True, 'rule': str(e)}


def main():
    files = sys.argv[1:]
    for fn in files:
        d = json.load(open(fn))
        P, B = d['P'], d['B']
        res = {'file': fn, 'P': P, 'B': B, 'witnesses': []}
        for wi, w in enumerate(d['witnesses']):
            if 'groups' not in w:
                res['witnesses'].append({'note': w})
                continue
            groups = [[tuple(u) for u in g] for g in w['groups']]
            r = {'index': wi, 'n_groups': len(groups)}
            for key in ('cover_edges', 'model_edges'):
                edges = sorted({tup(e) for e in w[key]})
                t = time.time()
                rr = {'n_edges': len(edges), 'settings_used': sorted({u[0] for e in edges for u in e})}
                rr['uncovered_words'] = coverage(edges, groups, P)
                rr['groups_ok'] = groups_ok(edges, groups, B)
                rr['rule123_violations'] = [str(b) for b in rules123(edges, P)]
                rr['b1'] = {}
                for dist in (False, True):
                    for L in (4, 6, 8):
                        rr['b1'][f'L{L}_distinct{int(dist)}'] = b1_closure(P, edges, dist, L)
                rr['own'] = {}
                for dist in (False, True):
                    for L in (4, 8, 12):
                        rr['own'][f'L{L}_distinct{int(dist)}'] = own_closure(P, edges, dist, L)
                rr['seconds'] = round(time.time() - t, 1)
                r[key] = rr
                print(os.path.basename(fn), wi, key, json.dumps(rr), flush=True)
            res['witnesses'].append(r)
        out = os.path.join(HERE, 'recheck_' + os.path.basename(fn))
        json.dump(res, open(out, 'w'), indent=1)
        print('wrote', out, flush=True)


if __name__ == '__main__':
    main()
