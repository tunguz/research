#!/usr/bin/env python3
"""Independent re-implementation of the metric-power closure (audit of claim C2, track A3).

Written from scratch (does not import find_obstruction).  Every derived fact keeps the
justification of its first derivation; a contradiction is traced back to hypotheses and
every step of the trace is re-checked by a separate verifier (verify_proof).

Objects: nonzero vectors v_(x,i) in C^3 (x = setting, i = outcome), K Hermitian positive
definite (so every integer power K^n is Hermitian positive definite).
Facts:
  ('O', a, b, m):  a^* K^m b = 0
  ('P', a, b, k):  a = lam K^k b for some lam != 0
Hypotheses:
  HSET : ('O', a, b, 1) for a != b in one setting (K-orthogonality of a steered basis)
  HEDGE: ('O', a, b, 0) for every input edge {a, b} (G-adjacency = ordinary orthogonality)
  HREFL: ('P', a, a, 0)
  optional DISTINCT: a not proportional to b for a != b
Rules:
  SYM : O(b,a,m)                                  -> O(a,b,m)      (conjugation)
  INV : P(b,a,-k)                                 -> P(a,b,k)
  TR  : P(a,b,k), O(b,c,q)                        -> O(a,c,q-k)
  CMP : P(a,b,k), P(b,c,l)                        -> P(a,c,k+l)
  CP  : O(a,b,m), O(a,c,m+t), O(d,b,p), O(d,c,p+t), IND(b,c,t) -> P(a,d,p-m)
        (K^m a and K^p d both lie in the orthogonal complement of span{b, K^t c}, which is
         a line when b and K^t c are independent).  IND(b,c,t) is justified by a fact
         O(b,c,s) (any s: then b = mu K^j c would give c^* K^(j+s) c = 0), or by DISTINCT
         when t = 0 and b != c.
Contradictions:
  POS : O(a,b,m) and P(a,b,k)   (b^* K^(m+k) b = 0)
  POS0: O(a,a,m)
  DIST: P(a,b,0), a != b, DISTINCT assumed
Powers are truncated at |power| <= L (dropping facts is sound, only incomplete).
"""
import json
import sys
from collections import defaultdict
from itertools import combinations


def closure(P, edges, L, distinct):
    V = [(x, i) for x in range(P) for i in range(3)]
    Vs = set(V)
    just = {}          # fact -> (rule, premises)
    order = {}         # fact -> insertion index
    O = defaultdict(set)   # O[(a,b)] = {m}
    Pp = defaultdict(set)  # Pp[(a,b)] = {k}
    new = []

    def add(f, rule, prem):
        if f in just or abs(f[3]) > L:
            return False
        for q in prem:
            if q[0] in ('O', 'P'):
                assert q in just, (f, rule, q)
        just[f] = (rule, prem)
        order[f] = len(order)
        (O if f[0] == 'O' else Pp)[(f[1], f[2])].add(f[3])
        new.append(f)
        return True

    E = set()
    for u, v in edges:
        a, b = tuple(u), tuple(v)
        assert a in Vs and b in Vs and a != b, (u, v)
        E.add(frozenset((a, b)))
    for a in V:
        add(('P', a, a, 0), 'HREFL', ())
    for a, b in combinations(V, 2):
        if a[0] == b[0]:
            add(('O', a, b, 1), 'HSET', ())
            add(('O', b, a, 1), 'HSET', ())
    for e in E:
        a, b = sorted(e)
        add(('O', a, b, 0), 'HEDGE', ())
        add(('O', b, a, 0), 'HEDGE', ())

    def find_contra():
        for (a, b), ms in O.items():
            if ms and a == b:
                m = min(ms)
                return ('POS0', (('O', a, a, m),))
            ks = Pp.get((a, b))
            if ms and ks:
                m, k = min(ms), min(ks)
                return ('POS', (('O', a, b, m), ('P', a, b, k)))
        if distinct:
            for (a, b), ks in Pp.items():
                if a != b and 0 in ks:
                    return ('DIST', (('P', a, b, 0),))
        return None

    while True:
        c = find_contra()
        if c is not None:
            return c, just, order
        n0 = len(just)
        # snapshot of current facts
        Os = {k: sorted(v) for k, v in O.items() if v}
        Ps = {k: sorted(v) for k, v in Pp.items() if v}
        # SYM, INV
        for (a, b), ms in Os.items():
            for m in ms:
                add(('O', b, a, m), 'SYM', (('O', a, b, m),))
        for (a, b), ks in Ps.items():
            for k in ks:
                add(('P', b, a, -k), 'INV', (('P', a, b, k),))
        # TR, CMP
        Pfrom = defaultdict(list)
        for (a, b), ks in Ps.items():
            for k in ks:
                Pfrom[a].append((b, k))
        Ofrom = defaultdict(list)
        for (b, c), qs in Os.items():
            for q in qs:
                Ofrom[b].append((c, q))
        for a in V:
            for b, k in Pfrom[a]:
                if a == b and k == 0:
                    continue
                for c, q in Ofrom[b]:
                    add(('O', a, c, q - k), 'TR', (('P', a, b, k), ('O', b, c, q)))
                for c, l in Pfrom[b]:
                    add(('P', a, c, k + l), 'CMP', (('P', a, b, k), ('P', b, c, l)))
        # CP (ordered pairs b != c, both orders: harmless)
        for b in V:
            for c in V:
                if b == c:
                    continue
                sbc = Os.get((b, c))
                indO = ('O', b, c, sbc[0]) if sbc else None
                hits = defaultdict(list)
                for a in V:
                    mb = Os.get((a, b))
                    mc = Os.get((a, c))
                    if not mb or not mc:
                        continue
                    for m in mb:
                        for n in mc:
                            t = n - m
                            if indO is not None:
                                ind = indO
                            elif distinct and t == 0:
                                ind = ('DISTINCT', b, c)
                            else:
                                continue
                            hits[t].append((a, m, n, ind))
                for t, hl in hits.items():
                    for (a, m, n, ind), (d, p, r, _) in combinations(hl, 2):
                        prem = (('O', a, b, m), ('O', a, c, n), ('O', d, b, p), ('O', d, c, r), ind)
                        add(('P', a, d, p - m), 'CP', prem)
                        prem2 = (('O', d, b, p), ('O', d, c, r), ('O', a, b, m), ('O', a, c, n), ind)
                        add(('P', d, a, m - p), 'CP', prem2)
        if len(just) == n0:
            return None, just, order


def verify_proof(contra, just, order, P, edges, distinct):
    """Re-check every step leading to the contradiction.  Returns (ok, n_steps, used_distinct, msg)."""
    E = {frozenset((tuple(u), tuple(v))) for u, v in edges}
    Vs = {(x, i) for x in range(P) for i in range(3)}
    used_distinct = False
    seen = {}

    def chk(f):
        nonlocal used_distinct
        if f in seen:
            return seen[f]
        if f not in just:
            raise AssertionError(f'missing fact {f}')
        rule, prem = just[f]
        kind, a, b, z = f
        assert a in Vs and b in Vs
        for q in prem:
            if q[0] in ('O', 'P'):
                assert order[q] < order[f], ('non-acyclic', f, q)
        if rule == 'HREFL':
            assert kind == 'P' and a == b and z == 0
        elif rule == 'HSET':
            assert kind == 'O' and a != b and a[0] == b[0] and z == 1
        elif rule == 'HEDGE':
            assert kind == 'O' and z == 0 and frozenset((a, b)) in E and a != b
        elif rule == 'SYM':
            (q,) = prem
            assert kind == 'O' and q == ('O', b, a, z)
            chk(q)
        elif rule == 'INV':
            (q,) = prem
            assert kind == 'P' and q == ('P', b, a, -z)
            chk(q)
        elif rule == 'TR':
            p1, p2 = prem
            assert kind == 'O' and p1[0] == 'P' and p2[0] == 'O'
            assert p1[1] == a and p1[2] == p2[1] and p2[2] == b and z == p2[3] - p1[3]
            chk(p1), chk(p2)
        elif rule == 'CMP':
            p1, p2 = prem
            assert kind == 'P' and p1[0] == 'P' and p2[0] == 'P'
            assert p1[1] == a and p1[2] == p2[1] and p2[2] == b and z == p1[3] + p2[3]
            chk(p1), chk(p2)
        elif rule == 'CP':
            o1, o2, o3, o4, ind = prem
            assert kind == 'P'
            assert all(q[0] == 'O' for q in (o1, o2, o3, o4))
            aa, bb, m = o1[1], o1[2], o1[3]
            assert o2[1] == aa and o3[2] == bb
            cc = o2[2]
            n = o2[3]
            dd, p = o3[1], o3[3]
            assert o4[1] == dd and o4[2] == cc
            r = o4[3]
            assert bb != cc
            assert n - m == r - p
            assert a == aa and b == dd and z == p - m
            t = n - m
            if ind[0] == 'O':
                assert ind[1] == bb and ind[2] == cc
                chk(ind)
            else:
                assert ind == ('DISTINCT', bb, cc) and distinct and t == 0 and bb != cc
                used_distinct = True
            for q in (o1, o2, o3, o4):
                chk(q)
        else:
            raise AssertionError(f'unknown rule {rule}')
        seen[f] = True
        return True

    rule, facts = contra
    if rule == 'POS':
        (o, p) = facts
        assert o[0] == 'O' and p[0] == 'P' and o[1] == p[1] and o[2] == p[2]
    elif rule == 'POS0':
        (o,) = facts
        assert o[0] == 'O' and o[1] == o[2]
    elif rule == 'DIST':
        (p,) = facts
        assert p[0] == 'P' and p[1] != p[2] and p[3] == 0 and distinct
        used_distinct = True
    else:
        raise AssertionError(rule)
    for f in facts:
        chk(f)
    return True, len(seen), used_distinct, rule


def run(P, cores, L, distinct):
    res = []
    for C in cores:
        contra, just, order = closure(P, C, L, distinct)
        if contra is None:
            res.append(None)
            continue
        ok, n, ud, rule = verify_proof(contra, just, order, P, C, distinct)
        res.append({'ok': ok, 'steps': n, 'used_distinct': ud, 'rule': rule})
    return res


if __name__ == '__main__':
    state = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    pre = json.load(open(sys.argv[3]))['cores']
    cores = state['cores']
    info = state['core_info']
    report = {}
    for L in (4, 6, 8, 12):
        for distinct in (True, False):
            r = run(5, cores, L, distinct)
            rp = run(5, [c['edges'] for c in pre], L, distinct)
            key = f'L{L}_{"distinct" if distinct else "coincident"}'
            report[key] = {
                'new_certified_idx': [i for i, x in enumerate(r) if x is not None],
                'new_certified': sum(x is not None for x in r),
                'new_certified_among_labelled_exact': sum(x is not None for x, I in zip(r, info) if I['kind'] == 'exact'),
                'new_certified_among_labelled_numerical': sum(x is not None for x, I in zip(r, info) if I['kind'] != 'exact'),
                'new_all_proofs_verified': all(x['ok'] for x in r if x is not None),
                'new_proofs_using_distinct': sum(1 for x in r if x is not None and x['used_distinct']),
                'new_final_rule': dict(__import__('collections').Counter(x['rule'] for x in r if x is not None)),
                'new_max_steps': max([x['steps'] for x in r if x is not None] or [0]),
                'pre_certified': sum(x is not None for x in rp),
                'pre_certified_idx': [i for i, x in enumerate(rp) if x is not None],
                'pre_all_proofs_verified': all(x['ok'] for x in rp if x is not None),
            }
            print(key, {k: v for k, v in report[key].items() if not k.endswith('_idx')}, flush=True)
            json.dump(report, open(out, 'w'), indent=1)
