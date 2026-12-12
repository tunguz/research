#!/usr/bin/env python3
"""C3: certificate-free re-derivation.  For each blocked core (edge list only, no certificate),
saturate the facts under the same sound one-step rules as c3_check.py (transfer, chain, eigen, perp with
an established REL on the pair as independence witness), with exponents bounded by |m| <= L for REL and
|k| <= 2L for PROP, and report whether a contradiction (REL{a,a}^m, or PROP and REL on one pair) is
reached.  Bounded saturation is an under-approximation of the closure, so every contradiction found is
a rigorous proof (the rules are sound for every integer exponent), and failure proves nothing.

Standard library only; written from scratch for this verification (shares no code with tracks B1/B2).

usage: c3_closure.py STATE_JSON [--L 6] [--json OUT]
"""
import json
import sys
from itertools import combinations


def saturate(P, edges, L=6, max_rounds=200, use_settings=True):
    V = [(x, i) for x in range(P) for i in range(3)]
    KL = 2 * L
    rel = {}                 # frozenset -> set(m)
    prop = set()             # (a, b, k) canonical: a < b, or a == b and k > 0

    def add_rel(a, b, m):
        if abs(m) > L:
            return False
        s = rel.setdefault(frozenset((a, b)), set())
        if m in s:
            return False
        s.add(m)
        return True

    def canon(a, b, k):
        if a == b:
            return (a, a, abs(k))
        return (a, b, k) if a < b else (b, a, -k)

    def add_prop(a, b, k):
        if abs(k) > KL or (a == b and k == 0):
            return False
        t = canon(a, b, k)
        if t in prop:
            return False
        prop.add(t)
        return True

    if use_settings:
        for x in range(P):
            for i, j in combinations(range(3), 2):
                add_rel((x, i), (x, j), 1)
    for u, v in edges:
        add_rel(tuple(u), tuple(v), 0)

    def contradiction():
        for pr, ms in rel.items():
            if len(pr) == 1 and ms:
                (a,) = tuple(pr)
                return ('self_orthogonal', a, min(ms, key=abs))
        for (a, b, k) in prop:
            if a != b and rel.get(frozenset((a, b))):
                return ('positivity', a, b, k, min(rel[frozenset((a, b))], key=abs))
        return None

    rounds = 0
    while rounds < max_rounds:
        rounds += 1
        changed = False
        c = contradiction()
        if c:
            return {'contradiction': c, 'rounds': rounds, 'n_rel': sum(len(s) for s in rel.values()),
                    'n_prop': len(prop)}
        orients = []
        for (a, b, k) in list(prop):
            orients.append((a, b, k))
            if a != b:
                orients.append((b, a, -k))
            else:
                orients.append((a, a, -k))
        # eigen
        for (a, b, k) in list(prop):
            if a == b and k != 0:
                changed |= add_prop(a, a, 1)
        # chain
        for (x1, y1, k1) in orients:
            for (x2, y2, k2) in orients:
                if y1 == x2:
                    changed |= add_prop(x1, y2, k1 + k2)
        # transfer
        snapshot = [(pr, set(ms)) for pr, ms in rel.items()]
        for (x, y, k) in orients:
            for pr, ms in snapshot:
                if y not in pr:
                    continue
                lst = tuple(pr)
                t = y if len(lst) == 1 else (lst[1] if lst[0] == y else lst[0])
                for q in ms:
                    changed |= add_rel(x, t, q - k)
        # perp
        snapshot = {pr: set(ms) for pr, ms in rel.items()}
        for b, c in combinations(V, 2):
            if not snapshot.get(frozenset((b, c))):
                continue
            for (bb, cc) in ((b, c), (c, b)):
                for j in range(-2 * L, 2 * L + 1):
                    W = []
                    for a in V:
                        mb = snapshot.get(frozenset((a, bb)), ())
                        mc = snapshot.get(frozenset((a, cc)), ())
                        for m in mb:
                            if m + j in mc:
                                W.append((a, m))
                    for (a, m), (d, p) in combinations(W, 2):
                        if a == d and m == p:
                            continue
                        changed |= add_prop(a, d, p - m)
        if not changed:
            break
    c = contradiction()
    return {'contradiction': c, 'rounds': rounds, 'n_rel': sum(len(s) for s in rel.values()),
            'n_prop': len(prop), 'rel': rel, 'prop': prop}


def main(argv):
    st = json.load(open(argv[0]))
    Lmax = int(argv[argv.index('--L') + 1]) if '--L' in argv else 6
    outp = argv[argv.index('--json') + 1] if '--json' in argv else None
    P = st['P']
    res = []
    nref = 0
    for k, C in enumerate(st['cores']):
        found = None
        for L in range(1, Lmax + 1):
            r = saturate(P, C, L=L)
            if r['contradiction']:
                found = (L, r)
                break
        if found:
            nref += 1
            L, r = found
            rec = {'core': k, 'edges': len(C), 'refuted': True, 'min_L': L,
                   'contradiction': [str(x) for x in r['contradiction']], 'rounds': r['rounds']}
        else:
            rec = {'core': k, 'edges': len(C), 'refuted': False, 'L_tried': Lmax}
        res.append(rec)
        print(json.dumps(rec), flush=True)
    summ = {'cores': len(st['cores']), 'refuted_by_closure': nref, 'Lmax': Lmax}
    print(json.dumps(summ))
    if outp:
        json.dump({'summary': summ, 'results': res}, open(outp, 'w'), indent=1)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
