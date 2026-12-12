#!/usr/bin/env python3
"""Isomorphism classes (relabelling of settings and of outcomes within each setting) of
  - the 29 certified cores (state cores),
  - the 82 provisional cores attempted offline (certify_prov.jsonl),
  - all 170 provisional cores of the final 5x8 state.
Standard library only; own backtracking isomorphism test (no track code).  Writes iso_classes.json.
"""
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))


def canon_set(lst):
    out = set()
    for u, v in lst:
        u, v = (int(u[0]), int(u[1])), (int(v[0]), int(v[1]))
        out.add((u, v) if u < v else (v, u))
    return frozenset(out)


def invariant(E):
    adj = {}
    for u, v in E:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    parts = sorted({w[0] for w in adj})
    pair = Counter()
    for u, v in E:
        pair[frozenset((u[0], v[0]))] += 1
    per_setting = sorted(tuple(sorted(len(adj.get((x, i), ())) for i in range(3))) for x in parts)
    return (len(E), len(parts), tuple(sorted(len(s) for s in adj.values())), tuple(sorted(pair.values())),
            tuple(per_setting))


def isomorphic(E1, E2):
    if invariant(E1) != invariant(E2):
        return False
    a1, a2 = {}, {}
    for u, v in E1:
        a1.setdefault(u, set()).add(v)
        a1.setdefault(v, set()).add(u)
    for u, v in E2:
        a2.setdefault(u, set()).add(v)
        a2.setdefault(v, set()).add(u)
    verts = sorted(a1, key=lambda w: -len(a1[w]))
    # order: BFS-ish by connectivity to placed vertices
    order, placed = [], set()
    while len(order) < len(verts):
        w = max((q for q in verts if q not in placed), key=lambda q: (len(a1[q] & placed), len(a1[q])))
        order.append(w)
        placed.add(w)
    vm, used, sm, sused = {}, set(), {}, set()

    def rec(k):
        if k == len(order):
            return True
        c = order[k]
        for t in sorted(a2):
            if t in used or len(a2[t]) != len(a1[c]):
                continue
            if c[0] in sm:
                if sm[c[0]] != t[0]:
                    continue
                new = False
            else:
                if t[0] in sused:
                    continue
                new = True
            ok = True
            for d in a1[c]:
                if d in vm and vm[d] not in a2[t]:
                    ok = False
                    break
            if not ok:
                continue
            vm[c] = t
            used.add(t)
            if new:
                sm[c[0]] = t[0]
                sused.add(t[0])
            if rec(k + 1):
                return True
            del vm[c]
            used.discard(t)
            if new:
                del sm[c[0]]
                sused.discard(t[0])
        return False

    return rec(0)


def classes(sets):
    reps = []
    cls = []
    for i, E in enumerate(sets):
        for r, rep in enumerate(reps):
            if isomorphic(E, sets[rep]):
                cls[r].append(i)
                break
        else:
            reps.append(i)
            cls.append([i])
    return cls


def main():
    st = json.load(open(os.path.join(EX, 'state_5x8_final.json')))
    log = [json.loads(l) for l in open(os.path.join(EX, 'certify_prov.jsonl'))]
    cores = [canon_set(c) for c in st['cores']]
    prov = [canon_set(p['blocked']) for p in st['provisional']]
    out = {}
    cc = classes(cores)
    out['certified'] = {'n': len(cores), 'distinct_edge_sets': len(set(cores)), 'iso_classes': len(cc),
                        'nontrivial_classes': [c for c in cc if len(c) > 1]}
    att = [r['prov'] for r in log]
    ac = classes([prov[k] for k in att])
    ac_named = [[att[i] for i in c] for c in ac]
    cert_set = {r['prov'] for r in log if r['certified']}
    out['attempted'] = {'n': len(att), 'distinct_edge_sets': len({prov[k] for k in att}), 'iso_classes': len(ac),
                        'nontrivial_classes_prov_indices': [c for c in ac_named if len(c) > 1],
                        'classes_mixed_certified_and_not': [c for c in ac_named
                                                            if 0 < len(set(c) & cert_set) < len(c)]}
    # by settings: distinct classes certified / attempted
    by = Counter()
    byc = Counter()
    for c in ac_named:
        s = len({w[0] for e in prov[c[0]] for w in e})
        by[s] += 1
        if set(c) & cert_set:
            byc[s] += 1
    out['attempted']['iso_classes_by_settings'] = dict(by)
    out['attempted']['certified_iso_classes_by_settings'] = dict(byc)
    pc = classes(prov)
    out['all_provisional'] = {'n': len(prov), 'distinct_edge_sets': len(set(prov)), 'iso_classes': len(pc),
                              'nontrivial_classes': [c for c in pc if len(c) > 1]}
    json.dump(out, open(os.path.join(HERE, 'iso_classes.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
