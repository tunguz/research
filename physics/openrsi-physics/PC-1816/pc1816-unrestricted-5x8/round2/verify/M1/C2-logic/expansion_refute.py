#!/usr/bin/env python3
"""Independent replay of a combinatorial refutation with expansion reasoning (claim C2).

Propagation = B1's own combinatorial closure (attack/exact/certify/exact_engine.Closure, imported
read-only).  On top of it, a case split over the EXPANSION identity through a basis:
  * Alice setting x (K-orthonormal: sum_i X_i X_i^* = K^-1):  v^*K^m w = sum_i (v^*K^p X_i)(X_i^*K^q w),
    q = m - p + 1;
  * orthogonal triangle {t1,t2,t3} of REL(.,.,0) facts between pairwise different settings
    (sum t t^*/|t|^2 = I):  v^*K^m w = sum_i (v^*K^p t_i)(t_i^*K^q w)/|t_i|^2,  q = m - p.
If REL(v,w,m) holds (v != w) and two of the three terms vanish through known REL facts, the third
term vanishes: REL(v,b_k,p) or REL(b_k,w,q) (a factor b^*K^r b never vanishes; if both factors of
the third term are of that kind, v^*K^m w != 0: contradiction).
refute() branches on such disjunctions and reports whether every branch ends in a B1-closure
contradiction.  The full case tree is written to expansion_refute_<tag>.json.

usage: expansion_refute.py witness.json idx cover|model [--L 4] [--distinct] [--no-tri] [--no-set]
"""
import argparse
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
ROOT = os.path.abspath(os.path.join(TRACK, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
import exact_engine as E  # noqa: E402


def tup(e):
    u, v = tuple(e[0]), tuple(e[1])
    return (u, v) if u < v else (v, u)


def bases(cl, P, use_set, use_tri):
    out = []
    if use_set:
        for x in range(P):
            out.append(('setting', [(x, 0), (x, 1), (x, 2)], 1))
    if use_tri:
        V = cl.V
        zero = {(a, b) for (a, b, m) in cl.rel if m == 0 and a != b and a[0] != b[0]}
        for T in itertools.combinations(V, 3):
            if len({t[0] for t in T}) == 3 and all((s, t) in zero for s, t in itertools.combinations(T, 2)):
                out.append(('triangle', list(T), 0))
    return out


def find_split(cl, P, L, use_set, use_tri):
    """Return ('contra', info) | ('split', [lits], info) | ('unit', lit, info) | None."""
    rel = cl.rel
    best = None
    for kind, Bs, shift in bases(cl, P, use_set, use_tri):
        for (v, w, m) in list(rel.keys()):
            if v == w:
                continue
            for p in range(-L, L + 1):
                q = m - p + shift
                if abs(q) > L:
                    continue
                van = []
                facs = []
                for b in Bs:
                    f1 = None if v == b else (v, b, p)
                    f2 = None if w == b else (b, w, q)
                    facs.append((f1, f2))
                    van.append((f1 is not None and f1 in rel) or (f2 is not None and f2 in rel))
                if sum(van) != 2:
                    continue
                k = van.index(False)
                lits = [f for f in facs[k] if f is not None]
                info = {'basis': kind, 'vectors': [list(b) for b in Bs], 'v': list(v), 'w': list(w), 'm': m,
                        'p': p, 'q': q, 'third': list(Bs[k])}
                if not lits:
                    return ('contra', info)
                if len(lits) == 1:
                    return ('unit', lits[0], info)
                if best is None:
                    best = ('split', lits, info)
    return best


def closure_with(P, edges, distinct, L, extra):
    cl = E.Closure(P, edges, distinct, L)
    for (a, b, m) in extra:
        cl.add_rel(a, b, m, 'case', [])
    return cl


def refute(P, edges, distinct, L, extra, use_set, use_tri, depth=0, maxdepth=12, stats=None):
    cl = closure_with(P, edges, distinct, L, extra)
    c = cl.saturate()
    if c is not None:
        stats['leaves'] += 1
        return {'closed_by': 'B1 closure: ' + c['rule'], 'extra': [[list(a), list(b), m] for a, b, m in extra]}
    while True:
        s = find_split(cl, P, L, use_set, use_tri)
        if s is None:
            stats['open'] += 1
            return {'open': True, 'extra': [[list(a), list(b), m] for a, b, m in extra],
                    'facts': len(cl.facts)}
        if s[0] == 'contra':
            stats['leaves'] += 1
            return {'closed_by': 'expansion: third term cannot vanish', 'info': s[1],
                    'extra': [[list(a), list(b), m] for a, b, m in extra]}
        if s[0] == 'unit':
            extra = extra + [s[1]]
            cl = closure_with(P, edges, distinct, L, extra)
            c = cl.saturate()
            if c is not None:
                stats['leaves'] += 1
                return {'closed_by': 'B1 closure after unit expansion: ' + c['rule'], 'unit_info': s[2],
                        'extra': [[list(a), list(b), m] for a, b, m in extra]}
            continue
        if depth >= maxdepth:
            stats['open'] += 1
            return {'open': True, 'depth_cap': True}
        lits, info = s[1], s[2]
        kids = []
        for lit in lits:
            r = refute(P, edges, distinct, L, extra + [lit], use_set, use_tri, depth + 1, maxdepth, stats)
            kids.append({'branch': [list(lit[0]), list(lit[1]), lit[2]], 'result': r})
            if 'open' in r or any('open' in str(k) for k in []):
                pass
        return {'split': info, 'branches': kids}


def all_closed(node):
    if 'open' in node:
        return False
    if 'branches' in node:
        return all(all_closed(k['result']) for k in node['branches'])
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('idx', type=int)
    ap.add_argument('which', choices=['cover', 'model'])
    ap.add_argument('--L', type=int, default=4)
    ap.add_argument('--distinct', action='store_true')
    ap.add_argument('--no-tri', action='store_true')
    ap.add_argument('--no-set', action='store_true')
    a = ap.parse_args()
    d = json.load(open(a.file))
    P = d['P']
    edges = sorted({tup(e) for e in d['witnesses'][a.idx][a.which + '_edges']})
    stats = {'leaves': 0, 'open': 0}
    tree = refute(P, edges, a.distinct, a.L, [], not a.no_set, not a.no_tri, stats=stats)
    ok = all_closed(tree)
    tag = f'{os.path.basename(a.file).replace(".json", "")}_{a.idx}_{a.which}_L{a.L}_d{int(a.distinct)}' \
          f'_set{int(not a.no_set)}_tri{int(not a.no_tri)}'
    res = {'file': a.file, 'idx': a.idx, 'graph': a.which, 'P': P, 'edges': [[list(u), list(v)] for u, v in edges],
           'L': a.L, 'distinct': a.distinct, 'use_setting_expansion': not a.no_set,
           'use_triangle_expansion': not a.no_tri, 'refuted': ok, 'stats': stats, 'tree': tree}
    json.dump(res, open(os.path.join(HERE, f'expansion_refute_{tag}.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('tree', 'edges')}), flush=True)


if __name__ == '__main__':
    main()
