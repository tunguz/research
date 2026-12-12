#!/usr/bin/env python3
"""Duplicates among the 170 provisional cores and the 82 attempted ones: literal (same edge set)
and up to relabelling (invariant grouping, then brute-force canonical form inside collisions)."""
import itertools
import json
import os
import sys
import time
from collections import Counter, defaultdict

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT)
from iso_check import canon  # noqa: E402


def es(lst):
    return frozenset(frozenset((tuple(u), tuple(v))) for u, v in lst)


def inv(edges):
    deg = Counter()
    for u, v in edges:
        deg[tuple(u)] += 1
        deg[tuple(v)] += 1
    parts = sorted({w[0] for e in edges for w in e})
    per_setting = sorted(tuple(sorted(deg[(x, i)] for i in range(3))) for x in parts)
    edeg = sorted(tuple(sorted((deg[tuple(u)], deg[tuple(v)]))) for u, v in edges)
    # setting-pair edge multiplicities
    sp = sorted(Counter(tuple(sorted((u[0], v[0]))) for u, v in edges).values())
    return (len(parts), len(edges), tuple(per_setting), tuple(edeg), tuple(sp))


def main():
    prov = json.load(open(os.path.join(E, 'prov_cores.json')))['cores']
    att = [json.loads(l) for l in open(os.path.join(E, 'certify_prov.jsonl')) if l.strip()]
    attempted = [a['prov'] for a in att]
    certified = {a['prov'] for a in att if a.get('certified')}
    lit = defaultdict(list)
    for k, C in enumerate(prov):
        lit[es(C)].append(k)
    literal_dups = [v for v in lit.values() if len(v) > 1]
    groups = defaultdict(list)
    for k, C in enumerate(prov):
        groups[inv(C)].append(k)
    t0 = time.time()
    cls = {}
    skipped = []
    for g, ks in groups.items():
        if len(ks) == 1:
            cls[ks[0]] = ('u', ks[0])
            continue
        # literal duplicates share a class without canonical form
        reps = {}
        for k in ks:
            reps.setdefault(es(prov[k]), []).append(k)
        if len(reps) == 1:
            for k in ks:
                cls[k] = ('l', ks[0])
            continue
        if g[0] >= 5 and time.time() - t0 > 600:
            skipped.append(ks)
            for k in ks:
                cls[k] = ('s', k)
            continue
        cf = {}
        for key, kk in reps.items():
            c = canon(prov[kk[0]])
            for k in kk:
                cf[k] = c
        for k in ks:
            cls[k] = ('c', cf[k])
    n_classes_all = len(set(cls.values()))
    n_classes_att = len({cls[k] for k in attempted})
    n_classes_cert = len({cls[k] for k in certified})
    att_set = {cls[k] for k in attempted}
    cert_cls = {cls[k] for k in certified}
    by_set_att = Counter()
    by_set_cert = Counter()
    seen = set()
    for k in attempted:
        c = cls[k]
        if c in seen:
            continue
        seen.add(c)
        ns = len({w[0] for e in prov[k] for w in e})
        by_set_att[ns] += 1
        if c in cert_cls:
            by_set_cert[ns] += 1
    uncert_all = n_classes_all - n_classes_cert
    res = {'literal_duplicate_groups': literal_dups,
           'classes_all_170': n_classes_all, 'classes_attempted_82': n_classes_att,
           'classes_certified_29': n_classes_cert,
           'distinct_attempted_by_settings': dict(sorted(by_set_att.items())),
           'distinct_certified_by_settings': dict(sorted(by_set_cert.items())),
           'uncertified_classes_among_170': uncert_all,
           'attempted_classes_that_also_contain_uncertified_members': sorted(
               str(c) for c in att_set if c in cert_cls and any(cls[k] == c and k not in certified for k in range(len(prov))))[:10],
           'skipped_groups_time': skipped, 'seconds': round(time.time() - t0, 1)}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, 'dup_prov.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
