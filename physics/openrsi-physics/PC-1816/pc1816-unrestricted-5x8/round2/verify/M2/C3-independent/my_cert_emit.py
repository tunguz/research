#!/usr/bin/env python3
"""My closure (same rules as my_closure.py) with provenance, emitting certificates in the track's
JSON fact format so that indep_check.check_cert can validate them.  Used to certify smaller
non-coincidence sets than the ones listed by the track (minimum vs deletion-minimal).
usage: my_cert_emit.py OUT_DIR KEY [KEY ...]     (KEY like A3main:172)"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check as IC  # noqa: E402
import my_closure as MC   # noqa: E402


class Contra(Exception):
    pass


def closure_cert(P, edges, Npairs, L):
    V = [(x, i) for x in range(P) for i in range(3)]
    nV = len(V)
    idx = {v: n for n, v in enumerate(V)}
    rel = [[{} for _ in range(nV)] for _ in range(nV)]     # rel[a][b][m] = fact id
    orth = [[0] * (2 * L + 1) for _ in range(nV)]
    relany = [0] * nV
    prop = [[{} for _ in range(nV)] for _ in range(nV)]    # prop[a][b][k] = fact id (X_a = c K^k X_b)
    Nmask = [0] * nV
    for (u, v) in Npairs:
        a, b = idx[tuple(u)], idx[tuple(v)]
        Nmask[a] |= 1 << b
        Nmask[b] |= 1 << a
    facts = []
    Q = []
    contra = {}

    def new_fact(d):
        d['id'] = len(facts)
        facts.append(d)
        return d['id']

    def add_rel(a, b, m, rule, prem):
        if abs(m) > L or m in rel[a][b]:
            return
        fid = new_fact({'type': 'REL', 'a': list(V[a]), 'b': list(V[b]), 'm': m, 'rule': rule, 'premises': prem})
        rel[a][b][m] = fid
        rel[b][a][m] = fid
        orth[a][m + L] |= 1 << b
        orth[b][m + L] |= 1 << a
        relany[a] |= 1 << b
        relany[b] |= 1 << a
        if a == b:
            contra.update({'rule': 'self_orthogonal', 'fact': fid})
            raise Contra()
        if prop[a][b]:
            contra.update({'rule': 'positivity', 'prop': next(iter(prop[a][b].values())), 'rel': fid})
            raise Contra()
        Q.append((0, a, b, m))

    def add_prop(a, b, k, rule, prem, extra=None):
        if abs(k) > L or (a == b and k == 0) or k in prop[a][b]:
            return
        d = {'type': 'PROP', 'a': list(V[a]), 'b': list(V[b]), 'k': k, 'rule': rule, 'premises': prem}
        if extra:
            d.update(extra)
        fid = new_fact(d)
        prop[a][b][k] = fid
        prop[b][a][-k] = fid
        if a != b and rel[a][b]:
            contra.update({'rule': 'positivity', 'prop': fid, 'rel': next(iter(rel[a][b].values()))})
            raise Contra()
        if a != b and k == 0 and (Nmask[a] >> b) & 1:
            contra.update({'rule': 'noncoinc', 'fact': fid})
            raise Contra()
        Q.append((1, a, b, k))

    def process():
        while Q:
            t, a, b, e = Q.pop()
            if t == 0:
                rid = rel[a][b][e]
                for x in range(nV):
                    for k, pid in list(prop[x][a].items()):
                        add_rel(x, b, e - k, 'transfer', [pid, rid])
                    for k, pid in list(prop[x][b].items()):
                        add_rel(x, a, e - k, 'transfer', [pid, rid])
            else:
                pid = prop[a][b][e]
                for y in range(nV):
                    for m, rid in list(rel[b][y].items()):
                        add_rel(a, y, m - e, 'transfer', [pid, rid])
                    for m, rid in list(rel[a][y].items()):
                        add_rel(b, y, m + e, 'transfer', [pid, rid])
                for y in range(nV):
                    for l, qid in list(prop[b][y].items()):
                        add_prop(a, y, e + l, 'chain', [pid, qid])
                    for l, qid in list(prop[y][a].items()):
                        add_prop(y, b, l + e, 'chain', [qid, pid])
                if a == b and e != 0:
                    add_prop(a, a, 1, 'eigen', [pid])

    def perp_pass():
        added = False
        for a in range(nV):
            for d in range(a, nV):
                for delta in range(-L, L + 1):
                    if (a == d and delta <= 0) or delta in prop[a][d]:
                        continue
                    where = {}
                    hit = None
                    for r in range(-L, L + 1):
                        r2 = r + delta
                        if r2 < -L or r2 > L:
                            continue
                        cm = orth[a][r + L] & orth[d][r2 + L]
                        for b in range(nV):
                            if (cm >> b) & 1:
                                if (Nmask[b] & cm & ~(1 << b)):
                                    c = (Nmask[b] & cm & ~(1 << b)).bit_length() - 1
                                    hit = (b, r, c, r, 'noncoinc')
                                    break
                                where.setdefault(b, r)
                        if hit:
                            break
                    if not hit:
                        for b, rb in where.items():
                            for c, rc in where.items():
                                if c != b and rel[b][c]:
                                    hit = (b, rb, c, rc, 'rel')
                                    break
                            if hit:
                                break
                    if hit:
                        b, r1, c, r2, kind = hit
                        prem = [rel[a][b][r1], rel[a][c][r2], rel[d][b][r1 + delta], rel[d][c][r2 + delta]]
                        ind = {'kind': 'noncoinc'} if kind == 'noncoinc' else {'kind': 'rel', 'fact': next(iter(rel[b][c].values()))}
                        add_prop(a, d, delta, 'perp', prem, {'pair': [list(V[b]), list(V[c])], 'j': r2 - r1, 'indep': ind})
                        added = True
        return added

    try:
        for x in range(P):
            for i in range(3):
                for j in range(i + 1, 3):
                    add_rel(idx[(x, i)], idx[(x, j)], 1, 'setting', [])
        for (u, v) in edges:
            add_rel(idx[tuple(u)], idx[tuple(v)], 0, 'edge', [])
        process()
        while perp_pass():
            process()
        return None
    except Contra:
        pass
    # extract needed facts
    need = set()
    stack = [contra[k] for k in ('fact', 'prop', 'rel') if k in contra]
    while stack:
        f = stack.pop()
        if f in need:
            continue
        need.add(f)
        stack += facts[f]['premises']
        ind = facts[f].get('indep')
        if ind and ind.get('kind') == 'rel':
            stack.append(ind['fact'])
    used = [facts[i] for i in sorted(need)]
    usedE = sorted({tuple(sorted((tuple(f['a']), tuple(f['b'])))) for f in used if f['rule'] == 'edge'})
    return {'method': 'combinatorial', 'P': P, 'edges': [[list(u), list(v)] for u, v in usedE],
            'coincidences': [], 'noncoincidences': [[list(u), list(v)] for u, v in Npairs],
            'assumptions': {'distinct_rays': False}, 'power_limit': L, 'facts': used, 'contradiction': contra}


def main():
    argv = sys.argv[1:]
    L = 4
    if '--L' in argv:
        i = argv.index('--L')
        L = int(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    outdir = argv[0]
    os.makedirs(outdir, exist_ok=True)
    rows = IC.load_cores()
    byk = {f'{t}:{k}': E for t, k, E in rows}
    ck = json.load(open(os.path.join(HERE, 'indep_check_results.json')))['cert_keys']
    cross = MC.cross_pairs(5)
    report = {}
    for key in argv[1:]:
        E = [tuple(sorted(e)) for e in byk[key]]
        listed = len(ck[key][1])
        found = None
        for size in range(0, listed):
            for S in itertools.combinations(cross, size):
                cert = closure_cert(5, E, list(S), L)
                if cert is not None:
                    found = (size, S, cert)
                    break
            if found:
                break
        if not found:
            report[key] = {'listed': listed, 'smaller': None}
            continue
        size, S, cert = found
        # keep only N literals actually used
        try:
            Ech, Cch, Nch, usedN = IC.check_cert(cert)
            ok = True
        except IC.Fail as ex:
            ok = f'FAIL {ex}'
        cert['source'] = {'archive': key.split(':')[0], 'archive_index': int(key.split(':')[1])}
        fn = os.path.join(outdir, key.replace(':', '_') + f'_N{size}_L{L}.json')
        json.dump(cert, open(fn, 'w'))
        report[key] = {'listed': listed, 'listed_N': ck[key][1], 'smaller': size,
                       'N': [[list(u), list(v)] for u, v in S], 'indep_check': ok,
                       'edges_subset_of_core': {frozenset(map(tuple, e)) for e in cert['edges']} <= set(byk[key]),
                       'file': fn}
    print(json.dumps(report, indent=1, default=str))
    json.dump(report, open(os.path.join(outdir, f'report_L{L}.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
