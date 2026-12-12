#!/usr/bin/env python3
"""Independent metric-power closure (my own implementation; does not import the track's or B1's code).

Least fixpoint of the rules accepted by indep_check.py, restricted to facts with |exponent| <= L:
  setting R{x_i,x_j}:1 ; edge R{u,v}:0 ;
  transfer  P(a,b,k), R{b,t}:m -> R{a,t}:m-k ;   chain P(a,b,k), P(b,e,l) -> P(a,e,k+l) ;
  eigen     P(a,a,k), k != 0 -> P(a,a,1) ;
  perp      R{a,b}:r1, R{a,c}:r2, R{d,b}:r1+delta, R{d,c}:r2+delta, b != c and
            (some R{b,c} or (r1 == r2 and {b,c} in N))  ->  P(a,d,delta) ;
  contradictions: R{a,a}:m ; P(a,b,k) together with any R{a,b}:m ; P(a,b,0) with {a,b} in N.
The fixpoint is unique (monotone rules), so the answer does not depend on the order of rule
application.  Used to recompute which archived cores are certifiable with N = {} / N = all cross
pairs, and to test the claimed irredundancy of the non-coincidence premises.

usage: my_closure.py OUT.json [--L 4] [--mode base|irred|both] [--procs 2]
"""
import argparse
import json
import os
import sys
import time


class Contra(Exception):
    pass


def closure(P, edges, Npairs, L):
    V = [(x, i) for x in range(P) for i in range(3)]
    nV = len(V)
    idx = {v: n for n, v in enumerate(V)}
    rel = [[set() for _ in range(nV)] for _ in range(nV)]
    orth = [[0] * (2 * L + 1) for _ in range(nV)]
    relany = [0] * nV
    prop = [[set() for _ in range(nV)] for _ in range(nV)]
    Nmask = [0] * nV
    for (u, v) in Npairs:
        a, b = idx[tuple(u)], idx[tuple(v)]
        Nmask[a] |= 1 << b
        Nmask[b] |= 1 << a
    Q = []

    def add_rel(a, b, m):
        if abs(m) > L or m in rel[a][b]:
            return
        if a == b:
            raise Contra('self_orthogonal')
        rel[a][b].add(m)
        rel[b][a].add(m)
        orth[a][m + L] |= 1 << b
        orth[b][m + L] |= 1 << a
        relany[a] |= 1 << b
        relany[b] |= 1 << a
        if prop[a][b]:
            raise Contra('positivity')
        Q.append((0, a, b, m))

    def add_prop(a, b, k):
        if abs(k) > L or (a == b and k == 0) or k in prop[a][b]:
            return
        prop[a][b].add(k)
        prop[b][a].add(-k)
        if a != b and rel[a][b]:
            raise Contra('positivity')
        if a != b and k == 0 and (Nmask[a] >> b) & 1:
            raise Contra('noncoinc')
        Q.append((1, a, b, k))

    def process():
        while Q:
            t, a, b, e = Q.pop()
            if t == 0:                       # new R{a,b}:e
                for x in range(nV):
                    for k in list(prop[x][a]):
                        add_rel(x, b, e - k)
                    for k in list(prop[x][b]):
                        add_rel(x, a, e - k)
            else:                            # new P(a,b,e): X_a = c K^e X_b
                for y in range(nV):
                    for m in list(rel[b][y]):
                        add_rel(a, y, m - e)
                    for m in list(rel[a][y]):
                        add_rel(b, y, m + e)
                for y in range(nV):
                    for l in list(prop[b][y]):
                        add_prop(a, y, e + l)
                    for l in list(prop[y][a]):
                        add_prop(y, b, l + e)
                if a == b and e != 0:
                    add_prop(a, a, 1)

    def perp_pass():
        added = False
        for a in range(nV):
            oa = orth[a]
            for d in range(a, nV):
                od = orth[d]
                for delta in range(-L, L + 1):
                    if a == d and delta <= 0:
                        continue
                    if delta in prop[a][d]:
                        continue
                    U = 0
                    found = False
                    for r in range(-L, L + 1):
                        r2 = r + delta
                        if r2 < -L or r2 > L:
                            continue
                        cm = oa[r + L] & od[r2 + L]
                        if not cm:
                            continue
                        mm = cm
                        while mm:
                            low = mm & -mm
                            b = low.bit_length() - 1
                            mm ^= low
                            if Nmask[b] & cm & ~low:
                                found = True
                                break
                        if found:
                            break
                        U |= cm
                    if not found and U:
                        mm = U
                        while mm:
                            low = mm & -mm
                            b = low.bit_length() - 1
                            mm ^= low
                            if relany[b] & U & ~low:
                                found = True
                                break
                    if found:
                        add_prop(a, d, delta)
                        added = True
        return added

    try:
        for x in range(P):
            for i in range(3):
                for j in range(i + 1, 3):
                    add_rel(idx[(x, i)], idx[(x, j)], 1)
        for (u, v) in edges:
            add_rel(idx[tuple(u)], idx[tuple(v)], 0)
        process()
        rounds = 0
        while True:
            rounds += 1
            if not perp_pass():
                break
            process()
        return {'contra': None, 'rounds': rounds,
                'n_prop': sum(len(prop[a][b]) for a in range(nV) for b in range(nV) if a < b) + sum(1 for a in range(nV) if prop[a][a]),
                'n_rel': sum(len(rel[a][b]) for a in range(nV) for b in range(nV) if a < b)}
    except Contra as ex:
        return {'contra': str(ex)}


def cross_pairs(P):
    V = [(x, i) for x in range(P) for i in range(3)]
    return [(u, v) for u in V for v in V if u < v and u[0] != v[0]]


def job_base(args):
    key, E, L = args
    E = [tuple(map(tuple, e)) for e in E]
    t = time.time()
    r0 = closure(5, E, [], L)
    rf = closure(5, E, cross_pairs(5), L)
    return key, {'noN': r0['contra'], 'fullN': rf['contra'], 'sec': round(time.time() - t, 3)}


def job_irred(args):
    key, E, Nl, L = args
    E = [tuple(map(tuple, e)) for e in E]
    Nl = [tuple(map(tuple, p)) for p in Nl]
    full = closure(5, E, Nl, L)['contra']
    drops = []
    for i in range(len(Nl)):
        drops.append(closure(5, E, Nl[:i] + Nl[i + 1:], L)['contra'])
    return key, {'with_N': full, 'drop_each': drops}


def main():
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--L', type=int, default=4)
    ap.add_argument('--mode', default='both')
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--limit', type=int, default=0)
    a = ap.parse_args()
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import indep_check as IC
    rows = IC.load_cores()
    if a.limit:
        rows = rows[:a.limit]
    ck = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'indep_check_results.json')))['cert_keys']
    res = {'L': a.L, 'mode': a.mode, 'n_cores': len(rows)}
    from multiprocessing import get_context
    ctx = get_context('spawn')
    t0 = time.time()
    with ctx.Pool(a.procs) as pool:
        if a.mode in ('base', 'both'):
            jobs = [(f'{t}:{k}', sorted(sorted(map(list, e)) for e in E), a.L) for t, k, E in rows]
            base = {}
            for key, r in pool.imap_unordered(job_base, jobs, chunksize=4):
                base[key] = r
                if len(base) % 100 == 0:
                    print(f'[{time.time()-t0:6.0f}s] base {len(base)}/{len(jobs)}', flush=True)
            res['base'] = base
        if a.mode in ('irred', 'both'):
            jobs = []
            for t, k, E in rows:
                key = f'{t}:{k}'
                if key in ck and ck[key][1]:
                    jobs.append((key, sorted(sorted(map(list, e)) for e in E), ck[key][1], a.L))
            irr = {}
            for key, r in pool.imap_unordered(job_irred, jobs, chunksize=2):
                irr[key] = r
            res['irred'] = irr
            print(f'[{time.time()-t0:6.0f}s] irred done {len(irr)}', flush=True)
    # summaries
    S = {}
    if 'base' in res:
        b = res['base']
        S['certified_fullN'] = sum(1 for r in b.values() if r['fullN'])
        S['certified_noN'] = sum(1 for r in b.values() if r['noN'])
        S['noN_but_not_fullN'] = sum(1 for r in b.values() if r['noN'] and not r['fullN'])
        claimed_cert = set(ck)
        claimed_noN = {k for k, v in ck.items() if not v[1]}
        mine_cert = {k for k, r in b.items() if r['fullN']}
        mine_noN = {k for k, r in b.items() if r['noN']}
        S['fullN_mine_minus_claimed'] = sorted(mine_cert - claimed_cert)
        S['fullN_claimed_minus_mine'] = sorted(claimed_cert - mine_cert)
        S['noN_mine_minus_claimed'] = sorted(mine_noN - claimed_noN)
        S['noN_claimed_minus_mine'] = sorted(claimed_noN - mine_noN)
        per = {}
        for k, r in b.items():
            tag = k.split(':')[0]
            d = per.setdefault(tag, {'cores': 0, 'certified_fullN': 0, 'certified_noN': 0})
            d['cores'] += 1
            d['certified_fullN'] += bool(r['fullN'])
            d['certified_noN'] += bool(r['noN'])
        S['per_source'] = per
    if 'irred' in res:
        ir = res['irred']
        S['irred_tested'] = len(ir)
        S['irred_with_N_certified'] = sum(1 for r in ir.values() if r['with_N'])
        S['irred_all_drops_fail'] = sum(1 for r in ir.values() if not any(r['drop_each']))
        S['irred_redundant_examples'] = [k for k, r in ir.items() if any(r['drop_each'])][:20]
    S['seconds'] = round(time.time() - t0, 1)
    res['summary'] = S
    json.dump(res, open(a.out, 'w'), indent=1)
    print(json.dumps(S, indent=1), flush=True)


if __name__ == '__main__':
    main()
