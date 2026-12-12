#!/usr/bin/env python3
"""Independent re-check (verifier for claim M2/C1) of
  (1) the combinatorial certificates behind route A (B2's 25 edge-only cores) and route B (27 fresh cores),
      with a checker written from scratch here (not importing check_coinc.py / check_certificates.py);
  (2) that the cores used by final_c.py (state files) are exactly the certificate premises;
  (3) that every clause of each archived CNF is one of: a base clause of cmodel.build (P=4, B=11),
      a lex-leader clause, or the block clause of a relabelling image of a certified core
      (orbits recomputed here over the full group S_4 x S_3^4), and multiset equality.

Semantics used (my own statement): K Hermitian positive definite 3x3, nonzero X_v in C^3;
  REL(a,b,m): a^* K^m b = 0       (symmetric in a,b)
  PROP(a,b,k): a = c K^k b, c != 0  (PROP(a,b,k) <=> PROP(b,a,-k))
Valid rules: setting (K-orthogonality in a setting), edge, coinc, transfer, chain, eigen (any power),
perp (unique common perpendicular), contradictions positivity / self-orthogonal / noncoinc.
"""
import gzip
import itertools
import json
import os
import sys
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TR = os.path.join(ROOT, 'round2', 'steered', 'coincident')
OUT = os.path.join(ROOT, 'round2', 'verify', 'M2', 'C1-logic')


class Fail(Exception):
    pass


def req(c, msg):
    if not c:
        raise Fail(msg)


def vert(x, P):
    req(isinstance(x, list) and len(x) == 2 and all(isinstance(t, int) and not isinstance(t, bool) for t in x), 'vertex')
    req(0 <= x[0] < P and 0 <= x[1] < 3, 'vertex range')
    return (x[0], x[1])


def pairset(lst, P):
    s = set()
    for p in lst:
        a, b = vert(p[0], P), vert(p[1], P)
        req(a[0] != b[0], 'premise pair inside one setting')
        s.add(frozenset((a, b)))
    return s


def my_check(cert):
    req(cert['method'] == 'combinatorial', 'only combinatorial certificates are handled here')
    req(not cert.get('assumptions', {}).get('distinct_rays'), 'distinct-ray assumption')
    P = cert['P']
    req(P == 4, 'P')
    E = pairset(cert.get('edges', []), P)
    C = pairset(cert.get('coincidences', []), P)
    N = pairset(cert.get('noncoincidences', []), P)
    req(not (C & N), 'C and N overlap')
    rels = {}   # id -> (frozenset{a,b} or (a,), a, b, m)
    props = {}  # id -> (a, b, k)
    order = []
    for f in cert['facts']:
        fid = f['id']
        req(fid not in rels and fid not in props, 'duplicate id')
        for q in f['premises']:
            req(q in rels or q in props, 'premise not yet established')
        a, b = vert(f['a'], P), vert(f['b'], P)
        r = f['rule']
        if f['type'] == 'REL':
            m = f['m']
            req(isinstance(m, int), 'm')
            if r == 'setting':
                req(a[0] == b[0] and a != b and m == 1 and not f['premises'], 'setting')
            elif r == 'edge':
                req(frozenset((a, b)) in E and m == 0 and not f['premises'], 'edge')
            elif r == 'transfer':
                req(len(f['premises']) == 2, 'transfer arity')
                q1, q2 = f['premises']
                req(q1 in props and q2 in rels, 'transfer types')
                pa, pb, k = props[q1]
                ra, rb, rm = rels[q2]
                ok = False
                # PROP(x, y, kk): x = c K^kk y ; REL(y, z, rm) => REL(x, z, rm - kk)
                for (x, y, kk) in ((pa, pb, k), (pb, pa, -k)):
                    for (y2, z) in ((ra, rb), (rb, ra)):
                        if y2 == y and {x, z} == {a, b} and m == rm - kk:
                            ok = True
                req(ok, 'transfer mismatch')
            else:
                raise Fail('unknown REL rule ' + r)
            rels[fid] = (a, b, m)
        elif f['type'] == 'PROP':
            k = f['k']
            req(isinstance(k, int), 'k')
            if r == 'coinc':
                req(frozenset((a, b)) in C and k == 0 and not f['premises'], 'coinc')
            elif r == 'chain':
                req(len(f['premises']) == 2 and all(q in props for q in f['premises']), 'chain types')
                (x1, y1, k1), (x2, y2, k2) = props[f['premises'][0]], props[f['premises'][1]]
                ok = False
                for (u1, w1, l1) in ((x1, y1, k1), (y1, x1, -k1)):
                    for (u2, w2, l2) in ((x2, y2, k2), (y2, x2, -k2)):
                        if w1 == u2 and ((u1, w2, l1 + l2) == (a, b, k) or (w2, u1, -(l1 + l2)) == (a, b, k)):
                            ok = True
                req(ok, 'chain mismatch')
            elif r == 'eigen':
                req(len(f['premises']) == 1 and f['premises'][0] in props, 'eigen types')
                x, y, kk = props[f['premises'][0]]
                req(x == y == a == b and kk != 0, 'eigen mismatch')   # any target power is valid
            elif r == 'perp':
                req(len(f['premises']) == 4 and all(q in rels for q in f['premises']), 'perp types')
                bb, cc = vert(f['pair'][0], P), vert(f['pair'][1], P)
                req(bb != cc, 'perp pair equal')
                prem = [rels[q] for q in f['premises']]

                def expo(R, x, y):
                    if {R[0], R[1]} == {x, y} and len({R[0], R[1]}) == len({x, y}):
                        return R[2]
                    return None
                found = False
                for perm in itertools.permutations(range(4)):
                    m1 = expo(prem[perm[0]], a, bb)
                    m2 = expo(prem[perm[1]], a, cc)
                    p1 = expo(prem[perm[2]], b, bb)
                    p2 = expo(prem[perm[3]], b, cc)
                    if None in (m1, m2, p1, p2):
                        continue
                    j = m2 - m1
                    if p2 - p1 != j or k != p1 - m1:
                        continue
                    # independence of bb and K^j cc
                    ind = f['indep']
                    if ind['kind'] == 'rel':
                        q = ind['fact']
                        if q in rels and {rels[q][0], rels[q][1]} == {bb, cc}:
                            found = True
                    elif ind['kind'] == 'noncoinc':
                        if j == 0 and frozenset((bb, cc)) in N:
                            found = True
                    if found:
                        break
                req(found, 'perp mismatch')
                req(not (a == b and k == 0), 'trivial perp')
            else:
                raise Fail('unknown PROP rule ' + r)
            req(not (a == b and k == 0), 'trivial PROP')
            props[fid] = (a, b, k)
        else:
            raise Fail('fact type')
        order.append(fid)
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        req(c['prop'] in props and c['rel'] in rels, 'positivity ids')
        p, rr = props[c['prop']], rels[c['rel']]
        req({p[0], p[1]} == {rr[0], rr[1]}, 'positivity pair')
    elif c['rule'] == 'self_orthogonal':
        req(c['fact'] in rels and rels[c['fact']][0] == rels[c['fact']][1], 'self orth')
    elif c['rule'] == 'noncoinc':
        req(c['fact'] in props, 'noncoinc id')
        p = props[c['fact']]
        req(p[2] == 0 and p[0] != p[1] and frozenset((p[0], p[1])) in N, 'noncoinc')
    else:
        raise Fail('contradiction rule')
    return E, C, N


def canon(u, v):
    return (u, v) if u < v else (v, u)


def orbit(E, C, N, P=4):
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            f = lambda w: (sig[w[0]], pis[w[0]][w[1]])
            mp = lambda S: frozenset(canon(f(tuple(sorted(p))[0]), f(tuple(sorted(p))[1])) for p in S)
            out.add((mp(E), mp(C), mp(N)))
    return out


def main():
    res = {}
    # ---------------- route A: B2 certificates
    b2dir = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
    st2 = json.load(open(os.path.join(b2dir, 'state_fresh.json')))
    coresA = []
    okA = 0
    for k, inf in enumerate(st2['core_info']):
        cert = json.load(open(os.path.join(b2dir, 'certificates', inf['cert_file'])))
        E, C, N = my_check(cert)
        req(not C and not N, 'B2 core has C/N')
        saved = {frozenset((tuple(p[0]), tuple(p[1]))) for p in st2['cores'][k]}
        req(saved == E, f'B2 core {k} differs from its certificate')
        coresA.append((E, C, N))
        okA += 1
    res['routeA_certs_ok'] = okA
    # ---------------- route B: fresh certificates
    st = json.load(open(os.path.join(TR, 'runs', 'P4B11_fresh.json')))
    coresB = []
    okB = 0
    kinds = Counter()
    for k, inf in enumerate(st['core_info']):
        cert = json.load(open(os.path.join(TR, 'certs', 'P4B11_fresh', inf['cert_file'])))
        E, C, N = my_check(cert)
        cj = st['cores'][k]
        for key, S in (('E', E), ('C', C), ('N', N)):
            saved = {frozenset((tuple(p[0]), tuple(p[1]))) for p in cj[key]}
            req(saved == S, f'route B core {k} {key} differs from its certificate')
        coresB.append((E, C, N))
        kinds[(len(C), len(N))] += 1
        okB += 1
    res['routeB_certs_ok'] = okB
    res['routeB_C_N_hist'] = {f'C{a}_N{b}': v for (a, b), v in sorted(kinds.items())}
    print(json.dumps(res), flush=True)
    # ---------------- CNF composition
    sys.path.insert(0, TR)
    import cmodel as M
    clauses, pool, info = M.build(4, 11, coinc=True, tri_extra=True, general_t3=True)
    lex = M.lex_clauses(4, pool)
    base = Counter(tuple(sorted(c)) for c in clauses + lex)

    def block(img):
        E, C, N = img
        cl = [-pool.obj2id[('e',) + p] for p in E] + [-pool.obj2id[('c',) + p] for p in C] + \
             [pool.obj2id[('c',) + p] for p in N]
        return tuple(sorted(cl))

    for name, cores, fn in (('routeA', coresA, 'P4B11_coinc_B2.cnf.gz'), ('routeB', coresB, 'P4B11_coinc_fresh.cnf.gz')):
        want = Counter(base)
        allowed_blocks = set()
        for (E, C, N) in cores:
            for img in orbit(E, C, N):
                bc = block(img)
                want[bc] += 1
                allowed_blocks.add(bc)
        fileC = Counter()
        hdr = None
        with gzip.open(os.path.join(TR, 'proof', fn), 'rt') as f:
            for line in f:
                if line.startswith('c'):
                    continue
                if line.startswith('p'):
                    hdr = line.split()
                    continue
                lits = list(map(int, line.split()))
                req(lits[-1] == 0 and 0 not in lits[:-1], 'clause line')
                fileC[tuple(sorted(lits[:-1]))] += 1
        not_allowed = [c for c in fileC if c not in base and c not in allowed_blocks]
        r = {'file_clauses': sum(fileC.values()), 'header': hdr, 'expected_clauses': sum(want.values()),
             'multiset_equal': fileC == want, 'file_clauses_not_in_base_lex_or_certified_blocks': len(not_allowed),
             'base_plus_lex': sum(base.values()), 'block_images': len(allowed_blocks)}
        res[name + '_cnf'] = r
        print(name, json.dumps(r), flush=True)
    json.dump(res, open(os.path.join(OUT, 'indep_cert_cnf_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
