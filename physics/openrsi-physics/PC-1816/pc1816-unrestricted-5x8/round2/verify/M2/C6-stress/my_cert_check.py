#!/usr/bin/env python3
"""Second, independently written checker (verifier C6-stress) for the combinatorial certificates of
track M2 (rules as documented in check_coinc.py; implementation written from scratch, standard library).
Semantics: REL(a,b,m): a^* K^m b = 0;  PROP(a,b,k): a = c K^k b, c != 0;  K Hermitian PD.
Also checks that each certificate's premises equal the saved core in the state file.
usage: my_cert_check.py CERT_DIR STATE.json"""
import json
import os
import sys


def T(v):
    assert isinstance(v, list) and len(v) == 2 and all(isinstance(t, int) for t in v)
    return (v[0], v[1])


def pair(a, b):
    return frozenset((a, b))


def check(cert, core=None):
    assert cert['method'] == 'combinatorial'
    assert not cert.get('assumptions', {}).get('distinct_rays')
    P = cert['P']
    rng = lambda v: 0 <= v[0] < P and 0 <= v[1] < 3
    E = {pair(T(p[0]), T(p[1])) for p in cert.get('edges', [])}
    C = {pair(T(p[0]), T(p[1])) for p in cert.get('coincidences', [])}
    N = {pair(T(p[0]), T(p[1])) for p in cert.get('noncoincidences', [])}
    for S in (E, C, N):
        for p in S:
            a, b = tuple(p)
            assert a[0] != b[0] and rng(a) and rng(b)
    assert not (C & N)
    if core is not None:
        assert E == {pair(T(p[0]), T(p[1])) for p in core['E']}
        assert C == {pair(T(p[0]), T(p[1])) for p in core['C']}
        assert N == {pair(T(p[0]), T(p[1])) for p in core['N']}
    F = {}
    for f in cert['facts']:
        i = f['id']
        assert i not in F
        for q in f['premises']:
            assert q in F
        a, b = T(f['a']), T(f['b'])
        assert rng(a) and rng(b)
        pr = [F[q] for q in f['premises']]
        if f['type'] == 'REL':
            m = f['m']
            if f['rule'] == 'setting':
                assert a[0] == b[0] and a != b and m == 1 and not pr
            elif f['rule'] == 'edge':
                assert pair(a, b) in E and m == 0 and not pr
            elif f['rule'] == 'transfer':
                assert len(pr) == 2
                p, r = pr
                assert p[0] == 'PROP' and r[0] == 'REL'
                ok = False
                for (x, y, k) in ((p[1], p[2], p[3]), (p[2], p[1], -p[3])):
                    if x != a:
                        continue
                    # need REL(y, b, q) with m = q - k
                    if r[1] == pair(y, b) and m == r[2] - k:
                        ok = True
                assert ok, 'transfer'
            else:
                raise AssertionError('REL rule')
            F[i] = ('REL', pair(a, b), m)
        elif f['type'] == 'PROP':
            k = f['k']
            assert not (a == b and k == 0)
            if f['rule'] == 'coinc':
                assert pair(a, b) in C and k == 0 and not pr
            elif f['rule'] == 'chain':
                assert len(pr) == 2 and pr[0][0] == pr[1][0] == 'PROP'
                ok = False
                for (x1, y1, k1) in ((pr[0][1], pr[0][2], pr[0][3]), (pr[0][2], pr[0][1], -pr[0][3])):
                    for (x2, y2, k2) in ((pr[1][1], pr[1][2], pr[1][3]), (pr[1][2], pr[1][1], -pr[1][3])):
                        if x1 == a and y1 == x2 and y2 == b and k == k1 + k2:
                            ok = True
                assert ok, 'chain'
            elif f['rule'] == 'eigen':
                assert len(pr) == 1 and pr[0][0] == 'PROP'
                assert pr[0][1] == pr[0][2] == a == b and pr[0][3] != 0 and k == 1
            elif f['rule'] == 'perp':
                assert len(pr) == 4 and all(q[0] == 'REL' for q in pr)
                bb, cc = T(f['pair'][0]), T(f['pair'][1])
                j = f['j']
                assert bb != cc
                assert pr[0][1] == pair(a, bb) and pr[1][1] == pair(a, cc)
                assert pr[2][1] == pair(b, bb) and pr[3][1] == pair(b, cc)
                m, n, p_, q = pr[0][2], pr[1][2], pr[2][2], pr[3][2]
                assert n == m + j and q == p_ + j and k == p_ - m
                assert not (a == b and m == p_)
                ind = f['indep']
                if ind['kind'] == 'rel':
                    r = F[ind['fact']]
                    assert r[0] == 'REL' and r[1] == pair(bb, cc)
                elif ind['kind'] == 'noncoinc':
                    assert j == 0 and pair(bb, cc) in N
                else:
                    raise AssertionError('indep kind')
            else:
                raise AssertionError('PROP rule')
            F[i] = ('PROP', a, b, k)
        else:
            raise AssertionError('type')
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = F[c['prop']], F[c['rel']]
        assert p[0] == 'PROP' and r[0] == 'REL' and pair(p[1], p[2]) == r[1]
    elif c['rule'] == 'self_orthogonal':
        r = F[c['fact']]
        assert r[0] == 'REL' and len(r[1]) == 1
    elif c['rule'] == 'noncoinc':
        p = F[c['fact']]
        assert p[0] == 'PROP' and p[3] == 0 and p[1] != p[2] and pair(p[1], p[2]) in N
    else:
        raise AssertionError('contradiction rule')
    return True


def main():
    d, stf = sys.argv[1], sys.argv[2]
    st = json.load(open(stf))
    ok = bad = 0
    fails = []
    for k, inf in enumerate(st['core_info']):
        cert = json.load(open(os.path.join(d, inf['cert_file'])))
        try:
            assert cert['source']['core_index'] == k
            check(cert, st['cores'][k])
            ok += 1
        except (AssertionError, KeyError, TypeError) as ex:
            bad += 1
            fails.append((inf['cert_file'], str(ex)))
    print(json.dumps({'checked': ok + bad, 'ok': ok, 'failed': bad, 'fails': fails[:10]}))


if __name__ == '__main__':
    main()
