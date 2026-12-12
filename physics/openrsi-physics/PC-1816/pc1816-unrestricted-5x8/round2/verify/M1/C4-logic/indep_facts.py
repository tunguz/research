#!/usr/bin/env python3
"""Independent re-implementation (standard library only) of the derivation-rule checks of the 29 M1
certificates, plus the bookkeeping links of the algebraic part (which facts the expressions and residuals
cite, with orientation).  Together with numeric_recheck.py (which rebuilds the vectors and evaluates the
identity numerically) this re-verifies every certificate without check_certificates.py.

Rules (K Hermitian positive definite; REL(a,b,m): a^* K^m b = 0; PROP(a,b,k): a = c K^k b, c != 0):
  setting   a, b distinct outcomes of one setting, m = 1
  edge      {a, b} an edge of the core, m = 0
  transfer  PROP(a,x,k), REL(x,b,q)            => REL(a,b,q-k)
  chain     PROP(a,x,k1), PROP(x,b,k2)         => PROP(a,b,k1+k2)
  eigen     PROP(a,a,k), k != 0                => PROP(a,a,1)
  perp      REL(a,y,m), REL(a,z,m+j), REL(d,y,p), REL(d,z,p+j), y != z, REL(y,z,r) known
            => PROP(a,d,p-m), excluding a = d with p = m
Writes indep_facts.json.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))


def V(x):
    return (int(x[0]), int(x[1]))


def rel_or(f):
    a, b, m = V(f['a']), V(f['b']), f['m']
    return {(a, b, m), (b, a, m)}


def prop_or(f):
    a, b, k = V(f['a']), V(f['b']), f['k']
    return {(a, b, k), (b, a, -k)}


def check(cert):
    errs = []
    P = cert['P']
    edges = {frozenset((V(u), V(v))) for u, v in cert['edges']}
    for e in edges:
        u, v = tuple(e)
        if u[0] == v[0] or not all(0 <= w[0] < P and 0 <= w[1] < 3 for w in (u, v)):
            errs.append(f'bad edge {e}')
    F = {}
    for f in cert['facts']:
        fid = f['id']
        if fid in F:
            errs.append(f'dup id {fid}')
        if any(p not in F for p in f['premises']):
            errs.append(f'{fid}: premise not established')
            F[fid] = f
            continue
        a, b = V(f['a']), V(f['b'])
        pr = [F[p] for p in f['premises']]
        ok = False
        if f['type'] == 'REL':
            m = f['m']
            if not isinstance(m, int):
                errs.append(f'{fid}: non-int m')
            if f['rule'] == 'setting':
                ok = a[0] == b[0] and a != b and m == 1 and not pr
            elif f['rule'] == 'edge':
                ok = frozenset((a, b)) in edges and m == 0 and not pr
            elif f['rule'] == 'transfer' and len(pr) == 2:
                p, r = pr
                if p['type'] == 'PROP' and r['type'] == 'REL':
                    ok = any(pa == a and ra == pb and rb == b and m == q - k
                             for pa, pb, k in prop_or(p) for ra, rb, q in rel_or(r))
        elif f['type'] == 'PROP':
            k = f['k']
            if not isinstance(k, int):
                errs.append(f'{fid}: non-int k')
            if f['rule'] == 'chain' and len(pr) == 2:
                p1, p2 = pr
                if p1['type'] == p2['type'] == 'PROP':
                    ok = any(x1 == a and y1 == x2 and y2 == b and k == k1 + k2
                             for x1, y1, k1 in prop_or(p1) for x2, y2, k2 in prop_or(p2))
            elif f['rule'] == 'eigen' and len(pr) == 1:
                p1 = pr[0]
                ok = (p1['type'] == 'PROP' and V(p1['a']) == V(p1['b']) == a == b and p1['k'] != 0 and k == 1)
            elif f['rule'] == 'perp' and len(pr) == 4 and all(r['type'] == 'REL' for r in pr):
                y, z = V(f['pair'][0]), V(f['pair'][1])
                j = f['j']
                ind = f['indep']
                indep_ok = (ind['kind'] == 'rel' and ind['fact'] in F and F[ind['fact']]['type'] == 'REL'
                            and {V(F[ind['fact']]['a']), V(F[ind['fact']]['b'])} == {y, z} and y != z)
                # look for an assignment of the four premises (any order) to the four roles
                import itertools
                for r1, r2, r3, r4 in itertools.permutations(pr):
                    ms = [x[2] for x in rel_or(r1) if x[0] == a and x[1] == y]
                    ns = [x[2] for x in rel_or(r2) if x[0] == a and x[1] == z]
                    ps = [x[2] for x in rel_or(r3) if x[0] == b and x[1] == y]
                    qs = [x[2] for x in rel_or(r4) if x[0] == b and x[1] == z]
                    for mm in ms:
                        for nn in ns:
                            for pp in ps:
                                for qq in qs:
                                    if nn - mm == j and qq - pp == j and k == pp - mm and not (a == b and mm == pp):
                                        ok = ok or indep_ok
        if not ok:
            errs.append(f'fact {fid} ({f["type"]} {f["rule"]}) not justified')
        F[fid] = f
    if cert['method'] != 'algebraic':
        errs.append('not algebraic')
        return errs
    R = cert['reference']
    seen = set()
    for s in cert['expressions']:
        v = V(s['v'])
        if v in seen:
            errs.append(f'expr {v} twice')
        if s['rule'] == 'REF':
            if v[0] != R:
                errs.append('REF outside reference')
        elif s['rule'] == 'PROPX':
            p = F.get(s['prop'])
            w = V(s['w'])
            if p is None or p['type'] != 'PROP' or (v, w, s['k']) not in prop_or(p) or w not in seen:
                errs.append(f'PROPX for {v} not backed by its PROP fact')
        elif s['rule'] == 'CROSS':
            if not (len(s['rels']) == len(s['w']) == len(s['m']) == 2):
                errs.append(f'CROSS for {v}: not exactly two relations')
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                r = F.get(rid)
                w = V(w)
                if r is None or r['type'] != 'REL' or (v, w, m) not in rel_or(r) or w not in seen or w == v:
                    errs.append(f'CROSS for {v} not backed by REL fact {rid}')
        else:
            errs.append('unknown expression rule')
        seen.add(v)
    for r in cert['residuals']:
        f = F.get(r['rel'])
        a, b = V(r['a']), V(r['b'])
        if f is None or f['type'] != 'REL' or (a, b, r['m']) not in rel_or(f) or a not in seen or b not in seen:
            errs.append(f'residual {a},{b} not backed by REL fact')
    ps = cert['positivstellensatz']
    if not any(float(eval_frac(t['coef'])) > 0 and all(not nm.startswith('sq') for nm in t['atoms'])
               for t in ps['terms']):
        errs.append('no strictly positive term')
    if any(eval_frac(t['coef']) < 0 for t in ps['terms']):
        errs.append('negative coefficient')
    for mlt in ps['multipliers']:
        if not 0 <= mlt['residual'] < len(cert['residuals']) or mlt['part'] not in ('re', 'im'):
            errs.append('bad multiplier')
    return errs


def eval_frac(x):
    from fractions import Fraction
    return Fraction(x)


def main():
    out = {}
    nbad = 0
    for i in range(29):
        cert = json.load(open(os.path.join(EX, 'certificates', f'M1_core{i:04d}.json')))
        e = check(cert)
        out[i] = e
        nbad += bool(e)
        print(i, 'OK' if not e else e[:5], flush=True)
    json.dump({'per_certificate_errors': out, 'n_with_errors': nbad}, open(os.path.join(HERE, 'indep_facts.json'), 'w'),
              indent=1)
    print('certificates with errors:', nbad)


if __name__ == '__main__':
    main()
