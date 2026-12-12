#!/usr/bin/env python3
"""My own exact checker (verifier of claim C1) for the combinatorial certificates used by routes A/B.
Written from the mathematical rules, not from check_coinc.py / check_certificates.py.

Facts: REL(a,b,m): a^* K^m b = 0 (symmetric in a,b);  PROP(a,b,k): a = lam K^k b, lam != 0
(PROP(a,b,k) == PROP(b,a,-k)).  K Hermitian positive definite, all vertex vectors nonzero.
Accepted derivations (each proved in the verifier report):
  setting  REL(x_i,x_j,1), i != j                  edge  REL(u,v,0), {u,v} in E
  coinc    PROP(u,v,0), {u,v} in C
  transfer PROP(a,b,k), REL(b,c,q)  =>  REL(a,c,q-k)
  chain    PROP(a,b,k), PROP(b,c,l) =>  PROP(a,c,k+l)
  eigen    PROP(a,a,k), k != 0      =>  PROP(a,a,1)
  perp     REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), b and K^j c independent => PROP(a,d,p-m)
           independence: an earlier REL(b,c,r) (any r), or j = 0 and {b,c} in N
Contradictions: REL(a,a,m);  PROP(a,b,k) with REL(a,b,m) (same unordered pair);  PROP(a,b,0), {a,b} in N.
The certificate's premise sets (E, C, N) are compared with the core used to build the CNF clause.
"""
import glob
import json
import os
import sys


class Fail(Exception):
    pass


def chk(c, msg):
    if not c:
        raise Fail(msg)


def vx(p):
    chk(isinstance(p, list) and len(p) == 2 and all(isinstance(t, int) for t in p), f'bad vertex {p}')
    return (p[0], p[1])


def check_cert(cert, core):
    P = cert['P']
    chk(cert['contradiction'] is not None, 'no contradiction')
    Es = {frozenset((vx(p[0]), vx(p[1]))) for p in cert.get('edges', [])}
    Cs = {frozenset((vx(p[0]), vx(p[1]))) for p in cert.get('coincidences', [])}
    Ns = {frozenset((vx(p[0]), vx(p[1]))) for p in cert.get('noncoincidences', [])}
    for S in (Es, Cs, Ns):
        for pr in S:
            a, b = tuple(pr)
            chk(a[0] != b[0], 'premise pair inside one setting')
            chk(0 <= a[0] < P and 0 <= b[0] < P and 0 <= a[1] < 3 and 0 <= b[1] < 3, 'range')
    coreE = {frozenset((tuple(p[0]), tuple(p[1]))) for p in core['E']}
    coreC = {frozenset((tuple(p[0]), tuple(p[1]))) for p in core.get('C', [])}
    coreN = {frozenset((tuple(p[0]), tuple(p[1]))) for p in core.get('N', [])}
    chk(Es <= coreE and Cs <= coreC and Ns <= coreN, 'certificate premises not contained in the core')
    exact_match = (Es == coreE and Cs == coreC and Ns == coreN)
    facts = {}

    def rel_of(fid):
        chk(fid in facts and facts[fid][0] == 'REL', f'premise {fid} is not an earlier REL')
        return facts[fid]

    def prop_of(fid):
        chk(fid in facts and facts[fid][0] == 'PROP', f'premise {fid} is not an earlier PROP')
        return facts[fid]

    def prop_orients(f):
        _, a, b, k = f
        return [(a, b, k), (b, a, -k)]

    def rel_orients(f):
        _, a, b, m = f
        return [(a, b, m), (b, a, m)]

    for f in cert['facts']:
        t, r = f['type'], f['rule']
        a, b = vx(f['a']), vx(f['b'])
        pr = f['premises']
        if t == 'REL':
            m = f['m']
            chk(type(m) is int, 'm')
            new = ('REL', a, b, m)
            if r == 'setting':
                chk(a[0] == b[0] and a[1] != b[1] and m == 1 and not pr, 'setting')
            elif r == 'edge':
                chk(frozenset((a, b)) in Es and m == 0 and not pr, 'edge not in E')
            elif r == 'transfer':
                chk(len(pr) == 2, 'transfer arity')
                P1, R1 = prop_of(pr[0]), rel_of(pr[1])
                ok = False
                for (A, B_, k) in prop_orients(P1):
                    for (B2, Cc, q) in rel_orients(R1):
                        if B_ != B2:
                            continue
                        for (X, Y, mm) in ((a, b, m), (b, a, m)):
                            if X == A and Y == Cc and mm == q - k:
                                ok = True
                chk(ok, 'transfer mismatch')
            else:
                raise Fail('unknown REL rule ' + r)
        elif t == 'PROP':
            k = f['k']
            chk(type(k) is int, 'k')
            new = ('PROP', a, b, k)
            if r == 'coinc':
                chk(frozenset((a, b)) in Cs and k == 0 and not pr, 'coinc not in C')
            elif r == 'chain':
                chk(len(pr) == 2, 'chain arity')
                F1, F2 = prop_of(pr[0]), prop_of(pr[1])
                ok = False
                for (A, B_, k1) in prop_orients(F1):
                    for (B2, Cc, k2) in prop_orients(F2):
                        if B_ == B2:
                            for (X, Y, kk) in ((a, b, k), (b, a, -k)):
                                if X == A and Y == Cc and kk == k1 + k2:
                                    ok = True
                chk(ok, 'chain mismatch')
            elif r == 'eigen':
                chk(len(pr) == 1, 'eigen arity')
                F1 = prop_of(pr[0])
                chk(F1[1] == F1[2] and F1[3] != 0, 'eigen premise must be PROP(a,a,k), k != 0')
                chk(a == b == F1[1] and k == 1, 'eigen conclusion must be PROP(a,a,1)')
            elif r == 'perp':
                chk(len(pr) == 4, 'perp arity')
                Rs = [rel_of(x) for x in pr]
                bb, cc = vx(f['pair'][0]), vx(f['pair'][1])
                j = f['j']
                chk(type(j) is int, 'j')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    Fi = rel_of(ind['fact'])
                    chk(frozenset((Fi[1], Fi[2])) == frozenset((bb, cc)) and bb != cc, 'indep REL must join b and c')
                elif ind['kind'] == 'noncoinc':
                    chk(j == 0 and frozenset((bb, cc)) in Ns, 'noncoinc independence needs j = 0 and {b,c} in N')
                else:
                    raise Fail('unknown independence kind')
                # find A, D, m, p with REL(A,bb,m), REL(A,cc,m+j), REL(D,bb,p), REL(D,cc,p+j)
                # conclusion PROP(a,b,k) or PROP(b,a,-k) must equal PROP(A,D,p-m)
                def has(X, Y, mm, which):
                    F = Rs[which]
                    return any(o == (X, Y, mm) for o in rel_orients(F))
                ok = False
                for (A, D, kk) in ((a, b, k), (b, a, -k)):
                    R0 = Rs[0]
                    for (X, Y, m0) in rel_orients(R0):
                        if X != A or Y != bb:
                            continue
                        if not has(A, cc, m0 + j, 1):
                            continue
                        for (X2, Y2, p0) in rel_orients(Rs[2]):
                            if X2 != D or Y2 != bb:
                                continue
                            if has(D, cc, p0 + j, 3) and kk == p0 - m0:
                                ok = True
                chk(ok, 'perp mismatch')
            else:
                raise Fail('unknown PROP rule ' + r)
        else:
            raise Fail('unknown fact type')
        chk(f['id'] not in facts, 'duplicate id')
        facts[f['id']] = new
    con = cert['contradiction']
    if con['rule'] == 'self_orthogonal':
        F = rel_of(con['fact'])
        chk(F[1] == F[2], 'self_orthogonal needs REL(a,a,m)')
    elif con['rule'] == 'positivity':
        Fp, Fr = prop_of(con['prop']), rel_of(con['rel'])
        chk(frozenset((Fp[1], Fp[2])) == frozenset((Fr[1], Fr[2])), 'positivity pair mismatch')
        if Fp[1] == Fp[2]:
            chk(Fr[1] == Fr[2] == Fp[1], 'positivity pair mismatch (diag)')
    elif con['rule'] == 'noncoinc':
        F = prop_of(con['fact'])
        chk(F[3] == 0 and frozenset((F[1], F[2])) in Ns and F[1] != F[2], 'noncoinc contradiction')
    else:
        raise Fail('unknown contradiction')
    return exact_match


ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'

if __name__ == '__main__':
    out = {}
    st = json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')))
    res = []
    for k, inf in enumerate(st['core_info']):
        cert = json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/certificates', inf['cert_file'])))
        try:
            em = check_cert(cert, {'E': st['cores'][k], 'C': [], 'N': []})
            res.append({'core': k, 'ok': True, 'exact_premises': em, 'distinct_rays_flag': cert['assumptions'].get('distinct_rays'),
                        'C': len(cert.get('coincidences', [])), 'N': len(cert.get('noncoincidences', []))})
        except Fail as e:
            res.append({'core': k, 'ok': False, 'why': str(e)})
    out['routeA_B2'] = {'checked': len(res), 'ok': sum(r['ok'] for r in res), 'rows': res}
    st2 = json.load(open(os.path.join(ROOT, 'round2/steered/coincident/runs/P4B11_fresh.json')))
    res = []
    for k, inf in enumerate(st2['core_info']):
        cert = json.load(open(os.path.join(ROOT, 'round2/steered/coincident/certs/P4B11_fresh', inf['cert_file'])))
        try:
            em = check_cert(cert, st2['cores'][k])
            res.append({'core': k, 'ok': True, 'exact_premises': em,
                        'C': len(cert.get('coincidences', [])), 'N': len(cert.get('noncoincidences', []))})
        except Fail as e:
            res.append({'core': k, 'ok': False, 'why': str(e)})
    out['routeB_fresh'] = {'checked': len(res), 'ok': sum(r['ok'] for r in res), 'rows': res}
    # negative controls: mutate certificates (drop an edge from the core / flip a power) -> must fail
    import copy
    import random
    rng = random.Random(5)
    neg = {'tried': 0, 'rejected': 0}
    certs = []
    for k, inf in enumerate(st['core_info']):
        certs.append((json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/certificates', inf['cert_file']))),
                      {'E': st['cores'][k], 'C': [], 'N': []}))
    for trial in range(300):
        cert, core = copy.deepcopy(rng.choice(certs))
        kind = rng.choice(['drop_edge', 'power', 'vertex'])
        if kind == 'drop_edge':
            used = [f for f in cert['facts'] if f['rule'] == 'edge']
            f = rng.choice(used)
            core = {'E': [p for p in core['E'] if frozenset(map(tuple, p)) != frozenset((tuple(f['a']), tuple(f['b'])))], 'C': [], 'N': []}
            cert['edges'] = core['E']
        elif kind == 'power':
            fs = [f for f in cert['facts'] if f['rule'] in ('transfer', 'perp', 'chain')]
            f = rng.choice(fs)
            if 'm' in f:
                f['m'] += rng.choice([-1, 1])
            else:
                f['k'] += rng.choice([-1, 1])
        else:
            fs = [f for f in cert['facts'] if f['rule'] in ('transfer', 'perp')]
            f = rng.choice(fs)
            f['b'] = [f['b'][0], (f['b'][1] + 1) % 3]
        neg['tried'] += 1
        try:
            check_cert(cert, core)
        except Fail:
            neg['rejected'] += 1
        except Exception:
            neg['rejected'] += 1
    out['negative_controls'] = neg
    print(json.dumps({k: ({kk: vv for kk, vv in v.items() if kk != 'rows'} if isinstance(v, dict) else v) for k, v in out.items()}))
    bad = [r for key in ('routeA_B2', 'routeB_fresh') for r in out[key]['rows'] if not r['ok'] or not r['exact_premises']]
    print('non-ok or non-exact rows:', bad)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'my_certcheck.json'), 'w'), indent=1)
