#!/usr/bin/env python3
"""Independent re-check of claim C3 (track M2): archived 5x8 cores re-certified in the
coincident-ray model.  Standard library only.  Written from scratch from the mathematical
statement; it does NOT import or reuse check_coinc.py / cclosure.py / exact_engine.py.

Semantics (my own derivation).  A realization of a core (E, C, N) is a Hermitian positive definite
3x3 matrix K and nonzero vectors X_v (v = (x, i), x < P, i < 3) with
   X_{x,i}^* K X_{x,j} = 0 (i != j),  X_u^* X_v = 0 for {u,v} in E,  X_u ~ X_v for {u,v} in C,
   X_u, X_v linearly independent for {u,v} in N.
Facts:  R{a,b}:m  <=>  X_a^* K^m X_b = 0   (symmetric in a,b because K^m is Hermitian)
        P(a,b,k)  <=>  X_a = c K^k X_b, c != 0   (equivalently P(b,a,-k))
For every fact of a certificate I recompute the SET of conclusions its premises allow under the
rule named, and accept only if the stated conclusion is in that set (up to the symmetries above).
Rules (each proved valid in the docstring of the corresponding function below).

Also: recounts the archived cores (dedup in the order used by the track), matches every
certificate file to its archived core (edges must be a subset of that core's edges, C must be
empty, N must consist of cross-setting pairs), and recomputes the summary numbers of lib/P5.json.
usage: indep_check.py OUT.json
"""
import itertools
import json
import os
import sys
from collections import Counter

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CO = ROOT + '/round2/steered/coincident'
SOURCES = [('nonmaxB8', ROOT + '/nonmax/results/cegar_B8_state.json'),
           ('B1X5', ROOT + '/attack/exact/certify/exact_cegar_X5_state.json'),
           ('A3main', ROOT + '/attack/state/cegar5x8/results/state.json'),
           ('A3coinc', ROOT + '/attack/state/cegar5x8/results/coincident_state.json')]
P = 5


class Fail(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise Fail(msg)


def vert(v):
    req(isinstance(v, list) and len(v) == 2 and all(type(t) is int for t in v), f'bad vertex {v!r}')
    req(0 <= v[0] < P and 0 <= v[1] < 3, f'vertex out of range {v!r}')
    return (v[0], v[1])


# canonical forms -----------------------------------------------------------------------------
def crel(a, b, m):
    return ('R', frozenset((a, b)), m)


def cprop(a, b, k):
    if a == b:
        return ('P', a, a, abs(k))          # X_a = c K^k X_a  <=>  X_a = c^-1 K^-k X_a
    return ('P', a, b, k) if a < b else ('P', b, a, -k)


def rel_pair(r):
    """(u, v, m) of a REL conclusion; for a self pair u == v."""
    s = sorted(r[1])
    return (s[0], s[-1], r[2])


def prop_orients(p):
    _, a, b, k = p
    return [(a, b, k), (b, a, -k)]


# rules -----------------------------------------------------------------------------------------
def transfer(p, r):
    """P(a,b,k): X_a = c K^k X_b.  R{s,t}:m.  If b in {s,t} with partner t:
       X_a^* K^(m-k) X_t = conj(c) X_b^* K^k K^(m-k) X_t = conj(c) X_b^* K^m X_t = 0  ->  R{a,t}:m-k."""
    out = set()
    u, v, m = rel_pair(r)
    for (a, b, k) in prop_orients(p):
        for (s, t) in ((u, v), (v, u)):
            if s == b:
                out.add(crel(a, t, m - k))
    return out


def chain(p1, p2):
    """X_a = c K^k X_b, X_b = d K^l X_e  ->  X_a = cd K^(k+l) X_e."""
    out = set()
    for (a, b, k) in prop_orients(p1):
        for (b2, e, l) in prop_orients(p2):
            if b == b2:
                out.add(cprop(a, e, k + l))
    return out


def eigen(p):
    """X_a = c K^k X_a with k != 0: X_a is an eigenvector of K^k; K PD, lambda -> lambda^k injective on
       (0, inf), so X_a is an eigenvector of K  ->  P(a,a,1)."""
    _, a, b, k = p
    if a == b and k != 0:
        return {cprop(a, a, 1)}
    return set()


def perp_conclusions(prems, rel_facts_pairs, N):
    """Four REL premises.  If R{a,b}:m, R{a,c}:m+j, R{d,b}:p, R{d,c}:p+j then K^m X_a and K^p X_d are both
       orthogonal to X_b and K^j X_c.  If those two are independent, the orthogonal complement is a line,
       so K^m X_a = lam K^p X_d, i.e. P(a,d,p-m).  Independence of X_b, K^j X_c (b != c):
         (i) some R{b,c}:r holds: X_b = lam K^j X_c would give conj(lam) X_c^* K^(j+r) X_c = 0, impossible;
         (ii) j == 0 and {b,c} in N.
       Returns dict conclusion -> list of (kind, b, c, j)."""
    out = {}
    pr = [rel_pair(r) for r in prems]
    for perm in itertools.permutations(range(4)):
        r_ab, r_ac, r_db, r_dc = (pr[i] for i in perm)
        for (a, b, m) in ((r_ab[0], r_ab[1], r_ab[2]), (r_ab[1], r_ab[0], r_ab[2])):
            for (a2, c, mj) in ((r_ac[0], r_ac[1], r_ac[2]), (r_ac[1], r_ac[0], r_ac[2])):
                if a2 != a or c == b:
                    continue
                j = mj - m
                for (d, b2, p) in ((r_db[0], r_db[1], r_db[2]), (r_db[1], r_db[0], r_db[2])):
                    if b2 != b:
                        continue
                    for (d2, c2, pj) in ((r_dc[0], r_dc[1], r_dc[2]), (r_dc[1], r_dc[0], r_dc[2])):
                        if d2 != d or c2 != c or pj - p != j:
                            continue
                        if a == d and p == m:
                            continue
                        kinds = []
                        if frozenset((b, c)) in rel_facts_pairs:
                            kinds.append(('rel', b, c, j))
                        if j == 0 and frozenset((b, c)) in N:
                            kinds.append(('noncoinc', b, c, j))
                        if kinds:
                            out.setdefault(cprop(a, d, p - m), []).extend(kinds)
    return out


def check_cert(cert):
    req(cert.get('method') == 'combinatorial', 'not combinatorial')
    req(cert.get('P') == P, 'P')
    E, C, N = set(), set(), set()
    for key, S in (('edges', E), ('coincidences', C), ('noncoincidences', N)):
        for pr in cert.get(key, []):
            a, b = vert(pr[0]), vert(pr[1])
            req(a[0] != b[0], f'{key}: same-setting pair')
            S.add(frozenset((a, b)))
    req(not (C & N), 'C and N overlap')
    facts = {}
    rel_pairs_established = set()     # unordered pairs with some established REL fact
    usedN = set()
    for f in cert['facts']:
        fid = f['id']
        req(type(fid) is int and fid not in facts, 'bad/duplicate id')
        prem = []
        for q in f['premises']:
            req(q in facts, f'fact {fid}: premise {q} not established earlier')
            prem.append(facts[q])
        a, b = vert(f['a']), vert(f['b'])
        typ, rule = f['type'], f['rule']
        if typ == 'REL':
            m = f['m']
            req(type(m) is int, 'exponent')
            concl = crel(a, b, m)
            if rule == 'setting':
                req(not prem and a[0] == b[0] and a != b and m == 1, f'fact {fid}: setting')
            elif rule == 'edge':
                req(not prem and frozenset((a, b)) in E and m == 0, f'fact {fid}: edge not a premise')
            elif rule == 'transfer':
                req(len(prem) == 2, f'fact {fid}: transfer arity')
                ps = [x for x in prem if x[0] == 'P']
                rs = [x for x in prem if x[0] == 'R']
                req(len(ps) == 1 and len(rs) == 1, f'fact {fid}: transfer premise types')
                req(concl in transfer(ps[0], rs[0]), f'fact {fid}: transfer conclusion not derivable')
            else:
                raise Fail(f'fact {fid}: unknown REL rule {rule}')
            rel_pairs_established.add(frozenset((a, b)))
        elif typ == 'PROP':
            k = f['k']
            req(type(k) is int, 'exponent')
            req(not (a == b and k == 0), f'fact {fid}: trivial PROP')
            concl = cprop(a, b, k)
            if rule == 'coinc':
                req(not prem and a != b and frozenset((a, b)) in C and k == 0, f'fact {fid}: coinc')
            elif rule == 'chain':
                req(len(prem) == 2 and all(x[0] == 'P' for x in prem), f'fact {fid}: chain premises')
                req(concl in chain(prem[0], prem[1]), f'fact {fid}: chain conclusion not derivable')
            elif rule == 'eigen':
                req(len(prem) == 1 and prem[0][0] == 'P', f'fact {fid}: eigen premises')
                req(concl in eigen(prem[0]), f'fact {fid}: eigen conclusion not derivable')
            elif rule == 'perp':
                req(len(prem) == 4 and all(x[0] == 'R' for x in prem), f'fact {fid}: perp premises')
                # independence must come from facts established BEFORE this one (or N)
                opts = perp_conclusions(prem, rel_pairs_established, N)
                req(concl in opts, f'fact {fid}: perp conclusion not derivable')
                kinds = opts[concl]
                if not any(kd[0] == 'rel' for kd in kinds):
                    # only N-independence available: record the N literal(s) that could be used
                    cands = {frozenset((kd[1], kd[2])) for kd in kinds if kd[0] == 'noncoinc'}
                    # the certificate names one pair; prefer it if it is a candidate
                    named = frozenset((vert(f['pair'][0]), vert(f['pair'][1]))) if 'pair' in f else None
                    usedN.add(named if named in cands else sorted(cands, key=lambda s: sorted(s))[0])
            else:
                raise Fail(f'fact {fid}: unknown PROP rule {rule}')
        else:
            raise Fail('unknown type')
        facts[fid] = concl
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = facts[c['prop']], facts[c['rel']]
        req(p[0] == 'P' and r[0] == 'R', 'positivity types')
        # X_a = c K^k X_b and X_a^* K^m X_b = 0  ->  conj(c) X_b^* K^(k+m) X_b = 0, impossible
        req(frozenset((p[1], p[2])) == r[1], 'positivity pair mismatch')
    elif c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        req(r[0] == 'R' and len(r[1]) == 1, 'self-orthogonality mismatch')   # X_a^* K^m X_a > 0
    elif c['rule'] == 'noncoinc':
        p = facts[c['fact']]
        req(p[0] == 'P' and p[1] != p[2] and p[3] == 0 and frozenset((p[1], p[2])) in N, 'noncoinc mismatch')
        usedN.add(frozenset((p[1], p[2])))
    else:
        raise Fail('unknown contradiction')
    return E, C, N, usedN


def load_cores():
    seen = {}
    rows = []
    for tag, path in SOURCES:
        st = json.load(open(path))
        for k, core in enumerate(st['cores']):
            E = frozenset(frozenset((tuple(p[0]), tuple(p[1]))) for p in core)
            for e in E:
                for v in e:
                    assert 0 <= v[1] < 3
            if max(v[0] for e in E for v in e) >= P:
                continue
            if E in seen:
                continue
            seen[E] = (tag, k)
            rows.append((tag, k, E))
    return rows


def main():
    out = sys.argv[1]
    rows = load_cores()
    by_src = {(t, k): E for t, k, E in rows}
    res = {'distinct_cores': len(rows), 'per_source_distinct': dict(Counter(t for t, _, _ in rows))}
    lib = json.load(open(CO + '/lib/P5.json'))
    ents = lib['entries']
    res['lib_entries'] = len(ents)
    res['lib_order_matches'] = [(e['tag'], e['index']) for e in ents] == [(t, k) for t, k, _ in rows]
    certdir = CO + '/lib/P5_certs_v2'
    files = sorted(f for f in os.listdir(certdir) if f.endswith('.json'))
    res['cert_files'] = len(files)
    ok, bad, per = 0, [], {}
    Nhist = Counter()
    per_src = {t: Counter() for t, _ in SOURCES}
    mismatch = []
    cert_of = {}
    for fn in files:
        cert = json.load(open(os.path.join(certdir, fn)))
        src = cert['source']
        key = (src['archive'], src['archive_index'])
        try:
            E, C, N, usedN = check_cert(cert)
            req(key in by_src, f'{fn}: source core not among the distinct archived cores')
            req(E <= by_src[key], f'{fn}: certificate uses an edge outside the archived core')
            req(not C, f'{fn}: uses a coincidence premise')
            req(usedN <= N, f'{fn}: uses an N literal not listed')
            ok += 1
            per[fn] = {'N_listed': len(N), 'N_used': len(usedN), 'E_used': len(E),
                       'E_core': len(by_src[key]), 'contradiction': cert['contradiction']['rule']}
            if usedN != N:
                mismatch.append((fn, len(N), len(usedN)))
            Nhist[len(N)] += 1
            per_src[key[0]]['certified'] += 1
            if not N:
                per_src[key[0]]['certified_no_N'] += 1
            cert_of[key] = (fn, sorted(sorted(p) for p in N))
        except (Fail, KeyError, TypeError, ValueError, IndexError) as ex:
            bad.append((fn, str(ex)))
    # entries in lib vs certificate files
    lib_cert = {(e['tag'], e['index']): e for e in ents if e['certified']}
    res['lib_certified_entries'] = len(lib_cert)
    res['lib_vs_files_same_keys'] = set(lib_cert) == set(cert_of)
    res['lib_N_matches_files'] = all(lib_cert[k]['N'] == len(cert_of[k][1]) for k in lib_cert if k in cert_of)
    res['certs_ok'] = ok
    res['certs_failed'] = bad
    res['N_hist_from_certs'] = {str(n): Nhist[n] for n in sorted(Nhist)}
    res['per_source'] = {t: {'distinct': res['per_source_distinct'].get(t, 0), **dict(per_src[t])} for t, _ in SOURCES}
    res['listed_vs_used_N_mismatch'] = mismatch
    res['lib_summary'] = lib['summary']
    res['per_cert'] = per
    res['cert_keys'] = {f'{k[0]}:{k[1]}': v for k, v in cert_of.items()}
    json.dump(res, open(out, 'w'), indent=1, default=str)
    short = {k: v for k, v in res.items() if k not in ('per_cert', 'cert_keys')}
    print(json.dumps(short, indent=1, default=str))


if __name__ == '__main__':
    main()
