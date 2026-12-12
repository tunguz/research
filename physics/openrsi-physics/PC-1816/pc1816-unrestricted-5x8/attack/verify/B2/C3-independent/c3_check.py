#!/usr/bin/env python3
"""C3 adversarial verification: a third certificate checker, written from scratch (standard library only).

It does NOT import or copy any code of track B1 (check_certificates.py / exact_engine.py) or track B2
(check_comb_independent.py).  It also uses a different architecture: the 'rule' label of a derived
fact is ignored.  For every derived fact, the checker computes the SET of all conclusions obtainable by
one application of any sound rule to exactly the listed premises (all orders/orientations), and
accepts the fact iff the stated conclusion is in that set (up to the symmetries REL(a,b,m)=REL(b,a,m)
and PROP(a,b,k)=PROP(b,a,-k), PROP(a,a,k)=PROP(a,a,-k)).

Statement (per core E on P settings, outcomes 0..2):
   no Hermitian positive-definite K (3x3) and nonzero X_{x,i} in C^3 with
      X_{x,i}^* K X_{x,j} = 0 (i != j, same setting x)   and   u^* v = 0 for {u,v} in E.

Semantics (my own derivation; K Hermitian PD => K^n Hermitian PD for every integer n):
   REL{a,b}^m   :  a^* K^m b = 0        (symmetric: conj gives b^* K^m a = 0)
   PROP(a,b,k)  :  a = c K^k b, c != 0  (equivalently b = c^-1 K^-k a)
 one-step rules
   T  PROP(x,y,k), REL{y,t}^q              => REL{x,t}^(q-k)         x^*K^(q-k)t = conj(c) y^*K^q t
   C  PROP(x,y,k), PROP(y,z,l)             => PROP(x,z,k+l)
   EV PROP(a,a,k), k != 0                  => PROP(a,a,n), any n     (K^k a = a/c, K>0: a in one
                                                                       eigenspace of K)
   PP REL{a,b}^m, REL{a,c}^(m+j), REL{d,b}^p, REL{d,c}^(p+j), and an established REL{b,c}^r, b != c
                                           => PROP(a,d,p-m)
        (K^m a, K^p d nonzero, both orthogonal to b and to K^j c; if b = t K^j c (t != 0) then
         b^*K^r c = conj(t) c^*K^(j+r) c != 0, contradicting REL{b,c}^r; so b, K^j c independent,
         their common orthogonal complement in C^3 is a line, K^m a = s K^p d.)
 contradictions
   REL{a,a}^m (a != 0, K^m > 0)   ;   PROP(a,b,k) together with REL{a,b}^m  (=> b^*K^(m+k) b = 0).
 base facts (no premises)
   setting: REL{(x,i),(x,j)}^1, i != j, 0 <= x < P ;  edge: REL{u,v}^0 for {u,v} in E.

usage: c3_check.py STATE_JSON CERT_DIR [--json OUT]
Exit code 0 iff every core of STATE_JSON has exactly one certificate in CERT_DIR and all pass.
"""
import json
import os
import sys
from itertools import permutations


class Reject(Exception):
    pass


def ensure(cond, msg):
    if not cond:
        raise Reject(msg)


def vertex(x, P):
    ensure(isinstance(x, (list, tuple)) and len(x) == 2, 'vertex must be a pair')
    s, o = x
    ensure(type(s) is int and type(o) is int, 'vertex coordinates must be ints')
    ensure(0 <= s < P and 0 <= o < 3, 'vertex out of range')
    return (s, o)


def integer(v):
    ensure(type(v) is int, 'exponent must be an int')
    return v


# canonical forms -------------------------------------------------------------------------------
def rel_key(a, b, m):
    return ('R', frozenset((a, b)), m)


def prop_key(a, b, k):
    if a == b:
        return ('P', (a, a), abs(k))
    if a < b:
        return ('P', (a, b), k)
    return ('P', (b, a), -k)


def prop_orients(key):
    (_, (a, b), k) = key
    if a == b:
        return [(a, a, k), (a, a, -k)]
    return [(a, b, k), (b, a, -k)]


def rel_orients(key):
    (_, pair, m) = key
    lst = sorted(pair)
    if len(lst) == 1:
        return [(lst[0], lst[0], m)]
    return [(lst[0], lst[1], m), (lst[1], lst[0], m)]


# one-step derivations from an ordered premise list --------------------------------------------------
def derive(prem, est_rel_pairs_for_indep, indep_key):
    """Return the set of canonical conclusions derivable in one step from the premises `prem`
    (a list of canonical keys).  `indep_key` is the canonical key of the declared independence
    fact (or None); it is used only by PP."""
    out = set()
    kinds = [p[0] for p in prem]
    # T: one PROP + one REL
    if sorted(kinds) == ['P', 'R'] and len(prem) == 2:
        pk = prem[0] if prem[0][0] == 'P' else prem[1]
        rk = prem[1] if prem[0][0] == 'P' else prem[0]
        for (x, y, k) in prop_orients(pk):
            for (s, t, q) in rel_orients(rk):
                if s == y:
                    out.add(rel_key(x, t, q - k))
    # C: two PROPs
    if kinds == ['P', 'P']:
        for o1 in prop_orients(prem[0]):
            for o2 in prop_orients(prem[1]):
                for (x1, y1, k1), (x2, y2, k2) in ((o1, o2), (o2, o1)):
                    if y1 == x2 and not (x1 == y2 and k1 + k2 == 0):
                        out.add(prop_key(x1, y2, k1 + k2))
    # EV: one PROP(a,a,k), k != 0  ->  PROP(a,a,n) for n = 1..8 (canonical |n|)
    if kinds == ['P']:
        (_, (a, b), k) = prem[0]
        if a == b and k != 0:
            for n in range(1, 9):
                out.add(prop_key(a, a, n))
    # PP: four RELs (+ declared independence REL on the pair)
    if kinds == ['R', 'R', 'R', 'R'] and indep_key is not None and indep_key[0] == 'R':
        ind_pair = indep_key[1]
        if len(ind_pair) == 2:
            b0, c0 = sorted(ind_pair)
            for (bb, cc) in ((b0, c0), (c0, b0)):
                for perm in permutations(range(4)):
                    r1, r2, r3, r4 = (prem[i] for i in perm)
                    # r1 = REL{a,bb}^m, r2 = REL{a,cc}^(m+j), r3 = REL{d,bb}^p, r4 = REL{d,cc}^(p+j)
                    for (a, s1, m) in rel_orients(r1):
                        if s1 != bb:
                            continue
                        for (a2, s2, n) in rel_orients(r2):
                            if a2 != a or s2 != cc:
                                continue
                            j = n - m
                            for (d, s3, p) in rel_orients(r3):
                                if s3 != bb:
                                    continue
                                for (d2, s4, q) in rel_orients(r4):
                                    if d2 != d or s4 != cc or q - p != j:
                                        continue
                                    if a == d and m == p:
                                        continue
                                    out.add(prop_key(a, d, p - m))
    return out


def check_cert(cert, core_edges, P):
    ensure(cert.get('method') == 'combinatorial', 'not combinatorial')
    ensure(cert.get('P') == P, 'P mismatch')
    ensure(cert.get('assumptions', {}).get('distinct_rays') is False, 'distinct-ray assumption used/unspecified')
    ensure('relabeling' not in cert, 'relabeling present (not handled; would need its own check)')
    E = set()
    for e in cert['edges']:
        ensure(len(e) == 2, 'bad edge')
        u, v = vertex(e[0], P), vertex(e[1], P)
        ensure(u[0] != v[0], 'edge inside a setting')
        ensure(frozenset((u, v)) not in E, 'duplicate edge')
        E.add(frozenset((u, v)))
    ensure(E == core_edges, 'certificate edge set != blocked core edge set')
    est = {}          # id -> canonical key
    order = []
    used_rules = {}
    for f in cert['facts']:
        fid = f['id']
        ensure(type(fid) is int and fid not in est, f'bad/duplicate id {fid}')
        a, b = vertex(f['a'], P), vertex(f['b'], P)
        prem_ids = f['premises']
        ensure(isinstance(prem_ids, list), 'premises must be a list')
        for q in prem_ids:
            ensure(q in est, f'fact {fid}: premise {q} not established earlier')
        if f['type'] == 'REL':
            key = rel_key(a, b, integer(f['m']))
        elif f['type'] == 'PROP':
            key = prop_key(a, b, integer(f['k']))
            ensure(not (a == b and f['k'] == 0), f'fact {fid}: vacuous PROP')
        else:
            raise Reject(f'fact {fid}: unknown type')
        rule = f.get('rule')
        if not prem_ids:
            # base facts only
            ok = False
            if key[0] == 'R':
                pair, m = key[1], key[2]
                if len(pair) == 2:
                    u, v = sorted(pair)
                    if u[0] == v[0] and m == 1:
                        ok = True                       # setting fact
                    if pair in E and m == 0:
                        ok = True                       # edge fact
            ensure(ok, f'fact {fid}: premise-free fact is neither a setting nor an edge fact')
            ensure(rule in ('setting', 'edge'), f'fact {fid}: premise-free fact labelled {rule}')
        else:
            prem = [est[q] for q in prem_ids]
            indep_key = None
            if len(prem_ids) == 4:
                ind = f.get('indep', {})
                ensure(ind.get('kind') == 'rel', f'fact {fid}: independence must be an established REL')
                ensure(ind.get('fact') in est, f'fact {fid}: independence fact not established earlier')
                indep_key = est[ind['fact']]
            concl = derive(prem, None, indep_key)
            ensure(key in concl, f'fact {fid}: conclusion not derivable in one step from its premises')
        used_rules[rule] = used_rules.get(rule, 0) + 1
        est[fid] = key
        order.append(fid)
    c = cert['contradiction']
    ok = False
    if c.get('rule') == 'self_orthogonal':
        ensure(c['fact'] in est, 'contradiction fact missing')
        k = est[c['fact']]
        ok = k[0] == 'R' and len(k[1]) == 1
    elif c.get('rule') == 'positivity':
        ensure(c['prop'] in est and c['rel'] in est, 'contradiction facts missing')
        pk, rk = est[c['prop']], est[c['rel']]
        ok = pk[0] == 'P' and rk[0] == 'R' and frozenset(pk[1]) == rk[1]
    ensure(ok, 'contradiction does not hold')
    return {'facts': len(order), 'rules': used_rules, 'contradiction': c['rule']}


def load_core(C, P):
    out = set()
    for e in C:
        u, v = vertex(e[0], P), vertex(e[1], P)
        out.add(frozenset((u, v)))
    return out


def main(argv):
    st_path, cdir = argv[0], argv[1]
    outp = argv[argv.index('--json') + 1] if '--json' in argv else None
    st = json.load(open(st_path))
    P = st['P']
    cores = st['cores']
    files = sorted(f for f in os.listdir(cdir) if f.endswith('.json'))
    # every certificate file must be claimed by exactly one core, by core index
    by_index = {}
    for fn in files:
        cert = json.load(open(os.path.join(cdir, fn)))
        k = cert.get('source', {}).get('core_index')
        ensure(k not in by_index, f'two certificates claim core {k}')
        by_index[k] = (fn, cert)
    results = []
    nok = 0
    for k, C in enumerate(cores):
        rec = {'core': k, 'edges': len(C)}
        if k not in by_index:
            rec['status'] = 'NO CERTIFICATE'
        else:
            fn, cert = by_index[k]
            rec['file'] = fn
            try:
                info = check_cert(cert, load_core(C, P), P)
                rec.update(info)
                rec['status'] = 'OK'
                nok += 1
            except (Reject, KeyError, TypeError, ValueError) as ex:
                rec['status'] = f'REJECT: {ex}'
        results.append(rec)
        print(f"core {k:2d}: {rec.get('file', '-')}: {rec['edges']:2d} edges: {rec['status']}"
              + (f" ({rec['facts']} facts, {rec['contradiction']})" if rec['status'] == 'OK' else ''))
    extra = sorted(set(by_index) - set(range(len(cores))), key=str)
    summ = {'cores': len(cores), 'certificate_files': len(files), 'ok': nok, 'extra_certificates': extra}
    print(json.dumps(summ))
    if outp:
        json.dump({'summary': summ, 'results': results}, open(outp, 'w'), indent=1, default=str)
    return 0 if nok == len(cores) and not extra else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
