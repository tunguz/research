#!/usr/bin/env python3
"""Third certificate checker (C3-logic verifier; standard library only; written from the hand
derivations below, not by editing either existing checker).

Semantics.  K: Hermitian positive definite 3x3 (Schmidt rank 3, K = G^-1).  X_v != 0 in C^3 for
every vertex v = (x, i), x < P, i < 3.  Hypotheses: X_(x,i)^* K X_(x,j) = 0 (i != j) and
X_u^* X_v = 0 for every core edge {u, v}.  A certificate is a derivation of a contradiction.

  REL {a,b} m   : a^* K^m b = 0                (unordered pair; a = b allowed = contradiction)
  PROP a b k    : a = c K^k b with c != 0     (stored with both orientations (a,b,k), (b,a,-k))

Rules (conclusion must be one of the conclusions the rule yields from the cited premises, in any
orientation):
  transfer   PROP(x,y,k), REL{y,t} q          ->  REL{x,t} (q-k)
             proof: x^* K^(q-k) t = conj(c) y^* K^k K^(q-k) t = conj(c) y^* K^q t = 0
  chain      PROP(x,y,k1), PROP(y,z,k2)       ->  PROP(x,z,k1+k2)
  eigen      PROP(x,x,k), k != 0              ->  PROP(x,x,1)
             proof: K^k x = x/c, eigenspaces of K^k (k != 0) equal those of K (t -> t^k injective on t>0)
  perp       REL{a,b} m, REL{a,c} m+j, REL{d,b} p, REL{d,c} p+j  (the four cited premises, any
             assignment of roles), plus an earlier REL{b,c} r with b != c   ->  PROP(a,d,p-m)
             proof: K^m a, K^p d are nonzero and orthogonal to b and K^j c; b, K^j c are independent
             (b = t K^j c would give b^*K^r c = conj(t) c^* K^(j+r) c != 0); complement is a line.
  contradiction: REL{a,a} m  (a^*K^m a > 0)  or  PROP(a,b,k) with REL{a,b} m  (gives b^*K^(k+m) b = 0)
Distinct-ray steps are not accepted.  Exponents must be ints (bool rejected).
"""
import json
import os
import sys


class Reject(Exception):
    pass


def need(c, msg):
    if not c:
        raise Reject(msg)


def vert(w, P):
    need(isinstance(w, list) and len(w) == 2 and all(type(t) is int for t in w), f'bad vertex {w!r}')
    need(0 <= w[0] < P and 0 <= w[1] < 3, f'vertex out of range {w!r}')
    return (w[0], w[1])


def integer(v):
    need(type(v) is int, f'non-int exponent {v!r}')
    return v


def check(cert, core, P):
    """core: set of frozensets of vertex tuples.  Returns number of facts.  Raises Reject."""
    need(cert.get('method') == 'combinatorial', 'method')
    need(type(cert.get('P')) is int and cert['P'] == P, 'P')
    need(not cert.get('assumptions', {}).get('distinct_rays'), 'distinct rays')
    E = set()
    for e in cert['edges']:
        need(isinstance(e, list) and len(e) == 2, 'edge shape')
        u, v = vert(e[0], P), vert(e[1], P)
        need(u[0] != v[0], 'edge within a setting')
        E.add(frozenset((u, v)))
    need(E == core, 'edge set != core')
    REL = {}    # id -> (frozenset pair, m)
    PROP = {}   # id -> set of oriented triples
    seen = set()
    for f in cert['facts']:
        fid = f['id']
        need(type(fid) is int and fid not in seen, 'bad/duplicate id')
        prem = f['premises']
        need(isinstance(prem, list) and all(type(q) is int and q in seen for q in prem), f'{fid}: premises')
        a, b = vert(f['a'], P), vert(f['b'], P)
        rule, typ = f['rule'], f['type']
        if typ == 'REL':
            m = integer(f['m'])
            concl = (frozenset((a, b)), m)
            if rule == 'setting':
                need(not prem and a[0] == b[0] and a[1] != b[1] and m == 1, f'{fid}: setting')
            elif rule == 'edge':
                need(not prem and frozenset((a, b)) in E and m == 0, f'{fid}: edge')
            elif rule == 'transfer':
                need(len(prem) == 2, f'{fid}: transfer arity')
                ps = [q for q in prem if q in PROP]
                rs = [q for q in prem if q in REL]
                need(len(ps) == 1 and len(rs) == 1, f'{fid}: transfer types')
                pair, q = REL[rs[0]]
                ends = list(pair) if len(pair) == 2 else [next(iter(pair))] * 2
                derivable = set()
                for (x, y, k) in PROP[ps[0]]:
                    for s, t in ((ends[0], ends[1]), (ends[1], ends[0])):
                        if s == y:
                            derivable.add((frozenset((x, t)), q - k))
                need(concl in derivable, f'{fid}: transfer not derivable')
            else:
                raise Reject(f'{fid}: REL rule {rule}')
            REL[fid] = concl
        elif typ == 'PROP':
            k = integer(f['k'])
            orient = {(a, b, k), (b, a, -k)}
            if rule == 'chain':
                need(len(prem) == 2 and all(q in PROP for q in prem), f'{fid}: chain premises')
                derivable = set()
                for (x, y, k1) in PROP[prem[0]]:
                    for (y2, z, k2) in PROP[prem[1]]:
                        if y == y2:
                            derivable |= {(x, z, k1 + k2), (z, x, -(k1 + k2))}
                need((a, b, k) in derivable, f'{fid}: chain not derivable')
            elif rule == 'eigen':
                need(len(prem) == 1 and prem[0] in PROP, f'{fid}: eigen premise')
                src = PROP[prem[0]]
                need(a == b and k == 1 and any(x == y == a and kk != 0 for (x, y, kk) in src),
                     f'{fid}: eigen not derivable')
            elif rule == 'perp':
                need(len(prem) == 4 and all(q in REL for q in prem), f'{fid}: perp premises')
                bb, cc = vert(f['pair'][0], P), vert(f['pair'][1], P)
                j = integer(f['j'])
                need(bb != cc, f'{fid}: pair degenerate')
                ind = f['indep']
                need(isinstance(ind, dict) and ind.get('kind') == 'rel' and ind.get('fact') in REL
                     and REL[ind['fact']][0] == frozenset((bb, cc)), f'{fid}: independence')
                R = [REL[q] for q in prem]
                derivable = set()
                import itertools
                for perm in itertools.permutations(range(4)):
                    (p1, m1), (p2, n1), (p3, pp), (p4, q1) = (R[i] for i in perm)
                    # roles: p1 = {A, bb}, p2 = {A, cc}, p3 = {D, bb}, p4 = {D, cc}
                    for A in {w for w in p1}:
                        if frozenset((A, bb)) != p1 or frozenset((A, cc)) != p2:
                            continue
                        for D in {w for w in p3}:
                            if frozenset((D, bb)) != p3 or frozenset((D, cc)) != p4:
                                continue
                            if n1 - m1 == j and q1 - pp == j:
                                kk = pp - m1
                                if not (A == D and kk == 0):
                                    derivable |= {(A, D, kk), (D, A, -kk)}
                need((a, b, k) in derivable, f'{fid}: perp not derivable')
            else:
                raise Reject(f'{fid}: PROP rule {rule}')
            need(not (a == b and k == 0), f'{fid}: trivial PROP')
            PROP[fid] = orient
        else:
            raise Reject(f'{fid}: type {typ}')
        seen.add(fid)
    c = cert['contradiction']
    if c['rule'] == 'self_orthogonal':
        need(c.get('fact') in REL and len(REL[c['fact']][0]) == 1, 'self_orthogonal')
    elif c['rule'] == 'positivity':
        need(c.get('prop') in PROP and c.get('rel') in REL, 'positivity ids')
        pairs = {frozenset((x, y)) for (x, y, kk) in PROP[c['prop']]}
        need(REL[c['rel']][0] in pairs, 'positivity pair')
    else:
        raise Reject('contradiction rule')
    return len(cert['facts'])


def main(argv):
    st = json.load(open(argv[0]))
    cdir = argv[1]
    P = st['P']
    ok = 0
    for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
        cert = json.load(open(os.path.join(cdir, info['cert_file'])))
        core = {frozenset((tuple(u), tuple(v))) for u, v in C}
        try:
            n = check(cert, core, P)
            ok += 1
            print(f'core {k:3d}: {len(core):2d} edges, {n:3d} facts: OK')
        except (Reject, KeyError, TypeError, ValueError) as ex:
            print(f'core {k:3d}: REJECT {type(ex).__name__}: {ex}')
    print(json.dumps({'cores': len(st['cores']), 'core_info': len(st['core_info']), 'ok': ok}))
    return 0 if ok == len(st['cores']) == len(st['core_info']) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
