#!/usr/bin/env python3
"""Independent re-implementation (C4 audit) of the metric-power rule system of
followup/check_metric_power_cores.py, written from the rule statements, not
from the code.  Standard library only.

Objects: vectors x_v in C^3 (v = (setting, outcome)), nonzero; K Hermitian
positive definite.  Facts:
  O(a,b,m) : a^* K^m b = 0                     (symmetric in a,b)
  P(a,b,k) : a = lam K^k b, lam != 0           (P(b,a,-k) equivalent)
Axioms: P(a,a,0); O(a,b,1) for a != b in one setting; O(u,v,0) for input edges.
Rules (each a theorem for every Hermitian PD K and nonzero vectors in C^3):
  TR  P(a,b,k), O(b,c,q)          -> O(a,c,q-k)
  CH  P(a,b,k), P(b,c,s)          -> P(a,c,k+s)
  CP  b != c, O(a,b,m), O(a,c,m+j), O(d,b,p), O(d,c,p+j), IND(b,c,j) -> P(a,d,p-m)
      IND(b,c,j): exists r with O(b,c,r)   [then b, K^j c independent for all j]
               or (distinct and j == 0)     [distinct rays]
Contradictions:
  POS P(a,b,k), O(a,b,m)  (gives b^* K^(k+m) b = 0)
  DIS distinct and a != b and P(a,b,0)
Facts with |power| > L are never added (truncation; affects completeness only).
Every fact carries a justification so a proof tree can be printed/re-checked.
"""
import json
import sys
from itertools import product


def closure(P, edges, L=4, distinct=True, want_proof=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    O = {}   # (a,b,m) -> justification
    Pa = {}  # (a,b,k) -> justification

    def addO(a, b, m, why):
        if abs(m) > L:
            return False
        if (a, b, m) in O:
            return False
        O[(a, b, m)] = why
        if a != b:
            O[(b, a, m)] = ('sym', (a, b, m))
        return True

    def addP(a, b, k, why):
        if abs(k) > L:
            return False
        if (a, b, k) in Pa:
            return False
        Pa[(a, b, k)] = why
        if (b, a, -k) not in Pa:
            Pa[(b, a, -k)] = ('inv', (a, b, k))
        return True

    for a in V:
        addP(a, a, 0, ('axiom',))
    for a in V:
        for b in V:
            if a < b and a[0] == b[0]:
                addO(a, b, 1, ('axiom-setting',))
    for u, v in edges:
        a, b = tuple(u), tuple(v)
        assert a in V and b in V and a != b
        addO(a, b, 0, ('axiom-edge',))

    def find_contra():
        for (a, b, k) in list(Pa):
            for m in range(-L, L + 1):
                if (a, b, m) in O:
                    return ('POS', a, b, k, m)
            if distinct and a != b and k == 0:
                return ('DIS', a, b)
        return None

    rounds = 0
    while True:
        rounds += 1
        c = find_contra()
        if c is not None:
            return c, O, Pa, rounds
        changed = False
        # TR and CH
        for (a, b, k) in list(Pa):
            for c_ in V:
                for q in range(-L, L + 1):
                    if (b, c_, q) in O:
                        changed |= addO(a, c_, q - k, ('TR', (a, b, k), (b, c_, q)))
                for s in range(-L, L + 1):
                    if (b, c_, s) in Pa:
                        changed |= addP(a, c_, k + s, ('CH', (a, b, k), (b, c_, s)))
        # CP over ordered pairs b != c
        for b in V:
            for c_ in V:
                if b == c_:
                    continue
                rs = [r for r in range(-L, L + 1) if (b, c_, r) in O]
                anyorth = bool(rs)
                for j in range(-2 * L, 2 * L + 1):
                    if not (anyorth or (distinct and j == 0)):
                        continue
                    hits = []
                    for a in V:
                        for m in range(-L, L + 1):
                            if (a, b, m) in O and (a, c_, m + j) in O:
                                hits.append((a, m))
                    for (a, m) in hits:
                        for (d, p) in hits:
                            if (a, m) == (d, p):
                                continue
                            changed |= addP(a, d, p - m,
                                            ('CP', b, c_, j, (a, b, m), (a, c_, m + j),
                                             (d, b, p), (d, c_, p + j),
                                             ('orth', rs[0]) if anyorth else 'distinct-j0'))
        if not changed:
            c = find_contra()
            return c, O, Pa, rounds


def proof_tree(fact_kind, key, O, Pa, seen=None, depth=0, out=None):
    """Return list of lines describing the derivation of a fact."""
    if out is None:
        out = []
    if seen is None:
        seen = set()
    tag = (fact_kind, key)
    if tag in seen:
        return out
    seen.add(tag)
    why = (O if fact_kind == 'O' else Pa)[key]
    if why[0] == 'sym':
        proof_tree('O', why[1], O, Pa, seen, depth, out)
    elif why[0] == 'inv':
        proof_tree('P', why[1], O, Pa, seen, depth, out)
    elif why[0] == 'TR':
        proof_tree('P', why[1], O, Pa, seen, depth + 1, out)
        proof_tree('O', why[2], O, Pa, seen, depth + 1, out)
    elif why[0] == 'CH':
        proof_tree('P', why[1], O, Pa, seen, depth + 1, out)
        proof_tree('P', why[2], O, Pa, seen, depth + 1, out)
    elif why[0] == 'CP':
        for f in why[4:8]:
            proof_tree('O', f, O, Pa, seen, depth + 1, out)
        if why[8] != 'distinct-j0':
            proof_tree('O', (why[1], why[2], why[8][1]), O, Pa, seen, depth + 1, out)
    out.append((fact_kind, key, why))
    return out


def recheck_proof(lines, P, edges, L, distinct):
    """Independent re-check of every step's side conditions and arithmetic."""
    V = {(x, i) for x in range(P) for i in range(3)}
    E = {(tuple(u), tuple(v)) for u, v in edges} | {(tuple(v), tuple(u)) for u, v in edges}
    known = set()
    def have(kind, key):
        return (kind, key) in known
    for kind, key, why in lines:
        a, b, e = key
        assert a in V and b in V and abs(e) <= L
        r = why[0]
        if r == 'axiom':
            assert kind == 'P' and a == b and e == 0
        elif r == 'axiom-setting':
            assert kind == 'O' and a != b and a[0] == b[0] and e == 1
        elif r == 'axiom-edge':
            assert kind == 'O' and e == 0 and (a, b) in E
        elif r == 'sym':
            a2, b2, e2 = why[1]
            assert kind == 'O' and have('O', why[1]) and (a2, b2, e2) == (b, a, e)
        elif r == 'inv':
            a2, b2, e2 = why[1]
            assert kind == 'P' and have('P', why[1]) and (a2, b2, e2) == (b, a, -e)
        elif r == 'TR':
            (pa, pb, k), (ob, oc, q) = why[1], why[2]
            assert have('P', why[1]) and have('O', why[2])
            assert kind == 'O' and pa == a and pb == ob and oc == b and e == q - k
        elif r == 'CH':
            (pa, pb, k), (qb, qc, s) = why[1], why[2]
            assert have('P', why[1]) and have('P', why[2])
            assert kind == 'P' and pa == a and pb == qb and qc == b and e == k + s
        elif r == 'CP':
            bb, cc, j, f1, f2, f3, f4, mode = why[1:]
            for f in (f1, f2, f3, f4):
                assert have('O', f), f
            (a1, b1, m), (a2, c2, n), (d3, b3, p), (d4, c4, n2) = f1, f2, f3, f4
            assert a1 == a2 == a and d3 == d4 == b and b1 == b3 == bb and c2 == c4 == cc
            assert bb != cc and n - m == j and n2 - p == j and e == p - m
            if mode != 'distinct-j0':
                assert mode[0] == 'orth' and ('O', (bb, cc, mode[1])) in known
            else:
                assert distinct and j == 0
        else:
            raise AssertionError(why)
        known.add((kind, key))
    return known


def main():
    P = int(sys.argv[1])
    path = sys.argv[2]
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    cores = json.load(open(path))['cores']
    res = {}
    for distinct in (True, False):
        hit = []
        for idx, core in enumerate(cores):
            c, O, Pa, rounds = closure(P, core, L, distinct)
            if c is None:
                continue
            # re-check the proof of the contradiction
            if c[0] == 'POS':
                _, a, b, k, m = c
                lines = proof_tree('P', (a, b, k), O, Pa)
                lines += proof_tree('O', (a, b, m), O, Pa)
            else:
                _, a, b = c
                lines = proof_tree('P', (a, b, 0), O, Pa)
            # remove duplicates keeping order
            seen = set(); ded = []
            for ln in lines:
                if (ln[0], ln[1]) not in seen:
                    seen.add((ln[0], ln[1])); ded.append(ln)
            known = recheck_proof(ded, P, core, L, distinct)
            if c[0] == 'POS':
                assert ('P', (a, b, k)) in known and ('O', (a, b, m)) in known
            else:
                assert distinct and a != b and ('P', (a, b, 0)) in known
            uses_distinct = any(w[0] == 'CP' and w[-1] == 'distinct-j0' for _, _, w in ded)
            hit.append({'core': idx, 'contradiction': [str(t) for t in c],
                        'proof_steps': len(ded), 'uses_distinct_j0': uses_distinct})
        res['distinct' if distinct else 'coincident'] = hit
        print(('distinct' if distinct else 'coincident'), len(hit), [h['core'] for h in hit])
    return res


if __name__ == '__main__':
    r = main()
    if len(sys.argv) > 4:
        json.dump(r, open(sys.argv[4], 'w'), indent=1)
