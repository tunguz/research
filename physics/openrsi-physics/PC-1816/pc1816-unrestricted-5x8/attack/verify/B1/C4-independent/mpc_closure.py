#!/usr/bin/env python3
"""Independent re-implementation (C4 verification) of the metric-power closure.

Written from the mathematics, not from followup/check_metric_power_cores.py.

Model: vectors v_a in C^3 (nonzero), K Hermitian positive definite.
  O(a,b,m) :  v_a^* K^m v_b = 0            (symmetric in a,b)
  P(a,b,k) :  v_a = lam K^k v_b, lam != 0  (P(b,a,-k) equivalent)
Base facts: P(a,a,0); O(a,b,1) for a != b in one setting; O(a,b,0) per edge.
Rules (exponents kept only if |e| <= L, which only drops facts):
  T  P(a,b,k), O(b,c,q)                 => O(a,c,q-k)
  C  P(a,b,k), P(b,c,l)                 => P(a,c,k+l)
  X  O(a,b,m),O(a,c,n),O(d,b,p),O(d,c,q), n-m = q-p = j, b != c,
     independence of v_b and K^j v_c justified by
       (i)  some O(b,c,r)  [any r], or
       (ii) distinct-ray mode and j == 0
                                         => P(a,d,p-m)
Contradictions:
  POS  O(a,b,m) and P(a,b,k)   (gives v_b^* K^(m+k) v_b = 0)
  DIST distinct mode, a != b, P(a,b,0)
Rounds run until no new fact appears (least fixpoint) or, with
stop_early, until a contradiction appears.  All rules are monotone, so a
contradiction present at some round is present in the least fixpoint and
the verdict does not depend on stop_early.  Justifications are recorded for
proof extraction (first derivation found, rounds are breadth first).
"""
import json
import sys
from collections import defaultdict


def closure(P, edges, L=4, distinct=True, stop_early=True, log=None):
    verts = [(x, i) for x in range(P) for i in range(3)]
    N = len(verts)
    index = {v: n for n, v in enumerate(verts)}
    O = [[set() for _ in range(N)] for _ in range(N)]
    PP = [[set() for _ in range(N)] for _ in range(N)]
    just = {}

    def addO(a, b, m, why):
        if abs(m) > L or m in O[a][b]:
            return False
        O[a][b].add(m)
        O[b][a].add(m)
        just[('O', a, b, m)] = why
        if a != b:
            just[('O', b, a, m)] = ('sym', ('O', a, b, m))
        return True

    def addP(a, b, k, why):
        if abs(k) > L or k in PP[a][b]:
            return False
        PP[a][b].add(k)
        PP[b][a].add(-k)
        just[('P', a, b, k)] = why
        if not (a == b and k == 0):
            if ('P', b, a, -k) not in just:
                just[('P', b, a, -k)] = ('sym', ('P', a, b, k))
        return True

    for a in range(N):
        addP(a, a, 0, ('base_self',))
    for a in range(N):
        for b in range(a + 1, N):
            if verts[a][0] == verts[b][0]:
                addO(a, b, 1, ('base_setting',))
    for e in edges:
        u, v = tuple(e[0]), tuple(e[1])
        if u not in index or v not in index or u == v:
            raise ValueError("bad edge %r" % (e,))
        addO(index[u], index[v], 0, ('base_edge',))

    rounds = 0
    while True:
        rounds += 1
        # snapshot of current facts
        Os = [[sorted(O[a][b]) for b in range(N)] for a in range(N)]
        Ps = [[sorted(PP[a][b]) for b in range(N)] for a in range(N)]
        new = []
        # T and C
        for a in range(N):
            for b in range(N):
                for k in Ps[a][b]:
                    for c in range(N):
                        for q in Os[b][c]:
                            new.append(('O', a, c, q - k, ('T', ('P', a, b, k), ('O', b, c, q))))
                        for l in Ps[b][c]:
                            new.append(('P', a, c, k + l, ('C', ('P', a, b, k), ('P', b, c, l))))
        # X
        for b in range(N):
            for c in range(N):
                if c <= b:
                    continue
                witness = None
                if Os[b][c]:
                    witness = ('O', b, c, Os[b][c][0])
                groups = defaultdict(list)
                for a in range(N):
                    for m in Os[a][b]:
                        for n in Os[a][c]:
                            j = n - m
                            if witness is not None:
                                groups[j].append((a, m, n, witness))
                            elif distinct and j == 0:
                                groups[j].append((a, m, n, ('DISTINCT_J0',)))
                for j, hits in groups.items():
                    for s in range(len(hits)):
                        for t in range(s + 1, len(hits)):
                            a, m, n, w = hits[s]
                            d, p, q, _ = hits[t]
                            new.append(('P', a, d, p - m,
                                        ('X', ('O', a, b, m), ('O', a, c, n),
                                         ('O', d, b, p), ('O', d, c, q), w)))
        if log is not None:
            log.extend(f for f in new if f[4][0] == 'X')
        added = 0
        for f in new:
            kind, a, b, e, why = f
            if kind == 'O':
                added += addO(a, b, e, why)
            else:
                added += addP(a, b, e, why)
        contradictions = find_contradictions(N, O, PP, distinct)
        if contradictions and stop_early:
            complete = False
            break
        if not added:
            complete = True
            break

    return {
        'verts': verts, 'O': O, 'P': PP, 'just': just,
        'contradictions': contradictions, 'rounds': rounds, 'complete': complete,
    }


def find_contradictions(N, O, PP, distinct):
    out = []
    for a in range(N):
        for b in range(N):
            if O[a][b] and PP[a][b]:
                for m in sorted(O[a][b]):
                    for k in sorted(PP[a][b]):
                        out.append(('POS', ('O', a, b, m), ('P', a, b, k)))
            if distinct and a != b and 0 in PP[a][b]:
                out.append(('DIST', ('P', a, b, 0)))
    return out


def fact_set(res):
    """Fact set in vertex-label form, for comparisons."""
    verts = res['verts']
    out = set()
    N = len(verts)
    for a in range(N):
        for b in range(N):
            for m in res['O'][a][b]:
                out.add(('O', verts[a], verts[b], m))
            for k in res['P'][a][b]:
                out.add(('P', verts[a], verts[b], k))
    return out


def extract_proof(res, contradiction):
    """Topologically ordered list of (fact, justification) needed for one contradiction."""
    just = res['just']
    order = []
    seen = set()

    def visit(f):
        if f in seen:
            return
        seen.add(f)
        why = just[f]
        for prem in why[1:]:
            if isinstance(prem, tuple) and prem and prem[0] in ('O', 'P'):
                visit(prem)
        order.append((f, why))

    for prem in contradiction[1:]:
        visit(prem)
    return order


def proof_size(res, contradiction):
    return len(extract_proof(res, contradiction))


def to_json_fact(f, verts):
    return [f[0], list(verts[f[1]]), list(verts[f[2]]), f[3]]


def to_json_why(why, verts):
    out = [why[0]]
    for prem in why[1:]:
        if isinstance(prem, tuple) and prem and prem[0] in ('O', 'P'):
            out.append(to_json_fact(prem, verts))
        else:
            out.append(list(prem))
    return out


def run_file(P, path, L=4, distinct=True):
    cores = json.load(open(path))['cores']
    flagged = []
    proofs = {}
    for i, core in enumerate(cores):
        res = closure(P, core, L=L, distinct=distinct)
        if res['contradictions']:
            flagged.append(i)
            # choose the contradiction with the smallest proof
            best = min(res['contradictions'], key=lambda c: proof_size(res, c))
            steps = extract_proof(res, best)
            verts = res['verts']
            proofs[i] = {
                'contradiction': [best[0]] + [to_json_fact(f, verts) for f in best[1:]],
                'steps': [[to_json_fact(f, verts), to_json_why(w, verts)] for f, w in steps],
                'uses_distinct': any(w[0] == 'X' and w[-1] == ('DISTINCT_J0',) for _, w in steps) or best[0] == 'DIST',
                'n_contradictions_in_fixpoint': len(res['contradictions']),
            }
    return cores, flagged, proofs


if __name__ == '__main__':
    P = int(sys.argv[1])
    path = sys.argv[2]
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    out = {}
    for distinct in (True, False):
        cores, flagged, proofs = run_file(P, path, L=L, distinct=distinct)
        out['distinct' if distinct else 'coincident'] = {
            'count': len(flagged), 'total': len(cores), 'flagged': flagged, 'proofs': proofs}
        print(('distinct  ' if distinct else 'coincident'), len(flagged), '/', len(cores), flagged)
    if len(sys.argv) > 4:
        json.dump(out, open(sys.argv[4], 'w'), indent=1)
