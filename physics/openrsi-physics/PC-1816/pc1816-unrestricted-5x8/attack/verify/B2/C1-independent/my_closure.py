#!/usr/bin/env python3
"""Independent exact closure for the 25 B2 cores (written from scratch; no track code used).

Setting.  Schmidt-rank-3 state, K = G^{-1} Hermitian positive definite (diagonality not used).
Steered vectors s_u (u = (x, i)) are nonzero, satisfy s_u^* K s_v = 0 for u != v in the same
setting x, and s_u^* s_v = 0 for every edge {u, v} of the core.

Facts (all statements about EVERY such configuration):
  REL(a, b, m):  s_a^* K^m s_b = 0          (symmetric in a, b; m integer)
  PROP(a, b, k): s_a = c K^k s_b, c != 0     (PROP(b, a, -k) equivalent)
Rules (each sound for any Hermitian positive definite K on C^3):
  setting   REL(a, b, 1) for a != b in one setting
  edge      REL(a, b, 0) for each core edge
  transfer  PROP(a, b, k) & REL(a, c, m)  =>  REL(b, c, m + k)
  chain     PROP(a, b, k) & PROP(b, c, l) =>  PROP(a, c, k + l)
  perp      a != b with some REL(a, b, .) (so s_a, s_b are linearly independent);
            REL(y, a, n) & REL(y, b, n) & REL(z, a, n') & REL(z, b, n')
            => K^n s_y and K^n' s_z both lie in the line {s_a, s_b}^perp  =>  PROP(y, z, n' - n)
  eigroot   PROP(y, y, k), k != 0  =>  PROP(y, y, 1)   (eigenvector of K^k = eigenvector of K, K > 0)
  basis     (optional) REL(y, (x,0), n) & REL(y, (x,1), n) & REL(y, (x,2), n) => contradiction
Contradiction: REL(a, a, m) (s_a^* K^m s_a > 0).
Powers are restricted to |m| <= L only to make the closure finite (restriction loses nothing in
soundness: every derived fact is a true consequence).
"""
import itertools
import json
import sys


def closure(edges, P, L, use_eigroot=True, use_basis=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    REL = {}   # key (a, b) with a <= b -> set of m

    def key(a, b):
        return (a, b) if a <= b else (b, a)

    def add_rel(a, b, m):
        if abs(m) > L:
            return False
        s = REL.setdefault(key(a, b), set())
        if m in s:
            return False
        s.add(m)
        return True

    PROP = {}  # key (a, b) -> set of k  (stored in both directions)

    def add_prop(a, b, k):
        if abs(k) > L:
            return False
        s = PROP.setdefault((a, b), set())
        if k in s:
            return False
        s.add(k)
        PROP.setdefault((b, a), set()).add(-k)
        return True

    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            add_rel((x, i), (x, j), 1)
    for u, v in edges:
        add_rel(tuple(u), tuple(v), 0)
    for a in V:
        add_prop(a, a, 0)

    def rel(a, b):
        return REL.get(key(a, b), set())

    def contradiction():
        for a in V:
            if REL.get((a, a)):
                return ('self', a, sorted(REL[(a, a)]))
        if use_basis:
            for y in V:
                for x in range(P):
                    common = rel(y, (x, 0)) & rel(y, (x, 1)) & rel(y, (x, 2))
                    if common:
                        return ('basis', y, x, sorted(common))
        return None

    rounds = 0
    while True:
        rounds += 1
        changed = False
        c = contradiction()
        if c:
            return c, rounds, REL, PROP
        # chain
        for (a, b), ks in list(PROP.items()):
            for c2 in V:
                ls = PROP.get((b, c2))
                if not ls:
                    continue
                for k in list(ks):
                    for l in list(ls):
                        changed |= add_prop(a, c2, k + l)
        # eigroot
        if use_eigroot:
            for a in V:
                if any(k != 0 for k in PROP.get((a, a), ())):
                    changed |= add_prop(a, a, 1)
        # transfer
        for (a, b), ks in list(PROP.items()):
            for c2 in V:
                ms = rel(a, c2)
                for k in list(ks):
                    for m in list(ms):
                        changed |= add_rel(b, c2, m + k)
        # perp
        for a, b in itertools.combinations(V, 2):
            if not rel(a, b):
                continue
            on = []
            for y in V:
                for n in rel(y, a) & rel(y, b):
                    on.append((y, n))
            for (y, n), (z, n2) in itertools.product(on, on):
                changed |= add_prop(y, z, n2 - n)
        if not changed:
            c = contradiction()
            return c, rounds, REL, PROP


def main():
    state = sys.argv[1]
    P = 4
    cores = json.load(open(state))['cores']
    out = []
    allok = True
    for k, C in enumerate(cores):
        C = [tuple(map(tuple, e)) for e in C]
        res = {'core': k, 'edges': len(C), 'settings': len({u[0] for e in C for u in e})}
        found = None
        for L in (1, 2, 3, 4, 6, 8):
            c, rounds, _, _ = closure(C, P, L, use_eigroot=False, use_basis=False)
            if c:
                found = ('base rules (no eigroot, no basis)', L, c)
                break
        if not found:
            for L in (1, 2, 3, 4, 6, 8):
                c, rounds, _, _ = closure(C, P, L, use_eigroot=True, use_basis=False)
                if c:
                    found = ('with eigroot', L, c)
                    break
        if not found:
            for L in (1, 2, 3, 4, 6, 8):
                c, rounds, _, _ = closure(C, P, L, use_eigroot=True, use_basis=True)
                if c:
                    found = ('with eigroot + basis', L, c)
                    break
        if found:
            res['certified'] = True
            res['rules'] = found[0]
            res['min_L'] = found[1]
            res['contradiction'] = [str(t) for t in found[2]]
        else:
            res['certified'] = False
            allok = False
        print(res, flush=True)
        out.append(res)
    summ = {'n_cores': len(cores), 'all_certified': allok,
            'n_certified': sum(r['certified'] for r in out), 'per_core': out}
    json.dump(summ, open(sys.argv[2], 'w'), indent=1)
    print('ALL CERTIFIED' if allok else 'NOT ALL CERTIFIED', summ['n_certified'], '/', len(cores))


if __name__ == '__main__':
    main()
