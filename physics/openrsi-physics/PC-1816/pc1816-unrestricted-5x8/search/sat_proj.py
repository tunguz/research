#!/usr/bin/env python3
"""SAT search for abstract m x n pseudo-telepathy configurations with
rank-one projective measurements on both sides and the maximally entangled
qutrit pair (or more generally any configuration whose orthogonality graph is
C4-free and whose 3-outcome settings are orthogonal triples).

Slots: Alice basis x has slots 3x, 3x+1, 3x+2; Bob basis y has slots
3m + 3y + {0,1,2}.  For every pair of slots in different bases we have
  E(p,q): the two slots are the same ray,
  O(p,q): the two rays are orthogonal.
Necessary geometric axioms (C^3, Hermitian product):
  * slots in one basis are orthogonal and distinct;
  * E is an equivalence relation compatible with O; E -> not O;
  * C4-freeness: two distinct rays have at most one common orthogonal ray.
Pseudo-telepathy: every Alice word w is excluded by some Bob basis, i.e. each
of its three rays is orthogonal to some ray of w.
"""
import argparse
import itertools
import sys
import time

from pysat.formula import IDPool, CNF
from pysat.solvers import Solver


def build(m, n, sym=True, extra=None):
    S = 3 * (m + n)
    basis = [p // 3 for p in range(S)]
    pool = IDPool()
    cnf = CNF()

    def same_basis(p, q): return basis[p] == basis[q]

    def Ov(p, q):
        if p > q: p, q = q, p
        return pool.id(('O', p, q))

    def Ev(p, q):
        if p > q: p, q = q, p
        return pool.id(('E', p, q))

    TRUE = pool.id('TRUE'); cnf.append([TRUE])

    def O(p, q):
        if p == q:
            return -TRUE
        if same_basis(p, q):
            return TRUE
        return Ov(p, q)

    def E(p, q):
        if p == q:
            return TRUE
        if same_basis(p, q):
            return -TRUE
        return Ev(p, q)

    pairs = [(p, q) for p in range(S) for q in range(p + 1, S) if not same_basis(p, q)]
    for p, q in pairs:
        cnf.append([-E(p, q), -O(p, q)])
    # transitivity + congruence
    for p, q in pairs:
        for r in range(S):
            if r in (p, q):
                continue
            # E(p,q) & E(q,r) -> E(p,r)
            cnf.append([-E(p, q), -E(q, r), E(p, r)])
            cnf.append([-E(p, q), -E(p, r), E(q, r)])
            # E(p,q) -> (O(p,r) <-> O(q,r))
            cnf.append([-E(p, q), -O(p, r), O(q, r)])
            cnf.append([-E(p, q), O(p, r), -O(q, r)])
    # C4-freeness
    allpairs = [(p, q) for p in range(S) for q in range(p + 1, S)]
    for i, (p, q) in enumerate(allpairs):
        for (r, s) in allpairs[i + 1:]:
            if len({p, q, r, s}) < 4:
                continue
            lits = [-O(p, r), -O(q, r), -O(p, s), -O(q, s), E(p, q), E(r, s)]
            if TRUE in lits:
                continue
            lits = [l for l in lits if l != -TRUE]
            cnf.append(lits)
    # pseudo-telepathy from the Alice side
    alice_slots = [[3 * x + o for o in range(3)] for x in range(m)]
    bob = [[3 * m + 3 * y + b for b in range(3)] for y in range(n)]
    for w in itertools.product(range(3), repeat=m):
        ws = [alice_slots[x][w[x]] for x in range(m)]
        Xs = []
        for y in range(n):
            X = pool.id(('X', w, y)); Xs.append(X)
            for b in bob[y]:
                cnf.append([-X] + [O(a, b) for a in ws])
        cnf.append(Xs)
    if sym:
        add_symmetry_breaking(cnf, pool, m, n, O, E)
    return cnf, pool, O, E


def add_symmetry_breaking(cnf, pool, m, n, O, E):
    """Light, sound symmetry breaking.
    Outcome relabelling inside a basis and relabelling of bases are symmetries
    of the axioms and the pseudo-telepathy condition.  We only use a weak,
    clearly sound rule: nothing (kept as hook)."""
    return


def decode(model, pool, m, n, O_fun, E_fun):
    ms = set(l for l in model if l > 0)
    S = 3 * (m + n)
    def val(lit):
        if lit > 0: return lit in ms
        return -lit not in ms
    Om = [[val(O_fun(p, q)) if p != q else False for q in range(S)] for p in range(S)]
    Em = [[val(E_fun(p, q)) for q in range(S)] for p in range(S)]
    return Om, Em


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int)
    ap.add_argument('n', type=int)
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--limit', type=int, default=1)
    args = ap.parse_args()
    t = time.time()
    cnf, pool, O, E = build(args.m, args.n)
    print('vars', pool.top, 'clauses', len(cnf.clauses), 'build %.1fs' % (time.time() - t))
    with Solver(name=args.solver, bootstrap_with=cnf.clauses) as s:
        t = time.time()
        r = s.solve()
        print('result', r, '%.1fs' % (time.time() - t))
        if r:
            Om, Em = decode(s.get_model(), pool, args.m, args.n, O, E)
            S = 3 * (args.m + args.n)
            # ray classes
            cls = []
            seen = set()
            for p in range(S):
                if p in seen: continue
                c = [q for q in range(S) if Em[p][q]]
                seen.update(c); cls.append(c)
            print('distinct rays', len(cls))
            for c in cls:
                print(c)


if __name__ == '__main__':
    main()
