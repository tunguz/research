#!/usr/bin/env python3
"""Quick pre-run check: the closure clauses (closure_enc.py) are invariant under the generators of
the relabelling group.  usage: test_invariance.py P L PM PJ [--distinct]"""
import sys

import m1util as U


def main():
    P, L, PM, PJ = map(int, sys.argv[1:5])
    distinct = '--distinct' in sys.argv
    from pysat.formula import IDPool
    import closure_enc as CE
    pool = IDPool()

    def ev(u, v):
        u, v = sorted((u, v))
        return pool.id(('e', u, v))
    enc = CE.Enc(P, ev, pool, L, PM, PJ, distinct=distinct)
    cl = [c for v in enc.clauses().values() for c in v]
    id2 = {i: o for o, i in pool.obj2id.items()}

    def act(pi, rho):
        vx = lambda w: (pi[w[0]], rho[w[0]][w[1]])
        srt = lambda a, b: (a, b) if a < b else (b, a)

        def obj(o):
            k = o[0]
            if k == 'e':
                return ('e',) + srt(vx(o[1]), vx(o[2]))
            if k == 'R':
                return ('R',) + srt(vx(o[1]), vx(o[2])) + (o[3],)
            if k == 'P':
                a, b, kk = vx(o[1]), vx(o[2]), o[3]
                return ('P', a, b, kk) if a < b else ('P', b, a, -kk)
            if k == 'E':
                return ('E', vx(o[1]))
            if k == 'I':
                return ('I',) + srt(vx(o[1]), vx(o[2]))
            if k == 'H':
                a, m, b, c, j = vx(o[1]), o[2], vx(o[3]), vx(o[4]), o[5]
                return ('H', a, m, b, c, j) if b < c else ('H', a, m + j, c, b, -j)
            raise ValueError(o)

        def lit(l):
            o = obj(id2[abs(l)])
            if o not in pool.obj2id:
                raise KeyError(o)
            j = pool.obj2id[o]
            return j if l > 0 else -j
        return lit

    S = {frozenset(c) for c in cl}
    gens = []
    idp = list(range(P))
    idr = [[0, 1, 2] for _ in range(P)]
    for x in range(P):
        for i in range(2):
            r = [row[:] for row in idr]
            r[x][i], r[x][i + 1] = i + 1, i
            gens.append((idp, r))
    for x in range(P - 1):
        p = idp[:]
        p[x], p[x + 1] = x + 1, x
        gens.append((p, idr))
    ok = True
    for k, g in enumerate(gens):
        lit = act(*g)
        try:
            img = {frozenset(lit(l) for l in c) for c in S}
            inv = img == S
        except KeyError as ex:
            inv = False
            print('  missing image variable', ex)
        ok &= inv
        print('generator', k, inv, flush=True)
    print('closure clauses', len(S), 'INVARIANT' if ok else 'NOT INVARIANT')


if __name__ == '__main__':
    main()
