#!/usr/bin/env python3
"""Metric-power closure rules of the steered-basis model encoded as CNF clauses (track M1).

Model (as in attack/exact/certify/exact_engine.py and check_certificates.py): K is a Hermitian
positive-definite 3x3 matrix (K = G^-1, Schmidt rank 3); every Alice setting x is a K-orthonormal
basis X_{x,0}, X_{x,1}, X_{x,2} of C^3 (the steered vectors); a G-adjacency edge (u, v) means
u^* v = 0.  Vertices are pairs (x, i).

Semantic variables (for a given realization each has a definite truth value):
  R(a,b,m)    a^* K^m b = 0                       (a != b; symmetric in a, b; |m| <= L)
              R(a,b,0) for a, b in different settings IS the edge variable e(a,b) of graph_sat.
  P(a,b,k)    a = lam K^k b for some lam != 0       (a != b; P(a,b,k) == P(b,a,-k); |k| <= L)
  E(a)        a is an eigenvector of K
  I(a,b)      some R(a,b,r) with |r| <= L holds     (a, b in different settings)
  H(a,m,b,c,j)  R(a,b,m) and R(a,c,m+j)            (perp-class membership)
The clause schemas below are each valid for the semantic assignment of EVERY realization
(proofs in the docstring of each generator and in check_closure_cnf.py), so adding them to the
SAT model removes no realizable configuration.  Auxiliary variables I and H are only defined in
one direction (premises -> aux), which is sound: in a realization set aux := its semantic value.

  set        R((x,i),(x,j),1)                                      K-orthonormality
  pos        -P(a,b,k) | -R(a,b,m)                                 b^* K^(k+m) b > 0
  trans      -P(a,b,k) | -R(b,c,q) | R(a,c,q-k)                    a^*K^(q-k)c = conj(lam) b^*K^q c
  chain      -P(a,b,k) | -P(b,c,l) | P(a,c,k+l)
  chaineig   -P(a,b,k) | -P(a,b,k') | E(a)   (k != k'; also E(b))   K^k b ~ K^k' b => eigenvector
  eigR       -E(b) | -R(b,c,q) | R(b,c,q')                          K b = mu b
  eigP       -E(b) | -P(a,b,k) | P(a,b,k');  -E(b) | -P(a,b,k) | E(a)
  pole       -R(d,X_i,p) | -R(d,X_l,p) | P(d,X_k,1-p)   ({i,l,k} = {0,1,2}; E(X_k) if d = X_k, p != 1)
             (K^p d and K X_k both span the perpendicular of the independent X_i, X_l)
  ind        -R(b,c,r) | I(b,c)
  hdef       -R(a,b,m) | -R(a,c,m+j) | H(a,m,b,c,j)
  perp       -H(a,m,b,c,j) | -H(d,p,b,c,j) [| -I(b,c)] | P(a,d,p-m)   (E(a) if a = d)
             (K^m a, K^p d both span the perpendicular of b and K^j c, which are independent:
              same setting -> always; cross pair -> I(b,c), or j = 0 under distinct rays)
  dr         -P(a,b,0)  for a, b in different settings              (distinct rays; optional)
"""
import itertools


class Enc:
    def __init__(self, P, ev, pool, L=3, PM=2, PJ=2, distinct=False, perp_cross=True, perp_same=True, expand=0):
        self.P, self.ev, self.pool = P, ev, pool
        self.L, self.PM, self.PJ = L, PM, PJ
        self.distinct = distinct
        self.perp_cross, self.perp_same = perp_cross, perp_same
        self.expand = expand      # 0: off; E > 0: expansion schema with |m|, |p|, |q| <= E
        self.V = [(x, i) for x in range(P) for i in range(3)]

    # ---------------------------------------------------------------- variables
    def R(self, a, b, m):
        assert a != b and abs(m) <= self.L
        if a > b:
            a, b = b, a
        if m == 0 and a[0] != b[0]:
            return self.ev(a, b)
        return self.pool.id(('R', a, b, m))

    def Pv(self, a, b, k):
        assert a != b and abs(k) <= self.L
        if a > b:
            a, b, k = b, a, -k
        return self.pool.id(('P', a, b, k))

    def E(self, a):
        return self.pool.id(('E', a))

    def I(self, b, c):
        if b > c:
            b, c = c, b
        return self.pool.id(('I', b, c))

    def H(self, a, m, b, c, j):
        return self.pool.id(('H', a, m, b, c, j))

    # ---------------------------------------------------------------- clause schemas
    def clauses(self):
        """Return dict schema -> list of clauses."""
        L, V = self.L, self.V
        rng = range(-L, L + 1)
        out = {}
        same = lambda a, b: a[0] == b[0]

        out['set'] = [[self.R((x, i), (x, j), 1)] for x in range(self.P) for i, j in itertools.combinations(range(3), 2)]

        pos = []
        for a, b in itertools.combinations(V, 2):
            for k in rng:
                for m in rng:
                    pos.append([-self.Pv(a, b, k), -self.R(a, b, m)])
        out['pos'] = pos

        trans = []
        for a, b, c in itertools.permutations(V, 3):
            for k in rng:
                for q in rng:
                    if abs(q - k) <= L:
                        trans.append([-self.Pv(a, b, k), -self.R(b, c, q), self.R(a, c, q - k)])
        out['trans'] = trans

        chain = set()
        for a, b, c in itertools.permutations(V, 3):
            for k in rng:
                for l in rng:
                    if abs(k + l) <= L:
                        chain.add(frozenset([-self.Pv(a, b, k), -self.Pv(b, c, l), self.Pv(a, c, k + l)]))
        out['chain'] = [sorted(c) for c in chain]

        ce = []
        for a, b in itertools.combinations(V, 2):
            for k, k2 in itertools.combinations(rng, 2):
                ce.append([-self.Pv(a, b, k), -self.Pv(a, b, k2), self.E(a)])
                ce.append([-self.Pv(a, b, k), -self.Pv(a, b, k2), self.E(b)])
        out['chaineig'] = ce

        eR = []
        for b, c in itertools.permutations(V, 2):
            for q in rng:
                for q2 in rng:
                    if q != q2:
                        eR.append([-self.E(b), -self.R(b, c, q), self.R(b, c, q2)])
        out['eigR'] = eR

        eP = []
        for a, b in itertools.permutations(V, 2):
            for k in rng:
                eP.append([-self.E(b), -self.Pv(a, b, k), self.E(a)])
                for k2 in rng:
                    if k != k2:
                        eP.append([-self.E(b), -self.Pv(a, b, k), self.Pv(a, b, k2)])
        out['eigP'] = eP

        pole = []
        for x in range(self.P):
            for k in range(3):
                i, l = [t for t in range(3) if t != k]
                Xi, Xl, Xk = (x, i), (x, l), (x, k)
                for d in V:
                    if d in (Xi, Xl):
                        continue
                    for p in rng:
                        if d == Xk:
                            if p != 1:
                                pole.append([-self.R(d, Xi, p), -self.R(d, Xl, p), self.E(Xk)])
                        elif abs(1 - p) <= L:
                            pole.append([-self.R(d, Xi, p), -self.R(d, Xl, p), self.Pv(d, Xk, 1 - p)])
        out['pole'] = pole

        ind = []
        for b, c in itertools.combinations(V, 2):
            if not same(b, c):
                for r in rng:
                    ind.append([-self.R(b, c, r), self.I(b, c)])
        out['ind'] = ind

        hdef, perp = [], []
        PM, PJ = self.PM, self.PJ
        for b, c in itertools.combinations(V, 2):
            if same(b, c) and not self.perp_same:
                continue
            if not same(b, c) and not self.perp_cross:
                continue
            for j in range(-PJ, PJ + 1):
                if same(b, c) and j == 0:
                    continue          # handled by the pole schema
                members = []
                for a in V:
                    if a in (b, c):
                        continue
                    for m in range(-PM, PM + 1):
                        # |m| <= PM and |m + j| <= PM: symmetric under swapping the roles of b and c
                        # (H(a,m,b,c,j) == H(a,m+j,c,b,-j)), so the clause set is relabelling-invariant
                        if abs(m + j) <= PM:
                            members.append((a, m))
                if len(members) < 2:
                    continue
                for a, m in members:
                    hdef.append([-self.R(a, b, m), -self.R(a, c, m + j), self.H(a, m, b, c, j)])
                if same(b, c) or (self.distinct and j == 0):
                    indlit = []
                else:
                    indlit = [-self.I(b, c)]
                for (a, m), (d, p) in itertools.combinations(members, 2):
                    if a == d:
                        concl = self.E(a)
                    elif abs(p - m) <= L:
                        concl = self.Pv(a, d, p - m)
                    else:
                        continue
                    perp.append([-self.H(a, m, b, c, j), -self.H(d, p, b, c, j)] + indlit + [concl])
        out['hdef'] = hdef
        out['perp'] = perp

        if self.distinct:
            out['dr'] = [[-self.Pv(a, b, 0)] for a, b in itertools.combinations(V, 2) if not same(a, b)]
        if self.expand:
            out['expand'] = self.expand_clauses()
        return out

    def expand_clauses(self):
        """Expansion through a K-orthonormal setting X:  v^*K^m w = sum_i (v^*K^p X_i)(X_i^*K^q w),
        q = m - p + 1 (sum_i X_i X_i^* = K^-1).  If two terms vanish (each through one of its factors)
        and v^*K^m w = 0, the remaining term's product vanishes:
            -l_i | -l_j | -R(v,w,m) | R(v,X_k,p) | R(X_k,w,q)
        (a factor X_k^*K^p X_k with v = X_k never vanishes and is omitted)."""
        E = self.expand
        V = self.V
        out = set()
        for v, w in itertools.permutations(V, 2):
            for x in range(self.P):
                X = [(x, i) for i in range(3)]
                for m in range(-E, E + 1):
                    for p in range(-E, E + 1):
                        q = m - p + 1
                        if abs(q) > E:
                            continue
                        main = self.R(v, w, m)

                        def left(i):
                            return None if v == X[i] else self.R(v, X[i], p)

                        def right(i):
                            return None if w == X[i] else self.R(X[i], w, q)
                        for k in range(3):
                            i, j = [t for t in range(3) if t != k]
                            concl = [l for l in (left(k), right(k)) if l is not None]
                            for li in (left(i), right(i)):
                                if li is None:
                                    continue
                                for lj in (left(j), right(j)):
                                    if lj is None:
                                        continue
                                    cl = frozenset([-li, -lj, -main] + concl)
                                    if len(cl) == 3 + len(concl):
                                        out.add(cl)
        return [sorted(c) for c in out]


if __name__ == '__main__':
    import sys
    from pysat.formula import IDPool
    P = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for L, PM, PJ in [(2, 2, 2), (3, 2, 2), (3, 3, 2), (3, 2, 3), (4, 2, 2)]:
        pool = IDPool()
        ev = lambda u, v: pool.id(('e',) + tuple(sorted((u, v))))
        enc = Enc(P, ev, pool, L, PM, PJ)
        cl = enc.clauses()
        print(L, PM, PJ, {k: len(v) for k, v in cl.items()}, 'total', sum(len(v) for v in cl.values()), 'vars', pool.top)
