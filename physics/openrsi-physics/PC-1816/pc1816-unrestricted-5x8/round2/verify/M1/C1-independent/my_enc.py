#!/usr/bin/env python3
"""Independent re-encoding (verifier for claim M1/C1) of the steered-basis model WITHOUT the
distinct-ray assumption, with ALL steered-basis Bob settings available (B = infinity).

Written from scratch from the geometric definitions (no code shared with the track).

Geometry: K Hermitian positive definite (K = G^-1); each Alice setting x is a K-orthonormal basis
X_{x,0..2} of C^3 (steered vectors).  Vertices v = (x, i).
Variables (keys; truth value fixed by any realization):
  ('R',a,b,m)  a^* K^m b = 0         (a<b canonical; R(a,b,0) for a,b in different settings = edge)
  ('P',a,b,k)  a = lam K^k b, lam!=0 (a<b canonical; P(b,a,k) == P(a,b,-k))
  ('E',a)      a is an eigenvector of K
  ('t',W,T)    word W is excluded by the T3 basis on triangle T (T disjoint from W); defined one way
Coverage with all Bob settings available (T1(u) for every u is always available):
  word W excluded  <=  W contains a cross edge  OR  some triangle T (disjoint from W) has every vertex
  adjacent to a vertex of W in another setting.
Rules (each derived independently, see derivations in comments):
  rule2, C4', set, pos, trans, chain, chaineig, eigR, eigP, pole, perp (with P(b,c,j) as the
  dependence escape instead of an independence witness).
Symmetry breaking: lex-leader x <=_lex x o sigma on the edge variables for a chosen subset S of the
relabelling group (settings x outcomes); invariance of the whole non-lex clause set under every
sigma in S is verified explicitly before solving.
"""
import itertools
import json
import random
import sys
import time

L_DEF, PM_DEF, PJ_DEF = 3, 2, 2
SAMESET = '--sameset' in sys.argv


def canonR(a, b, m):
    assert a != b
    if a > b:
        a, b = b, a
    return ('R', a, b, m)


def canonP(a, b, k):
    assert a != b
    if a > b:
        a, b, k = b, a, -k
    return ('P', a, b, k)


def build_semantic(P, L=L_DEF, PM=PM_DEF, PJ=PJ_DEF, with_cover=True):
    """Return dict section -> list of clauses; a clause is a tuple of (sign, key)."""
    V = [(x, i) for x in range(P) for i in range(3)]
    rng = range(-L, L + 1)
    same = lambda a, b: a[0] == b[0]
    R = lambda a, b, m: canonR(a, b, m)
    Pk = lambda a, b, k: canonP(a, b, k)
    E = lambda a: ('E', a)
    S = {}

    def put(name, cl):
        S.setdefault(name, set()).add(frozenset(cl))

    # rule 2: u cannot be orthogonal to all three vectors of another basis (they span C^3)
    for u in V:
        for x in range(P):
            if x != u[0]:
                put('rule2', [(-1, R(u, (x, i), 0)) for i in range(3)])
    # C4': p,r both orthogonal to q,s  =>  p ~ r or q ~ s  (perpendicular of 2 independent vectors is a line)
    for p, q, r, s in itertools.permutations(V, 4):
        pairs = [(p, q), (q, r), (r, s), (s, p)]
        if all(not same(a, b) for a, b in pairs):
            put('c4', [(-1, R(a, b, 0)) for a, b in pairs] + [(1, Pk(p, r, 0)), (1, Pk(q, s, 0))])
    # set: X_i^* K X_j = 0 (K-orthonormal basis)
    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            put('set', [(1, R((x, i), (x, j), 1))])
    # pos: a = lam K^k b  =>  a^* K^m b = conj(lam) b^* K^(k+m) b != 0
    for a, b in itertools.permutations(V, 2):
        for k in rng:
            for m in rng:
                put('pos', [(-1, Pk(a, b, k)), (-1, R(a, b, m))])
    # trans: a = lam K^k b, b^* K^q c = 0  =>  a^* K^(q-k) c = conj(lam) b^* K^q c = 0
    for a, b, c in itertools.permutations(V, 3):
        for k in rng:
            for q in rng:
                if abs(q - k) <= L:
                    put('trans', [(-1, Pk(a, b, k)), (-1, R(b, c, q)), (1, R(a, c, q - k))])
    # chain
    for a, b, c in itertools.permutations(V, 3):
        for k in rng:
            for l in rng:
                if abs(k + l) <= L:
                    put('chain', [(-1, Pk(a, b, k)), (-1, Pk(b, c, l)), (1, Pk(a, c, k + l))])
    # chaineig: a ~ K^k b and a ~ K^k' b (k != k') => K^(k-k') b ~ b => b eigvec (K pd), then a ~ b eigvec
    for a, b in itertools.permutations(V, 2):
        for k, k2 in itertools.combinations(rng, 2):
            put('chaineig', [(-1, Pk(a, b, k)), (-1, Pk(a, b, k2)), (1, E(a))])
            put('chaineig', [(-1, Pk(a, b, k)), (-1, Pk(a, b, k2)), (1, E(b))])
    # eigR: K b = mu b => b^* K^q c = mu^q b^* c
    for b, c in itertools.permutations(V, 2):
        for q in rng:
            for q2 in rng:
                if q != q2:
                    put('eigR', [(-1, E(b)), (-1, R(b, c, q)), (1, R(b, c, q2))])
    # eigP: b eigvec, a = lam K^k b = lam mu^k b => a eigvec and a ~ K^k' b
    for a, b in itertools.permutations(V, 2):
        for k in rng:
            put('eigP', [(-1, E(b)), (-1, Pk(a, b, k)), (1, E(a))])
            for k2 in rng:
                if k2 != k:
                    put('eigP', [(-1, E(b)), (-1, Pk(a, b, k)), (1, Pk(a, b, k2))])
    # pole: K^p d orth X_i, X_l and K X_k orth X_i, X_l (X_i^* K X_k = 0); X_i, X_l independent
    #       => K^p d ~ K X_k => d ~ K^(1-p) X_k  (d = X_k, p != 1 => X_k eigvec)
    for x in range(P):
        for k in range(3):
            i, l = [t for t in range(3) if t != k]
            Xi, Xl, Xk = (x, i), (x, l), (x, k)
            for d in V:
                if d in (Xi, Xl):
                    continue
                for p in rng:
                    if d == Xk:
                        if p != 1:
                            put('pole', [(-1, R(d, Xi, p)), (-1, R(d, Xl, p)), (1, E(Xk))])
                    elif abs(1 - p) <= L:
                        put('pole', [(-1, R(d, Xi, p)), (-1, R(d, Xl, p)), (1, Pk(d, Xk, 1 - p))])
    # perp: K^m a and K^p d both orthogonal to b and K^j c.  If b, K^j c are dependent then
    #       b = lam K^j c, i.e. P(b,c,j); otherwise K^m a ~ K^p d, i.e. a ~ K^(p-m) d (a = d: eigvec).
    #       (same setting, j = 0 is the pole rule)
    for b, c in itertools.combinations(V, 2):
        for j in range(-PJ, PJ + 1):
            if same(b, c) and j == 0:
                continue
            members = [(a, m) for a in V if a not in (b, c) for m in range(-PM, PM + 1) if abs(m + j) <= PM]
            dep = (1, Pk(b, c, j))
            for (a, m), (d, p) in itertools.combinations(members, 2):
                if a == d:
                    concl = (1, E(a))
                elif abs(p - m) <= L:
                    concl = (1, Pk(a, d, p - m))
                else:
                    continue
                put('perp', [(-1, R(a, b, m)), (-1, R(a, c, m + j)), (-1, R(d, b, p)), (-1, R(d, c, p + j)),
                             dep, concl])
    if with_cover:
        if SAMESET:
            # extension: same-setting orthogonality (R(a,b,0) for a, b in one setting) also counts, both inside
            # Bob's T3 triple (any three mutually orthogonal steered rays) and as the neighbour of a T3 vertex
            tris = list(itertools.combinations(V, 3))
        else:
            tris = [T for T in itertools.combinations(V, 3) if len({t[0] for t in T}) == 3]
        for word in itertools.product(range(3), repeat=P):
            W = tuple((x, word[x]) for x in range(P))
            lits = [(1, R(a, b, 0)) for a, b in itertools.combinations(W, 2)]
            for T in tris:
                if set(T) & set(W):
                    continue
                t = ('t', W, T)
                lits.append((1, t))
                for q, r in itertools.combinations(T, 2):
                    put('tdef', [(-1, t), (1, R(q, r, 0))])
                for q in T:
                    if SAMESET:
                        put('tdef', [(-1, t)] + [(1, R(q, w, 0)) for w in W if w != q])
                    else:
                        put('tdef', [(-1, t)] + [(1, R(q, w, 0)) for w in W if w[0] != q[0]])
            put('cover', lits)
    return S


# ------------------------------------------------------------------ group action
def act_vertex(sig, v):
    pi, taus = sig
    return (pi[v[0]], taus[v[0]][v[1]])


def act_key(sig, key):
    tag = key[0]
    if tag == 'R':
        return canonR(act_vertex(sig, key[1]), act_vertex(sig, key[2]), key[3])
    if tag == 'P':
        return canonP(act_vertex(sig, key[1]), act_vertex(sig, key[2]), key[3])
    if tag == 'E':
        return ('E', act_vertex(sig, key[1]))
    if tag == 't':
        W = tuple(sorted(act_vertex(sig, w) for w in key[1]))
        T = tuple(sorted(act_vertex(sig, w) for w in key[2]))
        return ('t', W, T)
    raise ValueError(key)


def group_subset(P, nrand, seed=1):
    ident3 = (0, 1, 2)
    perms3 = list(itertools.permutations(range(3)))
    out = []
    for pi in itertools.permutations(range(P)):
        if pi != tuple(range(P)):
            out.append((pi, tuple(ident3 for _ in range(P))))
    for x in range(P):
        for t in perms3:
            if t != ident3:
                taus = [ident3] * P
                taus[x] = t
                out.append((tuple(range(P)), tuple(taus)))
    rnd = random.Random(seed)
    allpi = list(itertools.permutations(range(P)))
    seen = set(out)
    identity = (tuple(range(P)), tuple(ident3 for _ in range(P)))
    target = len(out) + nrand
    tries = 0
    while len(out) < target and tries < 10 ** 6:
        tries += 1
        sig = (rnd.choice(allpi), tuple(rnd.choice(perms3) for _ in range(P)))
        if sig not in seen and sig != identity:
            seen.add(sig)
            out.append(sig)
    return out


def lex_clauses(xs, ys, newvar):
    """Clauses (over int literals) with: exists aux satisfying them  <=>  xs <=_lex ys."""
    cls = []
    prev = None
    for i, (x, y) in enumerate(zip(xs, ys)):
        pre = [] if prev is None else [-prev]
        if x != y:
            cls.append(pre + [-x, y])
        if i == len(xs) - 1:
            break
        eq = newvar()
        if x == y:
            cls.append(pre + [eq])
        else:
            cls.append(pre + [x, y, eq])
            cls.append(pre + [-x, -y, eq])
        prev = eq
    return cls


def test_lex(trials=3000):
    """Brute-force check of lex_clauses on small vectors."""
    from pysat.solvers import Solver
    rnd = random.Random(7)
    for _ in range(trials):
        n = rnd.randint(1, 6)
        perm = list(range(n))
        rnd.shuffle(perm)
        xs = list(range(1, n + 1))
        ys = [xs[perm[i]] for i in range(n)]
        top = [n]

        def nv():
            top[0] += 1
            return top[0]
        cls = lex_clauses(xs, ys, nv)
        for bits in itertools.product([0, 1], repeat=n):
            xv = list(bits)
            yv = [bits[perm[i]] for i in range(n)]
            truth = xv <= yv
            with Solver(name='minisat22', bootstrap_with=cls) as s:
                ok = s.solve(assumptions=[(i + 1) if bits[i] else -(i + 1) for i in range(n)])
            if ok != truth:
                return False
    return True


def main():
    P = int(sys.argv[1])
    nrand = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    solver_name = sys.argv[3] if len(sys.argv) > 3 else 'cadical195'
    out_prefix = sys.argv[4] if len(sys.argv) > 4 else f'myenc_P{P}'
    t0 = time.time()
    log = {'P': P, 'nrand': nrand, 'solver': solver_name}
    S = build_semantic(P)
    log['sections'] = {k: len(v) for k, v in S.items()}
    allcl = set()
    for v in S.values():
        allcl |= v
    log['semantic_clauses'] = len(allcl)
    print('built', log['sections'], 'total', len(allcl), f'{time.time()-t0:.1f}s', flush=True)
    G = group_subset(P, nrand) if nrand >= 0 else []
    # invariance check of the full non-lex clause set under a GENERATING set of the relabelling group
    # (adjacent setting transpositions + outcome transpositions (0 1), (1 2) in every setting);
    # every sigma used for lex is a product of these, so invariance extends to it.
    ident3 = (0, 1, 2)
    gens = []
    for x in range(P - 1):
        pi = list(range(P)); pi[x], pi[x + 1] = pi[x + 1], pi[x]
        gens.append((tuple(pi), tuple(ident3 for _ in range(P))))
    for x in range(P):
        for t in ((1, 0, 2), (0, 2, 1)):
            taus = [ident3] * P; taus[x] = t
            gens.append((tuple(range(P)), tuple(taus)))
    log['generators'] = [[list(g[0]), [list(t) for t in g[1]]] for g in gens]
    bad = 0
    for sig in gens:
        for cl in allcl:
            img = frozenset((s, act_key(sig, k)) for s, k in cl)
            if img not in allcl:
                bad += 1
                break
    log['group_elements'] = len(G)
    log['invariance_failures'] = bad
    print('invariance failures', bad, 'over', len(gens), 'generators', f'{time.time()-t0:.1f}s', flush=True)
    if bad:
        json.dump(log, open(out_prefix + '.json', 'w'), indent=1)
        sys.exit(1)
    # integer ids
    ids = {}

    def vid(k):
        if k not in ids:
            ids[k] = len(ids) + 1
        return ids[k]
    V = [(x, i) for x in range(P) for i in range(3)]
    edges = [canonR(a, b, 0) for a, b in itertools.combinations(V, 2) if a[0] != b[0]]
    for k in edges:
        vid(k)
    cnf = []
    for cl in sorted(allcl, key=lambda c: sorted((s, repr(k)) for s, k in c)):
        cnf.append([s * vid(k) for s, k in cl])
    top = [len(ids)]
    for cl in cnf:
        pass

    def nv():
        top[0] += 1
        return top[0]
    # make sure all ids allocated before aux
    top[0] = len(ids)
    lexcl = []
    xs = [ids[k] for k in edges]
    for sig in G:
        ys = [vid(act_key(sig, k)) for k in edges]
        lexcl.extend(lex_clauses(xs, ys, nv))
    log['lex_clauses'] = len(lexcl)
    log['vars'] = top[0]
    print('lex clauses', len(lexcl), 'vars', top[0], flush=True)
    from pysat.solvers import Solver
    t1 = time.time()
    with Solver(name=solver_name, bootstrap_with=cnf + lexcl) as s:
        res = s.solve()
        log['result'] = 'SAT' if res else 'UNSAT'
        log['solve_seconds'] = round(time.time() - t1, 2)
        if res:
            model = set(l for l in s.get_model() if l > 0)
            log['edges_true'] = [[list(k[1]), list(k[2])] for k in edges if ids[k] in model]
    print('result', log['result'], log['solve_seconds'], flush=True)
    json.dump(log, open(out_prefix + '.json', 'w'), indent=1)
    # also save the CNF (without lex) and lex clauses for re-use by the soundness tester
    if '--dump' in sys.argv:
        import gzip
        with gzip.open(out_prefix + '.cnf.gz', 'wt') as f:
            f.write(f'p cnf {top[0]} {len(cnf)+len(lexcl)}\n')
            for c in cnf + lexcl:
                f.write(' '.join(map(str, c)) + ' 0\n')
        inv = {v: repr(k) for k, v in ids.items()}
        with gzip.open(out_prefix + '.varmap.json.gz', 'wt') as f:
            json.dump(inv, f)


if __name__ == '__main__':
    if sys.argv[1] == 'testlex':
        print('lex encoder brute-force test:', test_lex())
    else:
        main()
