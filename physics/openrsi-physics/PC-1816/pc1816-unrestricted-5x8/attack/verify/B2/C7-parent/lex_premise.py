#!/usr/bin/env python3
"""Independent check of the lex-leader premise for B2's exact 4x11 CNF.

Reads the CNF actually proved UNSAT (proof/P4B11_B2.cnf.gz) and checks, with my own group action:
 1. the 11 generators generate the full relabelling group (order 4! * 6^4 = 31104);
 2. the set of clauses over semantic variables (e, g1, g2, g3, s, c, d) -- base rules, coverage,
    and all core-image blocking clauses -- is mapped onto itself by every generator;
 3. the remaining clauses are either lex clauses (exactly symbreak.clauses) or the at-most-11
    counter, whose only semantic variables are the 174 Bob-group variables, and which behaves as
    "at most 11" on random 11/12-subsets (SAT/UNSAT under assumptions);
 4. lex_leq encodes xs <=_lex ys exactly, brute force incl. permuted (shared) variables.
"""
import gzip, itertools, random, sys
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
import graph_sat as GS, symbreak
from pysat.solvers import Solver

P, B = 4, 11
cnf, pool, V, cross = GS.build(P, B, None, True, False)
def ev(u, v):
    u, v = sorted((u, v)); return pool.id(('e', u, v))
lexcl = symbreak.clauses(P, ev, pool)
id2obj = {i: o for o, i in pool.obj2id.items()}
SEM = {'e', 'g1', 'g2', 'g3', 's', 'c', 'd'}

path = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz'
clauses = []
with gzip.open(path, 'rt') as f:
    cur = []
    for line in f:
        if line[0] in 'cp':
            continue
        for t in line.split():
            x = int(t)
            if x == 0:
                clauses.append(tuple(cur)); cur = []
            else:
                cur.append(x)
print('clauses read', len(clauses))

def kind(v):
    o = id2obj.get(v)
    if o is None: return 'aux'
    if isinstance(o, tuple) and o and o[0] in SEM: return 'sem'
    if isinstance(o, tuple) and o and isinstance(o[0], tuple) and o[0][0] == 'lex': return 'lex'
    return 'other:' + repr(o)[:30]

sem, rest = [], []
for c in clauses:
    (sem if all(kind(abs(l)) == 'sem' for l in c) else rest).append(c)
print('semantic clauses', len(sem), 'other', len(rest))

# --- group action on vertices (x, i): perm = (pi, rho) with rho[x] a perm of outcomes of setting x
def act(pi, rho):
    vx = lambda w: (pi[w[0]], rho[w[0]][w[1]])
    def word(t):
        out = [None] * P
        for x in range(P): out[pi[x]] = rho[x][t[x]]
        return tuple(out)
    def obj(o):
        k = o[0]
        if k == 'e':
            u, v = sorted((vx(o[1]), vx(o[2]))); return ('e', u, v)
        if k == 'g1': return ('g1', vx(o[1]))
        if k == 'g2':
            u, v = sorted((vx(o[1]), vx(o[2]))); return ('g2', u, v)
        if k == 'g3': return ('g3',) + tuple(sorted(vx(w) for w in o[1:]))
        if k == 's': return ('s', vx(o[1]))
        if k == 'c': return ('c', word(o[1]), vx(o[2]))
        if k == 'd': return ('d', word(o[1]), tuple(sorted(vx(w) for w in o[2])))
        raise ValueError(o)
    def lit(l):
        j = pool.obj2id[obj(id2obj[abs(l)])]
        return j if l > 0 else -j
    return lit

gens = []
idp = list(range(P)); idr = [[0, 1, 2] for _ in range(P)]
for x in range(P):
    for i in range(2):
        r = [row[:] for row in idr]; r[x][i], r[x][i + 1] = i + 1, i
        gens.append((idp, r))
for x in range(P - 1):
    p = idp[:]; p[x], p[x + 1] = x + 1, x
    gens.append((p, idr))

# 1. group order via closure on the 12 vertices
def vperm(g):
    pi, rho = g
    return tuple((pi[x], rho[x][i]) for x in range(P) for i in range(3))
verts = [(x, i) for x in range(P) for i in range(3)]
idx = {w: k for k, w in enumerate(verts)}
gp = [tuple(idx[w] for w in vperm(g)) for g in gens]
seen = {tuple(range(12))}; frontier = [tuple(range(12))]
while frontier:
    nxt = []
    for h in frontier:
        for g in gp:
            c = tuple(g[h[k]] for k in range(12))
            if c not in seen: seen.add(c); nxt.append(c)
    frontier = nxt
print('group order generated:', len(seen), '(expect', 24 * 6 ** 4, ')')

# 2. invariance of the semantic clause set
S = {frozenset(c) for c in sem}
ok = True
for k, g in enumerate(gens):
    lit = act(*g)
    img = {frozenset(lit(l) for l in c) for c in sem}
    inv = (img == S); ok &= inv
    print('generator', k, 'invariant', inv)
print('ALL GENERATORS PRESERVE SEMANTIC CLAUSES:', ok, '| distinct', len(S))

# 3. remaining clauses = lex clauses + counter
L = {frozenset(c) for c in lexcl}
restset = {frozenset(c) for c in rest}
counter = [c for c in rest if frozenset(c) not in L]
print('lex clauses in CNF == symbreak.clauses:', L <= restset, len(L), '| counter clauses', len(counter))
group_vars = sorted(pool.obj2id[o] for o in pool.obj2id if o[0] in ('g1', 'g2', 'g3'))
cnt_sem = {abs(l) for c in counter for l in c if kind(abs(l)) != 'aux'}
print('counter semantic vars == group vars:', cnt_sem == set(group_vars), len(group_vars))
print('counter uses only group + aux vars:', all(kind(abs(l)) in ('aux',) or abs(l) in set(group_vars) for c in counter for l in c))
rng = random.Random(12345)
res = {11: [], 12: []}
with Solver(name='cadical195', bootstrap_with=counter) as s:
    for k in (11, 12):
        for t in range(60):
            on = set(rng.sample(group_vars, k))
            res[k].append(s.solve(assumptions=[v if v in on else -v for v in group_vars]))
print('counter: 11-subsets SAT', sum(res[11]), '/60 ; 12-subsets SAT', sum(res[12]), '/60')

# 4. lex_leq brute force, ys a permutation of xs (as in use) and with fixed points
from pysat.formula import IDPool
bad = 0; tested = 0
for n in range(1, 8):
    for trial in range(40):
        perm = list(range(n)); rng.shuffle(perm)
        pl = IDPool()
        xs = [pl.id(('x', k)) for k in range(n)]
        ys = [xs[perm[k]] for k in range(n)]
        cl = symbreak.lex_leq(xs, ys, pl, 'T')
        with Solver(name='minisat22', bootstrap_with=cl) as s:
            for bits in itertools.product([0, 1], repeat=n):
                a = [xs[k] if bits[k] else -xs[k] for k in range(n)]
                yv = tuple(bits[perm[k]] for k in range(n))
                want = tuple(bits) <= yv
                got = s.solve(assumptions=a)
                tested += 1; bad += (want != got)
print('lex_leq brute force: tested', tested, 'mismatches', bad)
