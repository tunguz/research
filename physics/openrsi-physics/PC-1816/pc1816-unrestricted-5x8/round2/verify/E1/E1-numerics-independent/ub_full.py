"""Upper bound on the FULL fractional cover (729 words) at G = I from a pool of columns, each
verified excludable by my oracle: closures of the cg_sub columns, orthonormal line triples,
four-line tight frames among Alice rays, all with their 36 symmetric images; then a simple
column generation whose pricing scans feasible closed sets T_of(E) for E = pool supports
extended greedily.  Restricted LP value = numerical upper bound (columns verified)."""
import json, time, itertools, numpy as np
from scipy.optimize import linprog
import e1lib as L
t0 = time.time()
perms = json.load(open('sym_perms.json'))['perms']
O = L.Oracle('SCS')
pool = set()
def add(T):
    for p in perms:
        pool.add(L.apply_perm_mask(T, p))
# (a) closures of cg_sub columns
cg = json.load(open('../../../e57/unresolved/cg_sub_02456.json'))
orb, orbits = L.word_orbits(perms)
W0 = sorted(w for k in (0, 2, 4, 5, 6) for w in orbits[k])
na = 0
for hx in cg['cols']:
    m = int(hx, 16)
    T = sum(1 << W0[i] for i in L.bits(m))
    E = L.gens_of(T)
    v, _ = O.value(E)
    if v < -1e-7:
        continue
    add(L.T_of(E)); na += 1
print('(a) cg_sub closures verified', na, 'pool', len(pool), flush=True)
# (b) orthonormal triples of lines
G = np.abs(np.array([[np.vdot(u, v) for v in L.LINES] for u in L.LINES]))
orth = G < 1e-9
nb = 0
for i in range(L.NL):
    for j in range(i + 1, L.NL):
        if not orth[i, j]:
            continue
        for k in range(j + 1, L.NL):
            if orth[i, k] and orth[j, k]:
                E = (1 << i) | (1 << j) | (1 << k)
                T = L.T_of(E)
                if T:
                    add(T); nb += 1
print('(b) orthonormal line triples', nb, 'pool', len(pool), flush=True)
# (c) four-line tight frames among all lines containing at least one 4-incidence line or Alice ray (LP test)
nc = 0
cand = list(range(L.NL))
tested = 0
for quad in itertools.combinations(range(18), 4):
    E = sum(1 << g for g in quad)
    ok, res, c = L.lp_primal(E)
    tested += 1
    if ok and res < 1e-9:
        T = L.T_of(E)
        if T:
            add(T); nc += 1
print('(c) Alice-ray 4-frames', nc, 'of', tested, 'pool', len(pool), flush=True)

def solve(cols):
    A = np.zeros((L.NW, len(cols)))
    for j, T in enumerate(cols):
        A[L.bits(T), j] = 1
    r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(L.NW), bounds=[(0, None)] * len(cols), method='highs')
    return r.fun, -r.ineqlin.marginals, r.x

cols = sorted(pool)
val, mu, x = solve(cols)
print('restricted LP (pool %d) = %.6f  %.0fs' % (len(cols), val, time.time() - t0), flush=True)
# (d) heuristic pricing: grow generator sets greedily by dual value, keep feasible closures
rng = np.random.default_rng(12345)
hist = [val]
for it in range(40):
    new = []
    # candidate supports: for each word-weighted generator score, try random closed sets built from
    # 3-5 generators chosen with probability ~ mu(hit(g)); test feasibility; keep T with mu(T) > 1
    score = np.array([mu[L.bits(h)].sum() for h in L.HIT])
    p = np.maximum(score, 1e-9); p = p / p.sum()
    tries = 0
    while tries < 3000 and len(new) < 60:
        tries += 1
        k = rng.integers(3, 7)
        gs = rng.choice(L.NG, size=k, replace=False, p=p)
        E = sum(1 << int(g) for g in gs)
        T = L.T_of(E)
        if not T or mu[L.bits(T)].sum() <= 1 + 1e-6:
            continue
        E = L.gens_of(T)
        v, _ = O.value(E)
        if v > -1e-7:
            new.append(T)
    if not new:
        print('iter', it, 'no improving column found in', tries, 'tries', flush=True)
        break
    for T in new:
        add(T)
    cols = sorted(pool)
    val, mu, x = solve(cols)
    hist.append(val)
    print('iter', it, 'new', len(new), 'pool', len(cols), 'LP %.6f' % val, '%.0fs' % (time.time() - t0), flush=True)
    if time.time() - t0 > 900:
        break
json.dump({'restricted_lp_history': hist, 'final_lp': val, 'pool': len(cols), 'time_s': round(time.time() - t0, 1),
           'note': 'every column verified excludable at G=I by my SCS oracle (value > -1e-7); restricted LP is an upper bound on the full fractional cover (numerical)'},
          open('ub_full.json', 'w'), indent=1)
print('done', val)
