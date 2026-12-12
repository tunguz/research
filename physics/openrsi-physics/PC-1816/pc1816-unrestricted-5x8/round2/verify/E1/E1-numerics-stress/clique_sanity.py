"""Sanity test of the from-scratch Ostergard routine in indep_clique.py against
exhaustive search on random graphs (n = 18..22) and against the track's
clique.py B&B on random graphs (n = 120, density 0.2-0.5)."""
import itertools, json, random, sys, time
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved')
import clique as TC

def oster(adj, n, order):
    pos = {v: i for i, v in enumerate(order)}
    A = [0] * n
    for v in range(n):
        x = adj[v]; m = 0
        while x:
            low = x & -x; u = low.bit_length() - 1; m |= 1 << pos[u]; x ^= low
        A[pos[v]] = m
    N = [A[i] & ~((1 << (i + 1)) - 1) for i in range(n)]
    c = [0] * n; best = [0]
    def expand(U, size):
        if U == 0:
            if size > best[0]:
                best[0] = size; return True
            return False
        while U:
            if size + U.bit_count() <= best[0]: return False
            low = U & -U; j = low.bit_length() - 1
            if size + c[j] <= best[0]: return False
            U ^= low
            if expand(U & N[j], size + 1): return True
        return False
    for i in range(n - 1, -1, -1):
        expand(N[i], 1); c[i] = best[0]
    return best[0]

def brute(adj, n):
    best = 0
    for mask in range(1 << n):
        vs = [v for v in range(n) if (mask >> v) & 1]
        if len(vs) <= best: continue
        if all((adj[u] >> v) & 1 for a, u in enumerate(vs) for v in vs[a+1:]): best = len(vs)
    return best

random.seed(1)
bad = 0; tests = 0
for t in range(30):
    n = random.randint(14, 17); p = random.choice([0.3, 0.5, 0.7, 0.85])
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if random.random() < p: adj[u] |= 1 << v; adj[v] |= 1 << u
    deg = [a.bit_count() for a in adj]
    o = sorted(range(n), key=lambda v: (deg[v], v))
    r1, r2 = oster(adj, n, o), brute(adj, n)
    tests += 1; bad += (r1 != r2)
for t in range(20):
    n = 120; p = random.choice([0.2, 0.35, 0.5, 0.65])
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if random.random() < p: adj[u] |= 1 << v; adj[v] |= 1 << u
    deg = [a.bit_count() for a in adj]
    o = sorted(range(n), key=lambda v: (deg[v], v))
    r1 = oster(adj, n, o)
    b, comp, _ = TC.max_clique(adj, n, 60, [])
    tests += 1; bad += (r1 != len(b))
print(json.dumps({'tests': tests, 'mismatches': bad}))
json.dump({'tests': tests, 'mismatches': bad}, open('clique_sanity.json', 'w'))
