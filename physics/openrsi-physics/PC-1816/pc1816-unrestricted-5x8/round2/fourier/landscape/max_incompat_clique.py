import sys, numpy as np, time
adj = np.load(sys.argv[1])           # compatibility
inc = ~adj
np.fill_diagonal(inc, False)
n = inc.shape[0]
nb = [0] * n
for i in range(n):
    x = 0
    for j in np.nonzero(inc[i])[0]:
        x |= 1 << int(j)
    nb[i] = x
deg = inc.sum(1)
print('incompat degree: min', deg.min(), 'max', deg.max(), 'mean', deg.mean())
best = []
t0 = time.time()
def expand(R, P):
    global best
    if len(R) > len(best):
        best = list(R); print('clique', len(best), best, '%.1fs' % (time.time() - t0), flush=True)
    if len(R) + bin(P).count('1') <= len(best):
        return
    # greedy coloring bound
    Q = P; cols = 0
    while Q:
        cols += 1
        avail = Q
        while avail:
            v = (avail & -avail).bit_length() - 1
            avail &= ~nb[v] & ~(1 << v)
            Q &= ~(1 << v)
    if len(R) + cols <= len(best):
        return
    while P:
        v = (P & -P).bit_length() - 1
        expand(R + [v], P & nb[v])
        P &= ~(1 << v)
        if len(R) + bin(P).count('1') <= len(best):
            return
target = int(sys.argv[2]) if len(sys.argv) > 2 else 99
order = np.argsort(-deg)
# vertices by degree; standard clique search
P = (1 << n) - 1
expand([], P)
print('max incompatible clique', len(best), best)
