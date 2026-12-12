"""Maximum clique of the incompatibility graph (pairs_mine.json), own bitset branch and bound
with greedy-colouring bounds (MCQ/BBMC style).  Also checks the track's 41-clique."""
import json, sys, time
sys.setrecursionlimit(10000)
d = json.load(open('pairs_mine.json'))
adj0 = [int(x, 16) for x in d['adj']]
n = len(adj0)
deg = [bin(a).count('1') for a in adj0]
# initial order: non-increasing degree (renumber so that bit i = i-th vertex in this order)
order = sorted(range(n), key=lambda v: -deg[v])
pos = {v: i for i, v in enumerate(order)}
adj = [0] * n
for v in range(n):
    m = 0
    for u in range(n):
        if (adj0[v] >> u) & 1:
            m |= 1 << pos[u]
    adj[pos[v]] = m
tc = json.load(open('../../../e57/unresolved/clique.json'))['clique']
ok = all((adj0[a] >> b) & 1 for i, a in enumerate(tc) for b in tc[i + 1:])
print('track clique size', len(tc), 'is clique in my graph:', ok, flush=True)
best = [list(pos[v] for v in tc)] if ok else [[]]
nodes = [0]
t0 = time.time()
tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 1500
timed_out = [False]

def color_sort(P):
    ordv, cols = [], []
    U = P
    k = 0
    while U:
        k += 1
        Q = U
        while Q:
            low = Q & -Q
            v = low.bit_length() - 1
            Q &= ~adj[v] & ~low
            U &= ~low
            ordv.append(v); cols.append(k)
    return ordv, cols

def expand(C, P):
    nodes[0] += 1
    if nodes[0] % 20000 == 0:
        print('nodes', nodes[0], 'best', len(best[0]), '%.0fs' % (time.time() - t0), flush=True)
        if time.time() - t0 > tlim:
            timed_out[0] = True
    if timed_out[0]:
        return
    ordv, cols = color_sort(P)
    for i in range(len(ordv) - 1, -1, -1):
        if len(C) + cols[i] <= len(best[0]):
            return
        v = ordv[i]
        NP = P & adj[v]
        C.append(v)
        if NP == 0:
            if len(C) > len(best[0]):
                best[0] = list(C)
                print('new best', len(C), flush=True)
        else:
            expand(C, NP)
        C.pop()
        P &= ~(1 << v)

expand([], (1 << n) - 1)
cl = sorted(order[v] for v in best[0])
okb = all((adj0[a] >> b) & 1 for i, a in enumerate(cl) for b in cl[i + 1:])
res = {'max_clique_size': len(cl), 'clique': cl, 'is_clique': okb, 'complete': not timed_out[0], 'nodes': nodes[0],
       'time_s': round(time.time() - t0, 1), 'track_clique_valid_in_my_graph': ok}
print(res, flush=True)
json.dump(res, open('clique_mine.json', 'w'))
