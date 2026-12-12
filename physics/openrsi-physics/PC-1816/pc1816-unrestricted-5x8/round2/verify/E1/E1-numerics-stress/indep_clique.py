"""Independent maximum-clique computation (Ostergard's Cliquer-style
algorithm, written from scratch) on the independently computed pair graph
indep_pairs.json.  Also re-checks the track's 41-clique against that graph.
Usage: indep_clique.py [order: degasc|degdesc] [time_limit_s]"""
import json
import sys
import time

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'degasc'
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 900
    d = json.load(open('indep_pairs.json'))
    adj = [int(a, 16) for a in d['adj']]
    n = len(adj)
    deg = [a.bit_count() for a in adj]
    tc = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved/clique.json'))['clique']
    ok = all((adj[u] >> v) & 1 for i, u in enumerate(tc) for v in tc[i + 1:])
    print('track clique size %d pairwise adjacent in independent graph: %s' % (len(tc), ok), flush=True)
    if mode == 'degasc':
        order = sorted(range(n), key=lambda v: (deg[v], v))
    else:
        order = sorted(range(n), key=lambda v: (-deg[v], v))
    pos = {v: i for i, v in enumerate(order)}
    # relabelled adjacency; N[i] = neighbours with larger label
    A = [0] * n
    for v in range(n):
        x = adj[v]
        m = 0
        while x:
            low = x & -x
            u = low.bit_length() - 1
            m |= 1 << pos[u]
            x ^= low
        A[pos[v]] = m
    N = [A[i] & ~((1 << (i + 1)) - 1) for i in range(n)]
    c = [0] * n
    best = [0]
    bestset = [[]]
    t0 = time.time()
    nodes = [0]
    timed_out = [False]

    def expand(U, C):
        nodes[0] += 1
        if nodes[0] % 100000 == 0 and time.time() - t0 > tl:
            timed_out[0] = True
        if timed_out[0]:
            return True
        if U == 0:
            if len(C) > best[0]:
                best[0] = len(C)
                bestset[0] = list(C)
                return True
            return False
        while U:
            if len(C) + U.bit_count() <= best[0]:
                return False
            low = U & -U
            j = low.bit_length() - 1
            if len(C) + c[j] <= best[0]:
                return False
            U ^= low
            C.append(j)
            if expand(U & N[j], C):
                C.pop()
                return True
            C.pop()
        return False

    for i in range(n - 1, -1, -1):
        expand(N[i], [i])
        c[i] = best[0]
        if timed_out[0]:
            break
    complete = not timed_out[0]
    clique = sorted(order[j] for j in bestset[0])
    assert all((adj[u] >> v) & 1 for k, u in enumerate(clique) for v in clique[k + 1:])
    print('RESULT order %s max clique %d complete %s nodes %d %.0fs' % (mode, best[0], complete, nodes[0], time.time() - t0), flush=True)
    json.dump({'order': mode, 'size': best[0], 'complete': complete, 'nodes': nodes[0], 'clique': clique,
               'track_clique_valid_in_indep_graph': ok, 'time_s': time.time() - t0},
              open('indep_clique_%s.json' % mode, 'w'))
