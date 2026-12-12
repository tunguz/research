#!/usr/bin/env python3
"""Maximum clique in the pair-incompatibility graph (pairs_graph.json) by
bitset branch and bound with greedy-colouring bounds (BBMC style), with a
time limit; reports the best clique found and whether the search completed.
Usage: clique.py [time_limit_s] [seed_clique_json]"""
import json
import sys
import time


def load():
    d = json.load(open('pairs_graph.json'))
    return [int(a, 16) for a in d['adj']]


def greedy_clique(adj, n, start_order):
    best = []
    for s in start_order[:200]:
        C = [s]
        P = adj[s]
        while P:
            # pick vertex in P with most neighbours in P
            bv, bd = None, -1
            x = P
            while x:
                low = x & -x
                v = low.bit_length() - 1
                d = (adj[v] & P).bit_count()
                if d > bd:
                    bv, bd = v, d
                x ^= low
            C.append(bv)
            P &= adj[bv]
        if len(C) > len(best):
            best = C
    return best


def max_clique(adj, n, time_limit=600, init=None):
    best = list(init or [])
    t0 = time.time()
    nodes = [0]
    stop = [False]

    def color_sort(P):
        order, colors = [], []
        Q = P
        k = 0
        while Q:
            k += 1
            Qk = Q
            while Qk:
                low = Qk & -Qk
                v = low.bit_length() - 1
                Qk &= ~adj[v]
                Qk &= ~low
                Q &= ~low
                order.append(v)
                colors.append(k)
        return order, colors

    def expand(C, P):
        nodes[0] += 1
        if nodes[0] % 20000 == 0 and time.time() - t0 > time_limit:
            stop[0] = True
        if stop[0]:
            return
        order, colors = color_sort(P)
        for i in range(len(order) - 1, -1, -1):
            if len(C) + colors[i] <= len(best):
                return
            v = order[i]
            C.append(v)
            NP = P & adj[v]
            if NP:
                expand(C, NP)
            elif len(C) > len(best):
                best[:] = list(C)
                print('  clique %d  nodes %d  %.0fs' % (len(best), nodes[0], time.time() - t0), flush=True)
            C.pop()
            P &= ~(1 << v)
            if stop[0]:
                return

    expand([], (1 << n) - 1)
    return best, not stop[0], nodes[0]


if __name__ == '__main__':
    tl = float(sys.argv[1]) if len(sys.argv) > 1 else 600
    adj = load()
    n = len(adj)
    order = sorted(range(n), key=lambda v: -adj[v].bit_count())
    g = greedy_clique(adj, n, order)
    print('greedy clique', len(g), flush=True)
    best, complete, nodes = max_clique(adj, n, tl, g)
    for i in range(len(best)):
        for j in range(i + 1, len(best)):
            assert (adj[best[i]] >> best[j]) & 1
    print('RESULT max clique %d complete %s nodes %d' % (len(best), complete, nodes), flush=True)
    json.dump({'clique': sorted(best), 'size': len(best), 'complete': complete, 'nodes': nodes}, open('clique.json', 'w'))
