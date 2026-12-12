"""Pairwise co-excludability at G = I for all 81 words, then max clique of mutually NON-co-excludable
words (a clique of size k gives fractional cover >= k, since no POVM excludes two of them)."""
import json, itertools, time
import numpy as np
import closed_sets as CS
from mub_common import WORDS

if __name__ == '__main__':
    t0 = time.time()
    n = 81
    co = np.zeros((n, n), bool)
    margins = {}
    for a, b in itertools.combinations(range(n), 2):
        T = (1 << a) | (1 << b)
        ok, how, v = CS.feasible(CS.E_of(T))
        co[a, b] = co[b, a] = ok
        margins['%d,%d' % (a, b)] = (bool(ok), how, None if v is None else float(v))
    print('pairs co-excludable', int(co.sum() // 2), 'of', n * (n - 1) // 2, '%.0fs' % (time.time() - t0), flush=True)
    sdp_margins = [v for (ok, how, v) in margins.values() if how.startswith('sdp') and v is not None]
    print('SDP min-trace values: infeasible ones closest to 0:', sorted([v for v in sdp_margins if v < -1e-6], reverse=True)[:5],
          ' feasible ones most negative:', sorted([v for v in sdp_margins if v >= -1e-6])[:5], flush=True)
    # max clique in the non-co-excludability graph (simple branch and bound)
    adj = [set(j for j in range(n) if j != i and not co[i, j]) for i in range(n)]
    best = []

    def expand(R, P):
        global best
        if len(R) > len(best):
            best = list(R)
        if len(R) + len(P) <= len(best):
            return
        for v in sorted(P, key=lambda u: -len(adj[u] & P)):
            if len(R) + len(P) <= len(best):
                return
            expand(R + [v], P & adj[v])
            P = P - {v}
    expand([], set(range(n)))
    print('max clique of pairwise non-co-excludable words:', len(best), [''.join(map(str, WORDS[k])) for k in best], flush=True)
    json.dump({'co_excludable_pairs': int(co.sum() // 2), 'max_clique': [''.join(map(str, WORDS[k])) for k in best],
               'pair_margins': margins}, open('pair_graph.json', 'w'))
    print('done %.0fs' % (time.time() - t0))
