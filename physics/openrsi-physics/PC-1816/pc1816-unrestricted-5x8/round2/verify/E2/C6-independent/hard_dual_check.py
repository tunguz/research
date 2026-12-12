#!/usr/bin/env python3
"""Re-price the STORED duals of the two hard orbits (lb7_pass1 / lb7_pass2)
with the independent oracle.  U_clique = max mu-weight clique of the graph
'pair co-excludable by one setting' (oracle errs on the feasible side, so
extra edges only enlarge U_clique) is an upper bound on max_T mu(T); then
sum(mu)/max(1,U_clique) is a valid Farley lower bound.  Also an exact B&B
(pairwise-compatibility bound) when it finishes within a node cap.  Numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys, json, time, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep as I
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'


def max_clique(S, wt, adj):
    n = len(S)
    rows = []
    for i, j in itertools.combinations(range(n), 2):
        if not adj[i][j]:
            r = np.zeros(n); r[i] = 1; r[j] = 1
            rows.append(r)
    c = -np.array([wt[w] for w in S])
    cons = [LinearConstraint(np.array(rows), -np.inf, 1)] if rows else []
    res = milp(c, constraints=cons, integrality=np.ones(n), bounds=Bounds(0, 1),
               options={'time_limit': 120, 'mip_rel_gap': 0})
    x = np.round(res.x) if res.x is not None else None
    # dual bound of the MILP is the safe upper bound
    ub = -res.mip_dual_bound if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else None
    return -res.fun, ub, res.status, ([S[i] for i in range(n) if x is not None and x[i] > 0.5])


def bb_exact(orb, S, wt, adj, node_cap):
    pos = {w: i for i, w in enumerate(S)}
    elig = {w: orb.elig[w] for w in S}
    best, bestT, visited, nodes = 0.0, None, set(), 0
    stack = [elig[w] for w in sorted(S, key=lambda w: wt[w])]
    capped, ob = False, 0.0
    while stack:
        E = stack.pop()
        if E in visited:
            continue
        visited.add(E)
        T = [w for w in S if (elig[w] & E) == E]
        wT = sum(wt[w] for w in T)
        cand = [w for w in S if (elig[w] & E) != E and (elig[w] & E) != 0
                and all(adj[pos[w]][pos[u]] for u in T)]
        bound = wT + sum(wt[w] for w in cand)
        if bound <= best + 1e-12:
            continue
        nodes += 1
        if nodes > node_cap:
            capped = True; ob = max(ob, bound); continue
        if not orb.feasible(E):
            continue
        if wT > best:
            best, bestT = wT, T
        ch = {}
        for w in cand:
            E2 = E & elig[w]
            if E2 not in visited and E2 not in ch:
                ch[E2] = sum(wt[u] for u in S if (elig[u] & E2) == E2)
        for E2 in sorted(ch, key=lambda e: ch[e]):
            stack.append(E2)
    return (max(best, ob) if capped else best), best, not capped, nodes, bestT


if __name__ == '__main__':
    node_cap = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
    R = I.library(); B = I.bases_of(R)
    out = []
    for fn in ('lb7_pass1.jsonl', 'lb7_pass2.jsonl'):
        for l in open(SRC + fn):
            r = json.loads(l)
            bm = r.get('best_mu')
            if not bm or bm['exact_pricing']:
                continue
            t = time.time()
            o = I.Orbit(R, B, r['idx'])
            mu = {int(w): float(x) for w, x in bm['mu'] if x > 0}
            S = sorted(mu)
            single = {w: o.feasible(o.elig[w]) for w in S}
            S = [w for w in S if single[w]]
            n = len(S)
            adj = [[True] * n for _ in range(n)]
            npairs = 0
            for i, j in itertools.combinations(range(n), 2):
                f = o.feasible(o.elig[S[i]] & o.elig[S[j]])
                adj[i][j] = adj[j][i] = f
                npairs += f
            val, ub, st, cl = max_clique(S, mu, adj)
            Ucl = ub if ub is not None else val
            summu = sum(mu.values())
            rec = {'file': fn, 'idx': r['idx'], 'claimed_lb': r['lb'], 'claimed_U_up': bm['U_up'], 'sum_mu': summu,
                   'supp': len(mu), 'unexcludable_in_supp': [w for w in mu if not single.get(w, False)],
                   'compatible_pairs': npairs, 'pairs': n * (n - 1) // 2,
                   'U_clique': val, 'U_clique_dual_bound': ub, 'milp_status': st, 'lb_clique': summu / max(1.0, Ucl)}
            print(rec, flush=True)
            Ux, bx, ex, nodes, bT = bb_exact(o, S, mu, adj, node_cap)
            rec.update({'U_bb': Ux, 'U_bb_best': bx, 'U_bb_exact': ex, 'bb_nodes': nodes, 'lb_bb': summu / max(1.0, Ux),
                        'bestT_bb': bT, 'oracle': o.stats, 'time': time.time() - t})
            print({k: rec[k] for k in ('file', 'idx', 'U_bb', 'U_bb_exact', 'bb_nodes', 'lb_bb', 'time')}, flush=True)
            out.append(rec)
            json.dump(out, open(os.path.join(HERE, 'hard_dual_check.json'), 'w'), indent=1)
