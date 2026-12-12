"""Relaxed pricing at G = I for the final dual mu of unresolved_cg2.json:
max mu(T) over word sets T with d(E(T)) <= eps, where d is the Frobenius
distance from I to cone(E(T)) (verifier's own generators and SOCP).  Any T
feasible at some G' with ||G' - I||_F <= eps (trace-3 normalisation) passes,
so 'no T heavier than 1' certifies the Farley bound sum(mu) for every such G'.
Also records the smallest distance among rejected heavy candidates (margin).
NUMERICAL.  Usage: step2_relaxed_pricing.py eps [node_limit] [mu_json] [tag]"""
import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
import n3lib as L

def relaxed_max(gen, D, mu, eps, lower, node_limit, deadline):
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    elig = {w: gen.elig(w) for w in words}
    best = [lower, None]
    nodes = [0]
    margin = [np.inf, None]      # min distance among rejected candidate sets heavier than lower
    passed_heavy = []            # sets heavier than 1+1e-7 that passed the relaxed test (should be none)
    maxd_passed = [0.0]
    stack = [(0, (), 0.0, (1 << len(gen.masks)) - 1)]
    timed_out = False
    while stack:
        pos, T, wT, E = stack.pop()
        nodes[0] += 1
        if nodes[0] > node_limit or time.time() > deadline:
            timed_out = True; break
        rest = 0.0
        for w in words[pos:]:
            if E & elig[w]: rest += mu[w]
        if wT + rest <= best[0] + 1e-12:
            continue
        children = []
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0: continue
            dv, st, _ = D.d(E2)
            wT2 = wT + mu[w]
            if dv > eps:
                if wT2 > lower and dv < margin[0]: margin[0], margin[1] = dv, (list(T) + [w], round(wT2, 6), st)
                continue
            maxd_passed[0] = max(maxd_passed[0], dv)
            if wT2 > best[0] + 1e-12:
                best[0], best[1] = wT2, (list(T) + [w], dv)
                if wT2 > 1 + 1e-7: passed_heavy.append((list(T) + [w], wT2, dv))
            children.append((q + 1, T + (w,), wT2, E2))
        stack.extend(reversed(children))
    return {'best': best[0], 'best_set': best[1], 'nodes': nodes[0], 'timed_out': timed_out,
            'min_dist_rejected_heavy': margin[0], 'min_dist_rejected_heavy_set': margin[1],
            'passed_heavy': passed_heavy[:20], 'max_dist_accepted': maxd_passed[0]}

if __name__ == '__main__':
    eps = float(sys.argv[1])
    node_limit = int(sys.argv[2]) if len(sys.argv) > 2 else 5_000_000
    mujson = sys.argv[3] if len(sys.argv) > 3 else os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')
    tag = sys.argv[4] if len(sys.argv) > 4 else ''
    t0 = time.time()
    af, ae = L.config_exact()
    gen = L.Gen(ae)
    d = json.load(open(mujson))
    mu = np.array(d['final_mu'])
    D = L.Dist(gen)
    res = relaxed_max(gen, D, mu, eps, 1.0 + 1e-7, node_limit, t0 + 1500)
    res.update({'eps': eps, 'sum_mu': float(mu.sum()), 'nsolve': D.nsolve, 'status_count': D.status_count,
                'time': round(time.time() - t0, 1), 'label': 'numerical'})
    json.dump(res, open(os.path.join(HERE, 'step2_relaxed_eps%g%s.json' % (eps, tag)), 'w'), indent=1, default=str)
    print(json.dumps(res, default=str))
