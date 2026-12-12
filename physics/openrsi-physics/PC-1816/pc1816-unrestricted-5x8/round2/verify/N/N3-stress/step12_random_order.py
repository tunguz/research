"""Order-robustness of the relaxed pricing: same search as step2 but words taken
in a random order (seeded) instead of decreasing weight; eps = 1e-6 and 0.02.
NUMERICAL."""
import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
import n3lib as L
def search(gen, D, mu, order, eps, lower, deadline):
    elig = {w: gen.elig(w) for w in order}
    best = lower; bestset = None; nodes = 0; margin = np.inf
    stack = [(0, (), 0.0, (1 << len(gen.masks)) - 1)]
    while stack:
        pos, T, wT, E = stack.pop(); nodes += 1
        if time.time() > deadline: return best, bestset, nodes, margin, False
        rest = sum(mu[w] for w in order[pos:] if E & elig[w])
        if wT + rest <= best + 1e-12: continue
        ch = []
        for qq in range(pos, len(order)):
            w = order[qq]; E2 = E & elig[w]
            if E2 == 0: continue
            dv = D.d(E2)[0]; wT2 = wT + mu[w]
            if dv > eps:
                if wT2 > lower: margin = min(margin, dv)
                continue
            if wT2 > best + 1e-12: best, bestset = wT2, T + (w,)
            ch.append((qq + 1, T + (w,), wT2, E2))
        stack.extend(reversed(ch))
    return best, bestset, nodes, margin, True
if __name__ == '__main__':
    af, ae = L.config_exact(); gen = L.Gen(ae)
    mu = np.array(json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))['final_mu'])
    D = L.Dist(gen)
    out = []
    for seed in (1, 2, 3):
        for eps in (1e-6, 0.02):
            rng = np.random.default_rng(seed)
            order = [int(i) for i in np.flatnonzero(mu > 1e-9)]
            rng.shuffle(order)
            t = time.time()
            best, bs, nodes, margin, complete = search(gen, D, mu, order, eps, 1 + 1e-7, time.time() + 240)
            rec = {'seed': seed, 'eps': eps, 'best_above_1': None if bs is None else [list(bs), best], 'nodes': nodes,
                   'min_dist_rejected_heavy': margin, 'complete': complete, 'time': round(time.time() - t, 1)}
            out.append(rec); print(json.dumps(rec), flush=True)
    json.dump({'runs': out, 'nsolve': D.nsolve, 'label': 'numerical'}, open(os.path.join(HERE, 'step12_random_order.json'), 'w'), indent=1)
