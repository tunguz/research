"""Verifier F2-4: independent Farley check of the stored LP duals mu at the fixed
states: max mu(T) over word sets T feasible at G (T inside supp(mu)), by an
independent depth-first branch and bound with the independent oracle."""
import json, sys, time
import numpy as np
from indep import Model, hm, bb_max

U = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/'
if __name__ == '__main__':
    out = sys.argv[1]
    tags = sys.argv[2].split(',')
    M = Model()
    res = {}
    for t in tags:
        d = json.load(open(U + 'fixed_%s.json' % t))
        G = hm(d['G_hvec'])
        mu = np.zeros(M.nw)
        for k, v in d['mu'].items():
            mu[int(k)] = v
        sup = [int(k) for k, v in d['mu'].items() if v > 1e-9]
        t0 = time.time()
        M.cache = {}
        best, bs, nodes, comp = bb_max(M, G, mu, sup, node_cap=3 * 10 ** 6)
        res[t] = {'claimed_lp': d.get('lp'), 'sum_mu': float(mu.sum()), 'support': len(sup),
                  'max_mu_T': best, 'argmax_T': [int(w) for w in bs], 'nodes': nodes, 'complete': comp,
                  'farley_lb': float(mu.sum() / max(1.0, best)) if comp else None,
                  'time_s': time.time() - t0, 'G_hvec': d['G_hvec']}
        json.dump(res, open(out, 'w'), indent=1)
        print(t, res[t]['sum_mu'], res[t]['max_mu_T'], res[t]['farley_lb'], nodes, comp, round(time.time() - t0, 1), flush=True)
