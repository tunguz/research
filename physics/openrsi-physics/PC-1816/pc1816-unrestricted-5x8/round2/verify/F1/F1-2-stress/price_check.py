#!/usr/bin/env python3
"""Re-run the track's exact pricing (cg_point.price, best-first B&B over closed
generator sets) on the final dual mu of a CG record, but with the cone
feasibility oracle replaced by (a) the independent dual-separator test
(indep.dual_sep, 'feasible' iff no separator with cert < -tau) and (b) the
kit's FastCone at a looser tolerance.  If no feasible set has mu-weight > 1,
the restricted LP value is the fractional cover (numerically).
Usage: price_check.py result.jsonl label oracle(indep|kit) tau budget"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
sys.path.insert(0, L)
import fl_common as FL  # noqa: E402
import cg_point as CGP  # noqa: E402
from indep import dual_sep, hv, plane_basis  # noqa: E402


class IndepCone:
    def __init__(self, S, G, tau):
        self.S, self.G, self.tau = S, G, tau
        self.cache = {}
        self.nsdp = 0
        self.Lrows = [hv(np.outer(v, v.conj()) / np.vdot(v, v).real) for v in S.lines]
        self.Pblk = []
        for a in S.plane_rays:
            U = plane_basis(np.asarray(a) / np.linalg.norm(a))
            u1, u2 = U[:, 0], U[:, 1]
            A = np.outer(u2, u1.conj())
            self.Pblk.append((U, np.array([hv(np.outer(u1, u1.conj())), hv(np.outer(u2, u2.conj())),
                                           hv((A + A.conj().T) / 2), hv((A - A.conj().T) / 2j)])))

    def feasible(self, E):
        r = self.cache.get(E)
        if r is not None:
            return r
        S = self.S
        gl = [g for g in range(S.ng) if (E >> g) & 1]
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        Lr = np.array([self.Lrows[g] for g in gl if g < S.nl]) if any(g < S.nl for g in gl) else np.zeros((0, 9))
        Pb = [self.Pblk[g - S.nl] for g in gl if g >= S.nl]
        st, val, cert, delta, z = dual_sep(Lr, Pb, self.G)
        self.nsdp += 1
        ok = not (cert < -self.tau)
        self.cache[E] = ok
        return ok


def main():
    fn, lab, oracle, tau, budget = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), int(sys.argv[5])
    S = FL.Setup()
    rec = [json.loads(l) for l in open(fn) if json.loads(l)['label'] == lab][-1]
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = G / np.trace(G).real
    mu = np.zeros(FL.NW)
    for w, m in rec['mu_support']:
        mu[int(w)] = m
    if oracle == 'indep':
        fc = IndepCone(S, G, tau)
    else:
        fc = FL.FastCone(S, 3 * G, tol=tau)
    t0 = time.time()
    best, found, U, nodes, exact = CGP.price(S, mu, fc, budget, want=10 ** 6, thr=1.0)
    res = {'label': lab, 'oracle': oracle, 'tau': tau, 'sum_mu': float(mu.sum()), 'lp_final': rec.get('lp_final'),
           'price_best': float(best), 'U': float(U), 'nodes': nodes, 'exact': bool(exact), 'n_found_above_1': len(found),
           'top_found': sorted(found.values(), reverse=True)[:10], 'nsdp': fc.nsdp, 'time': round(time.time() - t0, 1)}
    print(res, flush=True)
    json.dump(res, open(os.path.join(HERE, 'price_check_%s_%s_%g.json' % (lab, oracle, tau)), 'w'), indent=1)


if __name__ == '__main__':
    main()
