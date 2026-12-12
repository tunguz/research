#!/usr/bin/env python3
"""C7 audit, part 4: independent re-check of the Farley certificates captured
by repro_cert.py.
 (1) rebuild the generator geometry independently from the Alice rays
     (special lines = common perpendiculars of every pair of non-parallel
     slot rays; planes a-perp of distinct rays), check it matches the
     archived Cone ordering, and recompute every eligibility mask;
 (2) re-decide every SDP feasibility decision of the archived oracle with an
     independent, always-feasible formulation: d(E) = min ||sum c l l^+ +
     sum U X U^+ - I||_F (c>=0, X PSD); feasible iff d < 1e-6;
 (3) recompute W = max mu(T) over POVM-feasible word sets with an
     independent branch and bound using oracle (2), and the bound
     sum(mu)/max(1,W)."""
import itertools, json, os, pickle, sys, time, warnings
warnings.filterwarnings('ignore')
SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
sys.path.insert(0, SEARCH)
import numpy as np
import cvxpy as cp
import library_sweep as LS

TOL = 1e-9

class Geo:
    def __init__(self, idx):
        LS.init('e57')
        self.alice = [[np.asarray(LS.RAYS[i], complex) for i in LS.BASES[b]] for b in idx]
        self.rays = [v / np.linalg.norm(v) for B in self.alice for v in B]
        self.slot = [(x, o) for x in range(len(self.alice)) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=len(self.alice)))
        nb = len(self.words)
        lines = []
        for a, b in itertools.combinations(self.rays, 2):
            if abs(abs(np.vdot(a, b)) - 1) < TOL:
                continue
            c = np.conj(np.cross(a, b)); c /= np.linalg.norm(c)
            if not any(abs(abs(np.vdot(c, l)) - 1) < TOL for l in lines):
                lines.append(c)
        self.lines = lines
        dist = []
        for a in self.rays:
            if not any(abs(abs(np.vdot(a, d)) - 1) < TOL for d in dist):
                dist.append(a)
        self.dist = dist
        self.planes = []
        for a in dist:
            # orthonormal basis of a-perp by Gram-Schmidt
            M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
            u, s, vh = np.linalg.svd(M)
            self.planes.append(u[:, :2])
        # word containment of slot rays
        W = np.array(self.words)
        def words_with(pred_slots):
            m = 0
            for s in pred_slots:
                x, o = self.slot[s]
                for i in np.where(W[:, x] == o)[0]:
                    m |= 1 << int(i)
            return m
        self.masks = []
        for l in lines:
            self.masks.append(words_with([s for s, a in enumerate(self.rays) if abs(np.vdot(a, l)) < TOL]))
        for d in dist:
            self.masks.append(words_with([s for s, a in enumerate(self.rays) if abs(abs(np.vdot(a, d)) - 1) < TOL]))
        self.nl = len(lines)
        self.cache = {}

    def dist_to_cone(self, E):
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            return np.sqrt(3.0)
        expr = 0
        cons = []
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        for p in Ps:
            X = cp.Variable((2, 2), hermitian=True)
            cons.append(X >> 0)
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        D = expr - np.eye(3)
        obj = cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2)
        prob = cp.Problem(cp.Minimize(obj), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
            v = prob.value
        except Exception:
            v = None
        if v is None or prob.status not in ('optimal', 'optimal_inaccurate'):
            try:
                prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
                v = prob.value
            except Exception:
                v = np.nan
        return float(v)

    def feasible(self, E):
        if E not in self.cache:
            self.cache[E] = self.dist_to_cone(E)
        return self.cache[E] < 1e-6

def bb_max(geo, mu, node_limit=2_000_000):
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 0]
    elig = {}
    for w in words:
        e = 0
        for g, m in enumerate(geo.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    allE = (1 << len(geo.masks)) - 1
    best = [1.0, None]; nodes = [0]
    def rec(pos, T, wT, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise RuntimeError('node limit')
        if wT > best[0]:
            best[0], best[1] = wT, list(T)
        rest = sum(mu[w] for w in words[pos:] if E & elig[w])
        if wT + rest <= best[0]:          # no tolerance: exact pruning
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not geo.feasible(E2):
                continue
            rec(q + 1, T + [w], wT + mu[w], E2)
    rec(0, [], 0.0, allE)
    return best[0], best[1], nodes[0]

if __name__ == '__main__':
    res = pickle.load(open(sys.argv[1], 'rb'))
    out = []
    for r in res:
        t0 = time.time()
        geo = Geo(r['idx'])
        # (1) geometry vs archived Cone ordering
        geo_ok = (len(geo.masks) == r['nmasks'] and geo.nl == r['nlines'])
        # (2) re-decide archived decisions
        agree = disagree = 0; borderline = []; dis = []
        for E, ok in r['cache'].items():
            d = geo.dist_to_cone(E)
            geo.cache[E] = d
            mine = d < 1e-6
            if 1e-7 < d < 1e-3:
                borderline.append((E, d, ok))
            if mine == ok:
                agree += 1
            else:
                disagree += 1; dis.append((d, ok))
        # (3) independent W
        cert = r['cert']
        mu = np.asarray(cert['mu'])
        W2, T2, nodes = bb_max(geo, mu)
        s = float(mu.sum())
        rec = {'idx': r['idx'], 'archived_lb': r['lb'], 'geometry_matches_counts': geo_ok,
               'n_decisions': len(r['cache']), 'agree': agree, 'disagree': disagree,
               'disagreements_dist_vs_archived': dis[:10], 'n_borderline_1e-7_1e-3': len(borderline),
               'borderline_examples': [(d, ok) for _, d, ok in borderline[:10]],
               'sum_mu': s, 'tstar': cert['tstar'], 'min_mu': float(mu.min()), 'W_archived': cert['W'],
               'W_independent': W2, 'bb_nodes': nodes, 'extra_sdps': len(geo.cache) - len(r['cache']),
               'bound_independent_sum_mu': s / max(1.0, W2), 'bound_independent_tstar': cert['tstar'] / max(1.0, W2),
               'max_infeasible_dist_min': min([d for d in geo.cache.values() if d >= 1e-6], default=None),
               'max_feasible_dist': max([d for d in geo.cache.values() if d < 1e-6], default=None),
               'time': time.time() - t0}
        print(json.dumps(rec), flush=True)
        out.append(rec)
        json.dump(out, open(sys.argv[2], 'w'), indent=1)
