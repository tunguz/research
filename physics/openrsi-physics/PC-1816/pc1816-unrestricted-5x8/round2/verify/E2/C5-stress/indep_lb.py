#!/usr/bin/env python3
"""Independent re-check (C5 stress) of the Farley/dual lower bounds stored by
track E2 in reexam*.jsonl (field best_mu_clarabel).

For each record: mu >= 0 on words of the 7-basis E57 configuration (G = I).
Claim to test: max_T mu(T) over POVM-excludable word sets T is <= 1, so the
fractional cover is >= sum(mu).

Own implementation (shares no oracle code with the track):
 * generators of C(T) built from scratch: every special line perp(a,b) over
   all pairs of non-parallel Alice rays that is orthogonal to some ray of
   every word of T (loose tolerance 1e-6: extra incidences only enlarge the
   cone, the conservative direction), plus PSD(a^perp) for every ray a lying
   in every word of T (same-ray tolerance loose as well);
 * infeasibility is accepted ONLY with a dual certificate: Hermitian H with
   v^dag H v >= 0 on the lines, U^dag H U >= 0 on the planes, tr H < 0.
   H is found by an SDP (cvxpy/Clarabel), then shifted H' = H + e I with
   e = max violation, and tr H' < -1e-9 is required (checked with numpy
   eigenvalues, independent of solver status);
 * every set without such a certificate is treated as feasible (the safe
   direction for a lower bound);
 * decision search: is there a non-certified T inside supp(mu) with
   mu(T) > 1 + 1e-7 ?  (DFS with weight pruning; a superset of a certified
   infeasible set is infeasible since its generator set is a subset.)
Numerical (floating point), but the certificate check does not trust any
solver status.  Usage: indep_lb.py OUT.json FILE.jsonl [FILE2.jsonl ...]
"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.dont_write_bytecode = True

INC_TOL = 1e-6      # |<a, v>| below this counts as orthogonal (loose = conservative)
SAME_TOL = 1e-6     # | |<a,b>| - 1 | below this counts as the same ray


def unit(v):
    v = np.asarray(v, complex)
    return v / np.linalg.norm(v)


def cross_perp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-9 else c / n


class Inst:
    def __init__(self, alice):
        self.alice = [[unit(v) for v in B] for B in alice]
        self.m = len(self.alice)
        for B in self.alice:
            G = np.array(B).conj() @ np.array(B).T
            assert np.allclose(G, np.eye(3), atol=1e-9), 'basis not orthonormal'
        rays = [v for B in self.alice for v in B]
        # distinct rays
        self.dr = []
        for a in rays:
            if not any(abs(abs(np.vdot(a, b)) - 1) < SAME_TOL for b in self.dr):
                self.dr.append(a)
        # ray id of each slot (x, o)
        self.rid = [[next(i for i, b in enumerate(self.dr) if abs(abs(np.vdot(a, b)) - 1) < SAME_TOL)
                     for a in B] for B in self.alice]
        # special lines: perp of every pair of non-parallel distinct rays, deduped
        L = []
        for a, b in itertools.combinations(self.dr, 2):
            p = cross_perp(a, b)
            if p is None:
                continue
            if not any(abs(abs(np.vdot(p, q)) - 1) < 1e-9 for q in L):
                L.append(p)
        self.lines = L
        # incidence: line l orthogonal to distinct ray r
        self.orth = np.array([[abs(np.vdot(r, l)) < INC_TOL for r in self.dr] for l in L])
        # plane bases
        self.planes = []
        for a in self.dr:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(U.conj().T @ a, 0, atol=1e-12)
            self.planes.append(U)
        self.cache = {}
        self.ncalls = 0
        self.ncert = 0

    def word_rays(self, w):
        return {self.rid[x][w[x]] for x in range(self.m)}

    def word_gens(self, w):
        rs = self.word_rays(w)
        lm = 0
        for li in range(len(self.lines)):
            if any(self.orth[li, r] for r in rs):
                lm |= 1 << li
        pm = 0
        for r in rs:
            pm |= 1 << r
        return lm, pm

    def certify_infeasible(self, lm, pm):
        """True iff a verified dual certificate shows I not in cone(gens)."""
        key = (lm, pm)
        if key in self.cache:
            return self.cache[key]
        import cvxpy as cp
        Ls = [i for i in range(len(self.lines)) if (lm >> i) & 1]
        Ps = [i for i in range(len(self.dr)) if (pm >> i) & 1]
        self.ncalls += 1
        if not Ls and not Ps:
            self.cache[key] = True     # empty cone: I not in it (trivially; H = -I works)
            self.ncert += 1
            return True
        ok = False
        # several attempts (solver robustness only; every certificate is
        # re-verified below independently of the solver and its status)
        attempts = [('box', 'CLARABEL'), ('box', 'SCS'), ('fro', 'CLARABEL'), ('fro', 'SCS')]
        self.fallbacks = getattr(self, 'fallbacks', 0)
        for na, (norm, solver) in enumerate(attempts):
            H = cp.Variable((3, 3), hermitian=True)
            cons = []
            for i in Ls:
                v = self.lines[i]
                cons.append(cp.real(cp.trace(H @ np.outer(v, v.conj()))) >= 0)
            for i in Ps:
                U = self.planes[i]
                cons.append(U.conj().T @ H @ U >> 0)
            if norm == 'box':
                cons += [H + np.eye(3) >> 0, np.eye(3) - H >> 0]
            else:
                cons += [cp.norm(cp.hstack([cp.real(cp.vec(H)), cp.imag(cp.vec(H))]), 2) <= 1]
            prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
            try:
                if solver == 'SCS':
                    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=100000)
                else:
                    prob.solve(solver=cp.CLARABEL)
                Hv = H.value
            except Exception:
                Hv = None
            if Hv is None:
                continue
            Hv = (Hv + Hv.conj().T) / 2
            viol = 0.0
            for i in Ls:
                v = self.lines[i]
                viol = max(viol, -float(np.real(v.conj() @ Hv @ v)))
            for i in Ps:
                U = self.planes[i]
                viol = max(viol, -float(np.linalg.eigvalsh(U.conj().T @ Hv @ U).min()))
            e = max(viol, 0.0) + 1e-12
            tr = float(np.real(np.trace(Hv))) + 3 * e
            if tr < -1e-9:
                ok = True
                if na > 0:
                    self.fallbacks += 1
                break
            # a clean optimum near 0 means feasible (or boundary): stop retrying
            if prob.status == 'optimal' and prob.value is not None and prob.value > -1e-7:
                break
        self.cache[key] = ok
        if ok:
            self.ncert += 1
        return ok


def check_record(rec, lib='e57'):
    import library_sweep as LS
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in rec['idx']]
    I = Inst(alice)
    words = list(itertools.product(*[range(3) for _ in range(I.m)]))
    mu = {int(w): float(v) for w, v in rec['best_mu_clarabel']['mu'] if v > 1e-12}
    supp = sorted(mu, key=lambda w: -mu[w])
    gens = {w: I.word_gens(words[w]) for w in supp}
    tol = 1e-7
    found = [None]
    nodes = [0]
    # singletons: record which singletons are certified infeasible (info only)
    single_inf = [w for w in supp if I.certify_infeasible(*gens[w])]

    def dfs(pos, T, wT, lm, pm):
        nodes[0] += 1
        for q in range(pos, len(supp)):
            w = supp[q]
            lm2 = lm & gens[w][0]
            pm2 = pm & gens[w][1]
            wT2 = wT + mu[w]
            # bound: remaining words that could still be added
            rest = sum(mu[u] for u in supp[q + 1:] if (lm2 & gens[u][0]) or (pm2 & gens[u][1]))
            if I.certify_infeasible(lm2, pm2):
                continue
            if wT2 > 1 + tol:
                found[0] = (T + [w], wT2)
                return True
            if wT2 + rest > 1 + tol:
                if dfs(q + 1, T + [w], wT2, lm2, pm2):
                    return True
        return False

    allL = (1 << len(I.lines)) - 1
    allP = (1 << len(I.dr)) - 1
    t = time.time()
    viol = dfs(0, [], 0.0, allL, allP)
    out = {'idx': rec['idx'], 'k': len(supp), 'sum_mu': sum(mu.values()),
           'n_lines': len(I.lines), 'n_distinct_rays': len(I.dr),
           'heavy_uncertified_set': found[0], 'U_le_1_certified': not viol,
           'lb_independent': (sum(mu.values()) / (1 + tol)) if not viol else None,
           'track_lb': rec['converged_run']['lb'], 'track_lb_scs': rec['scs_check']['lb_scs'],
           'sdp_calls': I.ncalls, 'certified_infeasible': I.ncert, 'dfs_nodes': nodes[0],
           'certified_via_fallback_solver': getattr(I, 'fallbacks', 0),
           'singletons_certified_infeasible': len(single_inf), 'time': time.time() - t}
    return out


def main():
    outp = sys.argv[1]
    recs = []
    for fn in sys.argv[2:]:
        for line in open(fn):
            recs.append(json.loads(line))
    res = []
    if os.path.exists(outp):
        res = json.load(open(outp))
    done = {tuple(r['idx']) for r in res}
    for rec in recs:
        if tuple(rec['idx']) in done:
            continue
        r = check_record(rec)
        res.append(r)
        json.dump(res, open(outp, 'w'), indent=1)
        print(r['idx'], 'k', r['k'], 'sum_mu %.4f' % r['sum_mu'], 'U<=1 cert', r['U_le_1_certified'],
              'lb_ind', r['lb_independent'], 'track', r['track_lb'], 'calls', r['sdp_calls'],
              'cert', r['certified_infeasible'], 'single_inf', r['singletons_certified_infeasible'],
              'heavy', r['heavy_uncertified_set'], '%.1fs' % r['time'], flush=True)


if __name__ == '__main__':
    main()
