"""Survivor-driven completion of k projective Bob bases by one Bob POVM
(maximally entangled state, G = I).

* partial_covers: several good k-element covers by (realizable) projective
  masks -- the max-coverage one and further ones obtained with no-good cuts
  on the chosen set and on the survivor set -- with their survivor sets S.
* completion_test(S): one Bob POVM excludes every word of S iff G lies in the
  cone of the special lines and Alice planes eligible for every word of S
  (povm_check.Cone.feasible with E = intersection of eligibilities).
* largest_excludable(S): the largest subset of S excludable by one POVM
  (branch and bound with unit weights).
* cegar(k): exact decision (modulo SDP numerics and the numerically checked
  realizability of free projective bases) of "k projective bases + 1 POVM
  exclude all words": MILP over projective masks with lazily learned cores
  (word sets that no single POVM can exclude; each must meet the projective
  part).
"""
import time
import numpy as np

from common import *   # noqa


class Completion:
    def __init__(self, alice, realizable=True, G=None):
        self.C = Config(alice)
        self.nb = len(self.C.words)
        self.ALL = (1 << self.nb) - 1
        t = time.time()
        self.ms, self.free_stats = projective_masks(self.C, realizable=realizable)
        self.masks = maximal_masks(list(self.ms))
        self.mask_time = time.time() - t
        self.cone = PC.Cone(self.C, G)
        self.ng = len(self.cone.masks)
        # eligibility of each word: bitmask over generators
        self.elig = [0] * self.nb
        for g, m in enumerate(self.cone.masks):
            for w in bits(m):
                self.elig[w] |= 1 << g
        self.allE = (1 << self.ng) - 1

    # ---------------------------------------------------------------
    def E_of(self, S):
        E = self.allE
        for w in S:
            E &= self.elig[w]
            if not E:
                break
        return E

    def completion_test(self, S):
        if not S:
            return True
        E = self.E_of(S)
        if E == 0:
            return False
        return self.cone.feasible(E)

    def largest_excludable(self, S, node_limit=200_000):
        """Max |T|, T subset of S, with one POVM excluding T (B&B)."""
        mu = np.zeros(self.nb)
        for w in S:
            mu[w] = 1.0
        from cgx import max_weight_feasible_partial
        found, wbest, nodes, complete = max_weight_feasible_partial(self.C, mu, self.cone, 0.0, node_limit)
        return (int(round(wbest)) if found else 0), complete

    def closure(self, E):
        clo = self.ALL
        for g in range(self.ng):
            if (E >> g) & 1:
                clo &= self.cone.masks[g]
        return clo

    # ---------------------------------------------------------------
    def partial_covers(self, k, n=10, time_limit=60):
        """n distinct k-covers in decreasing coverage (no-good cuts on chosen
        mask sets).  Returns list of (covered, chosen_idx, survivors)."""
        out = []
        # diversity: each new cover must cover at least one survivor of every
        # previous cover, so all survivor sets are distinct (and none contains
        # an earlier one).
        from scipy.optimize import LinearConstraint
        from scipy.sparse import csr_matrix
        nm = len(self.masks)
        extra = []
        for _ in range(n):
            cov, ch = max_coverage(self.masks, self.nb, k, time_limit=time_limit, extra_cons=list(extra))
            if ch is None:
                break
            u = 0
            for j in ch:
                u |= self.masks[j]
            S = bits(self.ALL & ~u)
            out.append((cov, ch, S))
            if not S:
                break
            row = np.zeros(nm + self.nb)
            row[[nm + w for w in S]] = 1
            extra.append(LinearConstraint(csr_matrix(row[None, :]), 1, np.inf))
        return out

    # ---------------------------------------------------------------
    def minimize_core(self, S):
        """S is not POVM-excludable; return an inclusion-minimal subset that
        is still not excludable (deletion filter after a greedy prefix)."""
        # greedy prefix: smallest prefix that is infeasible
        order = sorted(S, key=lambda w: bin(self.elig[w]).count('1'))
        E = self.allE
        pref = []
        for w in order:
            pref.append(w)
            E &= self.elig[w]
            if E == 0 or not self.cone.feasible(E):
                break
        core = list(pref)
        i = 0
        while i < len(core):
            trial = core[:i] + core[i + 1:]
            if trial and not self.completion_test(trial):
                core = trial
            else:
                i += 1
        return core

    def cegar(self, k, max_iter=2000, time_limit=1800, milp_time=120, verbose=False, init_cores=None):
        """Exact search for k projective masks whose survivors are excludable by
        one POVM.  Returns dict with status 'found' (with the cover) or
        'infeasible' (no such cover) or 'limit'."""
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy.sparse import hstack, eye, csr_matrix, lil_matrix
        t0 = time.time()
        nb, masks = self.nb, self.masks
        n = len(masks)
        A = incidence_matrix(masks, nb)
        # words not excludable by any single POVM must be covered projectively
        single_bad = [w for w in range(nb) if not self.completion_test([w])]
        cores = [[w] for w in single_bad]
        if init_cores:
            cores += [list(c) for c in init_cores]
        it = 0
        status = 'limit'
        sol = None
        while it < max_iter and time.time() - t0 < time_limit:
            it += 1
            cons = [LinearConstraint(hstack([-A, eye(nb)]).tocsr(), -np.inf, 0),
                    LinearConstraint(csr_matrix(np.concatenate([np.ones(n), np.zeros(nb)])[None, :]), 0, k)]
            if cores:
                Cm = lil_matrix((len(cores), n + nb))
                for r, core in enumerate(cores):
                    for w in core:
                        Cm[r, n + w] = 1
                cons.append(LinearConstraint(Cm.tocsr(), 1, np.inf))
            c = np.concatenate([np.zeros(n), -1e-3 * np.ones(nb)])   # mild preference for coverage
            res = milp(c=c, constraints=cons, integrality=np.concatenate([np.ones(n), np.zeros(nb)]),
                       bounds=Bounds(0, 1), options={'time_limit': milp_time, 'presolve': True})
            if res.status == 2:
                status = 'infeasible'
                break
            if res.x is None:
                status = 'milp-fail-status-%d' % res.status
                break
            ch = [j for j in range(n) if res.x[j] > 0.5]
            u = 0
            for j in ch:
                u |= masks[j]
            S = bits(self.ALL & ~u)
            if self.completion_test(S):
                status = 'found'
                sol = {'chosen': ch, 'survivors': S, 'E': self.E_of(S)}
                break
            # learn several cores from S
            new = 0
            Srem = list(S)
            for _ in range(4):
                if not Srem or self.completion_test(Srem):
                    break
                core = self.minimize_core(Srem)
                cores.append(core)
                new += 1
                Srem = [w for w in Srem if w not in core]
            if verbose and it % 10 == 0:
                print('  cegar it %d cores %d |S| %d last core %s %.0fs' % (it, len(cores), len(S),
                      len(cores[-1]), time.time() - t0), flush=True)
        core_sizes = {}
        for c_ in cores:
            core_sizes[len(c_)] = core_sizes.get(len(c_), 0) + 1
        return {'status': status, 'iters': it, 'ncores': len(cores), 'core_sizes': core_sizes,
                'single_bad': len(single_bad), 'time': time.time() - t0, 'solution': sol,
                'cores': cores}
