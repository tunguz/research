#!/usr/bin/env python3
"""Independent re-pricing of track E2's stored Farley weights (claim C6).

For each record of a lb7-style JSONL file (default: E2's results/lb7_pass1.jsonl)
take the stored weight vector mu (best_mu['mu'], word indices over
itertools.product(range(3), repeat=7)) and recompute, with code written here,

    M = max { mu(T) : T a word set excludable by ONE Bob POVM at G = I }.

Farley: for ANY nonnegative mu, the fractional cover number (hence the number
of Bob settings) is >= sum(mu) / M.  So the claimed bound > 6 holds iff
M < sum(mu)/6 (or M <= 1 and sum(mu) > 6).

Own construction (only the E57 library rays/bases are taken from
search/library_sweep.py):
  * generators: every common perpendicular conj(a x b) of two non-parallel
    Alice rays (any settings, same-setting pairs included), deduplicated, with
    hit mask = all words containing a ray orthogonal to it; and every plane
    a^perp of a distinct Alice ray a, hit mask = all words containing a (in any
    setting that contains a).
  * T feasible iff I in cone{generators hitting every word of T}.
  * Oracle = DUAL separation (not E2's primal distance SOCP):
        min tr H  s.t.  v^dag H v >= 0 (lines),  U^dag H U >= 0 (planes),
                        |coords of H| <= 1,
    solved by Clarabel; a set is declared INFEASIBLE only if the returned H,
    shifted by delta*I to satisfy every constraint exactly (delta = worst
    violation, eigenvalues by numpy), still has tr < -MARGIN.  Every other
    outcome (solver failure, tiny margin) counts as FEASIBLE: the oracle errs
    on the feasible side, so M is over-estimated, never under-estimated.
  * exact best-first branch and bound over subsets of supp(mu) with a
    feasibility-filtered bound; node budget, open bound reported if exceeded.
Numerical (floating point), but each infeasibility verdict carries a checked
separator.
Usage: indep_farley.py IN.jsonl OUT.jsonl [--budget N] [--only i,j,...]
"""
import argparse
import heapq
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import clarabel
from scipy import sparse

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))

MARGIN = 1e-7
ORTH = 1e-8


def e57_alice(idx):
    import library_sweep as LS
    LS.init('e57')
    return [[np.asarray(LS.RAYS[i], complex) for i in LS.BASES[b]] for b in idx]


# ---- Hermitian coordinates: H = sum h_j E_j
def _basis():
    E = []
    for k in range(3):
        M = np.zeros((3, 3), complex); M[k, k] = 1; E.append(M)
    for k, l in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[k, l] = 1; M[l, k] = 1; E.append(M)
        M = np.zeros((3, 3), complex); M[k, l] = -1j; M[l, k] = 1j; E.append(M)
    return E


EB = _basis()


def hmat(h):
    return sum(c * E for c, E in zip(h, EB))


class Instance:
    def __init__(self, alice):
        self.alice = [[a / np.linalg.norm(a) for a in B] for B in alice]
        m = len(alice)
        self.m = m
        self.words = list(itertools.product(range(3), repeat=m))
        nw = len(self.words)
        slots = [(x, o) for x in range(m) for o in range(3)]
        rays = [self.alice[x][o] for x, o in slots]
        # words with w_x = o
        fix = {}
        for i, w in enumerate(self.words):
            for x in range(m):
                fix[(x, w[x])] = fix.get((x, w[x]), 0) | (1 << i)
        # lines
        lines = []
        for s1, s2 in itertools.combinations(range(len(rays)), 2):
            a, b = rays[s1], rays[s2]
            c = np.conj(np.cross(a, b))
            n = np.linalg.norm(c)
            if n < 1e-9:
                continue
            c = c / n
            if any(abs(abs(np.vdot(c, d)) - 1) < 1e-9 for d in lines):
                continue
            lines.append(c)
        lmask = []
        for v in lines:
            h = 0
            for s, a in enumerate(rays):
                if abs(np.vdot(a, v)) < ORTH:
                    h |= fix[slots[s]]
            lmask.append(h)
        # planes of distinct rays
        dist = []
        for a in rays:
            if not any(abs(abs(np.vdot(a, d)) - 1) < 1e-9 for d in dist):
                dist.append(a)
        pmask, pU = [], []
        for d in dist:
            h = 0
            for s, a in enumerate(rays):
                if abs(abs(np.vdot(a, d)) - 1) < 1e-9:
                    h |= fix[slots[s]]
            pmask.append(h)
            # orthonormal basis of d^perp
            _, _, vh = np.linalg.svd(d.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(U.conj().T @ d, 0, atol=1e-12)
            pU.append(U)
        self.lines, self.planes = lines, pU
        self.nl = len(lines)
        self.masks = lmask + pmask
        self.ng = len(self.masks)
        self.elig = [0] * nw
        for g, mk in enumerate(self.masks):
            x = mk
            while x:
                low = x & -x
                self.elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        # constraint rows
        self.Lrow = [np.array([np.real(v.conj() @ E @ v) for E in EB]) for v in lines]
        self.Prow = []
        for U in pU:
            L = np.zeros((4, 9))
            for j, E in enumerate(EB):
                C = U.conj().T @ E @ U
                p, q, z = C[0, 0].real, C[1, 1].real, C[0, 1]
                L[:, j] = [p + q, p - q, 2 * z.real, 2 * z.imag]
            self.Prow.append(L)
        s = clarabel.DefaultSettings()
        s.verbose = False
        self.settings = s
        self.cache = {}
        self.stats = {'calls': 0, 'infeasible_certified': 0, 'feasible': 0, 'solver_odd': 0,
                      'small_margin_feasible': 0}

    def feasible(self, E):
        r = self.cache.get(E)
        if r is not None:
            return r
        self.stats['calls'] += 1
        gs = [g for g in range(self.ng) if (E >> g) & 1]
        if not gs:
            self.cache[E] = False
            return False
        Ls = [g for g in gs if g < self.nl]
        Ps = [g - self.nl for g in gs if g >= self.nl]
        blocks = [sparse.eye(9), -sparse.eye(9)]
        b = [np.ones(18)]
        cones = [clarabel.NonnegativeConeT(18 + len(Ls))]
        if Ls:
            blocks.append(sparse.csr_matrix(-np.array([self.Lrow[g] for g in Ls])))
            b.append(np.zeros(len(Ls)))
        for p in Ps:
            blocks.append(sparse.csr_matrix(-self.Prow[p]))
            b.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        A = sparse.vstack(blocks).tocsc()
        bb = np.concatenate(b)
        c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], float)
        try:
            sol = clarabel.DefaultSolver(sparse.csc_matrix((9, 9)), c, A, bb, cones, self.settings).solve()
            h = np.array(sol.x)
            st = str(sol.status)
        except Exception:
            h, st = None, 'exception'
        ok = True
        if h is not None and h.shape == (9,) and np.all(np.isfinite(h)):
            H = hmat(h)
            H = (H + H.conj().T) / 2
            worst = 0.0
            for g in Ls:
                v = self.lines[g]
                worst = min(worst, float(np.real(v.conj() @ H @ v)))
            for p in Ps:
                U = self.planes[p]
                worst = min(worst, float(np.linalg.eigvalsh(U.conj().T @ H @ U)[0]))
            tr = float(np.real(np.trace(H))) + 3 * max(0.0, -worst)
            if tr < -MARGIN:
                ok = False
            elif tr < 0:
                self.stats['small_margin_feasible'] += 1
        if st not in ('Solved', 'AlmostSolved'):
            self.stats['solver_odd'] += 1
        self.stats['infeasible_certified' if not ok else 'feasible'] += 1
        self.cache[E] = ok
        return ok


def max_weight(inst, mu, budget):
    """Best-first B&B: returns (best, upper, exact, nodes, bestT)."""
    words = sorted([w for w in mu if mu[w] > 0], key=lambda w: -mu[w])
    allE = (1 << inst.ng) - 1
    best, bestT = 0.0, ()
    # single words: feasible iff I in sum of the planes of its rays (+ lines hitting it)
    heap = [(-sum(mu[w] for w in words), 0, (), allE)]
    nodes = 0
    cnt = itertools.count()
    while heap:
        negb, _, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, best, True, nodes, bestT
        nodes += 1
        if nodes > budget:
            return best, max(best, b), False, nodes, bestT
        last = words.index(T[-1]) if T else -1
        # candidates after last that stay feasible
        cand = []
        for q in range(last + 1, len(words)):
            w = words[q]
            E2 = E & inst.elig[w]
            if E2 == 0:
                continue
            if inst.feasible(E2):
                cand.append((q, w, E2))
        wT = sum(mu[w] for w in T)
        for i, (q, w, E2) in enumerate(cand):
            T2 = T + (w,)
            wT2 = wT + mu[w]
            if wT2 > best:
                best, bestT = wT2, T2
            rest = sum(mu[w3] for (q3, w3, E3) in cand[i + 1:] if E2 & inst.elig[w3])
            if wT2 + rest > best + 1e-12:
                heapq.heappush(heap, (-(wT2 + rest), next(cnt), T2, E2))
    return best, best, True, nodes, bestT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('inp')
    ap.add_argument('out')
    ap.add_argument('--budget', type=int, default=200000)
    ap.add_argument('--only', default='')
    args = ap.parse_args()
    recs = [json.loads(l) for l in open(args.inp)]
    # fragile (lowest) bounds first, but the two pass-1 failures (lb < 6) last
    recs.sort(key=lambda r: (r.get('lb', 0) < 6, r.get('lb', 0)))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            done.add(tuple(json.loads(l)['idx']))
    only = set()
    if args.only:
        only = {tuple(int(t) for t in s.split('-')) for s in args.only.split(',')}
    with open(args.out, 'a') as f:
        for r in recs:
            idx = tuple(r['idx'])
            if idx in done or (only and idx not in only):
                continue
            bm = r.get('best_mu')
            if not bm:
                continue
            t0 = time.time()
            inst = Instance(e57_alice(idx))
            mu = {int(w): float(x) for w, x in bm['mu']}
            assert min(mu.values()) >= 0
            S = sum(mu.values())
            best, up, exact, nodes, bestT = max_weight(inst, mu, args.budget)
            lb = S / max(1.0, up)
            out = {'idx': list(idx), 'claimed_lb': r['lb'], 'claimed_U_up': bm['U_up'], 'claimed_sum_mu': bm['sum_mu'],
                   'sum_mu': S, 'supp': len(mu), 'n_lines': inst.nl, 'n_generators': inst.ng,
                   'claimed_n_lines': r.get('n_lines'), 'claimed_n_generators': r.get('n_generators'),
                   'M_best': best, 'M_upper': up, 'exact': exact, 'nodes': nodes,
                   'best_T': list(bestT), 'indep_lb': lb, 'above6': lb > 6 + 1e-9,
                   'U_up_consistent': up <= bm['U_up'] + 1e-9,
                   'oracle': inst.stats, 'time': round(time.time() - t0, 2)}
            f.write(json.dumps(out) + '\n'); f.flush()
            print(idx, 'claimed %.5f' % r['lb'], 'indep %.5f' % lb, 'M %.5f/%.5f claimedU %.5f' % (best, up, bm['U_up']),
                  'exact' if exact else 'BUDGET', 'gens %d/%s' % (inst.ng, r.get('n_generators')), inst.stats,
                  '%.1fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
