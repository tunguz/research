#!/usr/bin/env python3
"""C8 stress test helpers (adversarial verification of track C3 claim C8).

Imports the track's modules read-only (run with `python -B` so no bytecode is
written next to them) and writes nothing outside this folder.

Main pieces
  * cg_subset_mu: copy of families/cg_subset.cg_subset that also returns the
    final dual vector mu and the generated columns.
  * Gens: an INDEPENDENT construction of the exclusion generators (special
    lines = common perpendiculars of pairs of distinct Alice rays, planes
    a^perp), with its own tolerance, cross-checked against povm_check.Cone.
  * margin(E): max-margin separation SDP
        max s  s.t.  Tr(Z G) <= -s,  l* Z l >= 0 (eligible lines),
                     U* Z U >= 0 (eligible planes),  ||Z||_F <= 1.
    s > 0 certifies G not in cone(E) (checked again after the shift
    Z -> Z + delta*I with delta = s / (2 Tr G), which turns the floating-point
    constraints into strict inequalities).  s ~ 0 means G is in (the closure
    of) the cone.  This is a different SDP from the track's feasibility SDP.
  * verify_dual: DFS over word sets T inside supp(mu); every T with
    mu(T) > 1 + eps must be certified infeasible by margin(); supersets of a
    certified-infeasible set are skipped (monotonicity).  If no violation is
    found, sum(mu) is a lower bound on the fractional cover at G (Farley
    style, with U = 1), independent of the track's pricing code.
"""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

FAM = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'povm', 'families'))
SEARCH = os.path.abspath(os.path.join(FAM, '..', '..', '..', 'search'))
sys.path.insert(0, FAM)
sys.path.insert(0, SEARCH)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.dirname(os.path.abspath(__file__))


def load_cfg(name, cfgfile=os.path.join(FAM, 'data', 'cfg_queue1.json')):
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    return FC.distinct_bases(RE.to_alice(cfgs[name]['alice']))


def load_res(name, resfile=os.path.join(FAM, 'data', 'res_queue1.jsonl')):
    for line in open(resfile):
        r = json.loads(line)
        if r['name'] == name:
            return r
    return None


def wpoint_G(r):
    G = np.array([[complex(*z) for z in row] for row in r['W_G']])
    return 3 * G / np.trace(G).real


# ------------------------------------------------------------------ track CG copy
def lp_dual_subset(cols, S):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    idx = {w: i for i, w in enumerate(S)}
    cols = [c for c in cols if any((c >> w) & 1 for w in S)]
    A = lil_matrix((len(S), len(cols)))
    for j, c in enumerate(cols):
        for w in S:
            if (c >> w) & 1:
                A[idx[w], j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(len(S)), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu


def cg_subset_mu(al, G, S, node_limit=2_000_000, max_iter=300):
    import povm_check as PC
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, G)
    cols = [1 << w for w in S]
    for it in range(max_iter):
        val, muS = lp_dual_subset(cols, S)
        mu = np.zeros(nb)
        for i, w in enumerate(S):
            mu[w] = muS[i]
        found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0, node_limit=node_limit)
        if found is None:
            return val, True, it, mu, cols
        T, E = found
        cols.append(RE.closure_of(cone, nb, E))
    return val, False, max_iter, mu, cols


def subset_rule(C, size, seed):
    """Exactly the subset rule of families/subset_lb.py (random mode)."""
    import povm_check as PC
    nb = len(C.words)
    cone0 = PC.Cone(C, None)
    exc0 = RE.word_excludable(C, cone0)
    crit = [w for w in range(nb) if not (exc0 >> w) & 1]
    rng = np.random.default_rng(seed)
    others = [w for w in range(nb) if w not in crit]
    S = sorted(set(crit + [int(x) for x in rng.choice(others, size=max(0, size - len(crit)), replace=False)]))
    return S, crit


# ------------------------------------------------------------------ independent generators
def _perp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-10 else c / n


def _same(a, b, tol):
    return abs(abs(np.vdot(a, b)) - 1) < tol


class Gens:
    def __init__(self, al, G, tol=1e-7):
        self.G = np.asarray(G, dtype=complex)
        self.tol = tol
        rays = [np.asarray(v, dtype=complex) / np.linalg.norm(v) for B in al for v in B]
        slots = [(x, o) for x, B in enumerate(al) for o in range(len(B))]
        self.m = len(al)
        self.words = list(itertools.product(*[range(len(B)) for B in al]))
        distinct = []
        for a in rays:
            if not any(_same(a, b, tol) for b in distinct):
                distinct.append(a)
        lines = []
        for a, b in itertools.combinations(distinct, 2):
            p = _perp(a, b)
            if p is not None and not any(_same(p, q, tol) for q in lines):
                lines.append(p)
        self.lines = lines
        self.distinct = distinct
        # ray id of every slot
        rid = []
        for a in rays:
            rid.append([k for k, b in enumerate(distinct) if _same(a, b, tol)][0])
        self.wordrays = [set(rid[slots.index((x, o))] for x, o in enumerate(w)) for w in self.words]
        # eligibility: line l eligible for w iff some ray of w is orthogonal to l
        orth = np.array([[abs(np.vdot(a, l)) < tol for a in distinct] for l in lines])
        self.nl = len(lines)
        self.planes = []
        for a in distinct:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            self.planes.append(np.array([vh[1].conj(), vh[2].conj()]).T)
        ng = self.nl + len(distinct)
        self.ng = ng
        self.elig = []
        for w, rs in enumerate(self.wordrays):
            e = 0
            for g in range(self.nl):
                if any(orth[g, k] for k in rs):
                    e |= 1 << g
            for k in rs:
                e |= 1 << (self.nl + k)
            self.elig.append(e)
        self.cache = {}

    def E_of(self, T):
        E = (1 << self.ng) - 1
        for w in T:
            E &= self.elig[w]
        return E

    def margin(self, E):
        """Return (s, certified) for the generator set E (bitmask)."""
        if E in self.cache:
            return self.cache[E]
        import cvxpy as cp
        Ls = [g for g in range(self.nl) if (E >> g) & 1]
        Ps = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        Z = cp.Variable((3, 3), hermitian=True)
        s = cp.Variable()
        cons = [cp.real(cp.trace(Z @ self.G)) <= -s, cp.norm(Z, 'fro') <= 1]
        for g in Ls:
            l = self.lines[g]
            cons.append(cp.real(l.conj() @ Z @ l) >= 0)
        for p in Ps:
            U = self.planes[p]
            cons.append(U.conj().T @ Z @ U >> 0)
        prob = cp.Problem(cp.Maximize(s), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            try:
                prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
            except Exception:
                self.cache[E] = (0.0, False)
                return self.cache[E]
        if s.value is None:
            self.cache[E] = (0.0, False)
            return self.cache[E]
        sv = float(s.value)
        cert = False
        if sv > 1e-7:
            Zv = np.asarray(Z.value)
            Zv = (Zv + Zv.conj().T) / 2
            d = sv / (2 * np.trace(self.G).real)
            Zs = Zv + d * np.eye(3)
            ok = np.trace(Zs @ self.G).real < 0
            for g in Ls:
                l = self.lines[g]
                ok = ok and (np.vdot(l, Zs @ l).real > 0)
            for p in Ps:
                U = self.planes[p]
                M = U.conj().T @ Zs @ U
                ok = ok and (np.linalg.eigvalsh((M + M.conj().T) / 2).min() > 0)
            cert = bool(ok)
        self.cache[E] = (sv, cert)
        return self.cache[E]


def verify_dual(gens, mu, eps=1e-6, thr=1e-6, node_cap=2_000_000, prune_le1=True, log=None):
    """Check max over POVM-feasible T within supp(mu) of mu(T) <= 1 + eps.
    Returns dict with violations (sets with mu(T) > 1 + eps that are NOT
    certified infeasible with margin > thr)."""
    words = [int(w) for w in np.argsort(-mu) if mu[w] > 1e-9]
    viol = []
    nodes = [0]
    near = []          # infeasible-certified violating sets with small margin

    def rec(pos, T, wT, E):
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & gens.elig[w]
            T2 = T + [w]
            wT2 = wT + mu[w]
            nodes[0] += 1
            if nodes[0] > node_cap:
                raise RuntimeError('node cap')
            if wT2 > 1 + eps:
                s, cert = gens.margin(E2) if E2 else (1.0, True)
                if E2 and not (cert and s > thr):
                    viol.append((T2, wT2, s, cert))
                    continue
                if E2 and s < 1e-3:
                    near.append((T2, wT2, s))
                continue           # certified infeasible: supersets also infeasible
            # mu(T2) <= 1: prune only if certified infeasible, else extend
            if E2 == 0:
                continue
            if prune_le1:
                s, cert = gens.margin(E2)
                if cert and s > thr:
                    continue
            # bound: can T2 grow beyond 1 + eps at all?
            rest = sum(mu[u] for u in words[q + 1:] if E2 & gens.elig[u])
            if wT2 + rest <= 1 + eps:
                continue
            rec(q + 1, T2, wT2, E2)

    t = time.time()
    rec(0, [], 0.0, (1 << gens.ng) - 1)
    return {'support': len(words), 'sum_mu': float(mu.sum()), 'violations': [[list(map(int, T)), float(wT), float(s), bool(c)] for T, wT, s, c in viol],
            'n_violations': len(viol), 'nodes': nodes[0], 'sdps': len(gens.cache), 'time': round(time.time() - t, 1),
            'min_margin_on_violating_sets': (min([x[2] for x in near]) if near else None), 'n_small_margin': len(near)}


def cross_check_masks(al, G, gens):
    """Compare the independent eligibility with povm_check.Cone's masks."""
    import povm_check as PC
    C = FC.Config(al)
    cone = PC.Cone(C, G)
    nb = len(C.words)
    assert C.words == gens.words
    # generator count
    out = {'cone_lines': cone.nl, 'cone_planes': len(cone.masks) - cone.nl, 'my_lines': gens.nl, 'my_planes': gens.ng - gens.nl}
    # map my lines to cone lines and compare word masks
    mism = 0
    for g, l in enumerate(gens.lines):
        j = [k for k, q in enumerate(cone.lines) if _same(l, q, 1e-7)]
        if len(j) != 1:
            mism += 1
            continue
        mymask = sum(1 << w for w in range(nb) if (gens.elig[w] >> g) & 1)
        if mymask != cone.masks[j[0]]:
            mism += 1
    out['line_mask_mismatches'] = mism
    return out
