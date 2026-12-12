#!/usr/bin/env python3
"""Clique tree over state regions (numerical search for an any-state proof).

Claim to establish: for every G in W' (exact polytope of single-word cuts) some
7 words are pairwise not jointly excludable at G.  Search: a node is a region
R = W' n C(E_1) n ... n C(E_k) (E_j eligible sets of word pairs).  At a node we
look for 7 words whose pairs are incompatible over R except for few pairs q;
each such q spawns the child R n C(E_q).  A node with a clique all of whose
pairs are incompatible over R is closed.  If every node closes, then at every
G in W' some clique is pairwise incompatible (the chosen pairs along any path
are compatible only on the intersection), so >= 7 Bob settings are needed.
Numerical only (Clarabel).  Usage: cliquetree.py TAG [maxnodes] [pool] [seed]
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry  # noqa: E402
from oracle import Oracle, hvec, hmat, TW, SETTINGS  # noqa: E402
from clique_fixed import max_clique  # noqa: E402


def exact_cut_floats(path):
    d = json.load(open(path))
    out = []
    from geom import zfloat
    for c in d['cuts']:
        H = np.zeros((3, 3), dtype=complex)
        for i in range(3):
            for j in range(3):
                H[i, j] = zfloat(tuple(c['H'][i][j]))
        out.append(H / np.linalg.norm(H))
    return out


class MultiCone:
    """Region R = {Tr G = 1, Tr(H_i G) >= 0} n C(E_1) n ... n C(E_k)."""

    def __init__(self, geo, Hs):
        self.geo = geo
        self.base = Oracle(geo)
        self.Hv = np.array([hvec(H) * TW for H in Hs])
        self.sw = np.sqrt(TW)

    def _cone_block(self, E, n_before):
        L, Pl = self.geo.gens_of(E)
        M = np.zeros((9, len(L) + 4 * len(Pl)))
        if L:
            M[:, :len(L)] = self.base.Lvec[L].T
        for k, p in enumerate(Pl):
            M[:, len(L) + 4 * k: len(L) + 4 * k + 4] = self.base.Pvec[p].T
        return L, Pl, M

    def solve(self, Es, Eq=None, obj=None):
        """If Eq is None: find G in R maximising Tr(obj G) (or any G).  Returns (status, G).
        Else: distance from R to C(Eq): returns (-dist, G)."""
        blocks_cols = []      # (L, Pl, M) for each cone
        cones_all = list(Es) + ([Eq] if Eq is not None else [])
        nvar = 9 + 1          # G, r
        offs = []
        for E in cones_all:
            L, Pl, M = self._cone_block(E, nvar)
            offs.append((nvar, L, Pl, M))
            nvar += M.shape[1]
        rows, b, cones = [], [], []
        # Tr G = 1 ; G = M_j x_j for each path cone (equality)
        Aeq = [np.zeros((1, nvar))]
        Aeq[0][0, :3] = 1
        beq = [np.array([1.0])]
        for k, (o, L, Pl, M) in enumerate(offs[:len(Es)]):
            A = np.zeros((9, nvar))
            A[:, :9] = -np.eye(9)
            A[:, o:o + M.shape[1]] = M
            Aeq.append(A)
            beq.append(np.zeros(9))
        rows.append(sp.csc_matrix(np.vstack(Aeq)))
        b.append(np.concatenate(beq))
        cones.append(clarabel.ZeroConeT(sum(len(x) for x in beq)))
        # nonneg: cuts, line coefficients
        nn_rows = []
        A = np.zeros((len(self.Hv), nvar))
        A[:, :9] = -self.Hv
        nn_rows.append(A)
        for (o, L, Pl, M) in offs:
            if L:
                A = np.zeros((len(L), nvar))
                A[:, o:o + len(L)] = -np.eye(len(L))
                nn_rows.append(A)
        Ann = np.vstack(nn_rows)
        rows.append(sp.csc_matrix(Ann))
        b.append(np.zeros(len(Ann)))
        cones.append(clarabel.NonnegativeConeT(len(Ann)))
        # SOC for planes
        for (o, L, Pl, M) in offs:
            for k in range(len(Pl)):
                A = np.zeros((4, nvar))
                c = o + len(L) + 4 * k
                A[0, c], A[0, c + 1] = -1, -1
                A[1, c], A[1, c + 1] = -1, 1
                A[2, c + 2] = -2
                A[3, c + 3] = -2
                rows.append(sp.csc_matrix(A))
                b.append(np.zeros(4))
                cones.append(clarabel.SecondOrderConeT(4))
        q = np.zeros(nvar)
        if Eq is not None:
            o, L, Pl, M = offs[-1]
            A = np.zeros((10, nvar))
            A[0, 9] = -1
            A[1:, o:o + M.shape[1]] = -self.sw[:, None] * M
            A[1:, :9] = np.diag(self.sw)
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(10))
            cones.append(clarabel.SecondOrderConeT(10))
            q[9] = 1.0
        else:
            if obj is not None:
                q[:9] = -(hvec(obj) * TW)
            A = np.zeros((1, nvar))
            A[0, 9] = 1
            rows.append(sp.csc_matrix(A))
            b.append(np.array([0.0]))
            cones.append(clarabel.ZeroConeT(1))
        Aall = sp.vstack(rows).tocsc()
        ball = np.concatenate(b)
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, Aall, ball, cones, SETTINGS).solve()
        st = str(sol.status)
        if 'Solved' not in st:
            return (-np.inf if 'Infeasible' in st else np.nan), None
        x = np.array(sol.x)
        G = hmat(x[:9])
        if Eq is not None:
            return -float(x[9]), G
        return 0.0, G


def main():
    tag = sys.argv[1]
    maxnodes = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    poolsize = int(sys.argv[3]) if len(sys.argv) > 3 else 250
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    geo = Geometry()
    orc = Oracle(geo)
    Hs = exact_cut_floats(os.path.join(HERE, 'cert', 'exact_cuts_c1.json'))
    mc = MultiCone(geo, Hs)
    rng = np.random.default_rng(seed)
    sup = [int(k) for k in json.load(open(os.path.join(HERE, 'data', 'mu_sym_I.json')))['mu_sym']]
    pool = sorted(set(int(v) for v in rng.choice(sup, min(len(sup), poolsize // 2), replace=False)) | set(int(v) for v in rng.choice(geo.nw, poolsize - poolsize // 2, replace=False)))
    log = open(os.path.join(HERE, 'logs', 'cliquetree_%s.log' % tag), 'w')
    t0 = time.time()
    # root clique (valid at I/3)
    stack = [([], None)]          # (path of pair-eligible sets, parent info)
    closed = []
    nodes = 0
    tree = []
    pair_cache = {}

    def region_compatible(path, x, y):
        key = (tuple(path), min(x, y), max(x, y))
        if key not in pair_cache:
            m, _ = mc.solve(path, geo.elig[x] & geo.elig[y])
            pair_cache[key] = m
        return pair_cache[key] >= -1e-7

    while stack and nodes < maxnodes:
        path, info = stack.pop()
        nodes += 1
        # sample points of R
        samples = []
        for k in range(2):
            D = hmat(rng.normal(size=9))
            st, G = mc.solve(path, None, obj=D)
            if G is not None:
                samples.append(G)
        if samples:
            samples = [sum(samples) / len(samples)] + samples
        if not path:
            samples = [np.eye(3) / 3] + samples
        if not samples:
            closed.append({'path_len': len(path), 'reason': 'region empty (numerical)'})
            tree.append({'node': nodes, 'depth': len(path), 'status': 'empty'})
            continue
        best = None
        for G in samples:
            adj = {w: set() for w in pool}
            for x, y in itertools.combinations(pool, 2):
                if orc.margin_fixed(geo.elig[x] & geo.elig[y], G) < -1e-7:
                    adj[x].add(y)
                    adj[y].add(x)
            # several large cliques at G
            cands = []
            c0 = max_clique(adj, pool)
            cands.append(c0)
            for _ in range(6):
                perm = list(rng.permutation(pool))
                c = []
                for v in perm:
                    if all(v in adj[u] for u in c):
                        c.append(v)
                cands.append(c)
            for c in cands:
                if len(c) < 7:
                    continue
                # choose 7 of c minimising region-compatible pairs (greedy)
                comp = {}
                for x, y in itertools.combinations(c, 2):
                    comp[(x, y)] = region_compatible(path, x, y)
                # greedy: drop vertices with most compatible pairs until 7 remain
                cc = list(c)
                while len(cc) > 7:
                    worst = max(cc, key=lambda v: sum(1 for u in cc if u != v and comp.get((min(u, v), max(u, v)),
                                                                                         comp.get((u, v), False))))
                    cc.remove(worst)
                bad = [(x, y) for x, y in itertools.combinations(sorted(cc), 2)
                       if comp.get((x, y), comp.get((y, x), False))]
                if best is None or len(bad) < len(best[1]):
                    best = (sorted(cc), bad)
                if not bad:
                    break
            if best is not None and not best[1]:
                break
        if best is None:
            tree.append({'node': nodes, 'depth': len(path), 'status': 'no 7-clique at samples'})
            print(json.dumps(tree[-1]), file=log, flush=True)
            continue
        clique, bad = best
        clique = [int(v) for v in clique]
        bad = [(int(x), int(y)) for x, y in bad]
        rec = {'node': nodes, 'depth': len(path), 'clique': clique, 'compatible_pairs': len(bad),
               'time': round(time.time() - t0, 1)}
        tree.append(rec)
        print(json.dumps(rec), file=log, flush=True)
        if not bad:
            closed.append(rec)
            continue
        for x, y in bad:
            stack.append((path + [geo.elig[x] & geo.elig[y]], (clique, x, y)))
    res = {'tag': tag, 'nodes': nodes, 'open': len(stack), 'closed': len(closed), 'time': round(time.time() - t0, 1)}
    print(json.dumps(res), file=log, flush=True)
    json.dump({'res': res, 'tree': tree}, open(os.path.join(HERE, 'data', 'cliquetree_%s.json' % tag), 'w'))
    print(json.dumps(res))


if __name__ == '__main__':
    main()
