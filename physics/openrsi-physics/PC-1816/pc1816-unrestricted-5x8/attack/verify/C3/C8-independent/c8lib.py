"""Independent re-check of claim C8 (track C3).  Own code; reads only the
track's configuration/result JSON files as inputs.

Model (derived independently): state marginal G (Hermitian PD, Tr G = 3),
Alice steered rays a.  A Bob setting excludes word set T iff G is a positive
combination of v v^dag with every v orthogonal to some ray of every word of T.
The set of admissible v is a union of (i) special lines (orthogonal to >= 2
non-parallel Alice rays) whose hit set covers T and (ii) planes a^perp with
ray a used by every word of T.  So T is excludable iff
   G in cone{ s s^dag : eligible lines } + sum_{eligible planes} PSD(a^perp).

Cone test: DUAL separation SOCP solved with Clarabel's direct API,
   min Tr(Z G)  s.t.  s^dag Z s >= 0 (eligible lines),
                      U_p^dag Z U_p PSD (eligible planes, as SOC_4),
                      ||Z||_F <= 1.
Infeasible (not excludable) is declared ONLY with a verified separator:
Z' = Z + viol*I satisfies every constraint exactly and Tr(Z' G) <= -MARGIN.
Anything else counts as excludable (conservative for lower bounds).
"""
import itertools
import json

import numpy as np
import scipy.sparse as sp
import clarabel

TOL = 1e-9
MARGIN = 1e-7


def load_config(cfgfile, name):
    for c in json.load(open(cfgfile)):
        if c['name'] == name:
            bases = [[np.array([complex(*z) for z in v], dtype=complex) for v in B] for B in c['alice']]
            return bases
    raise KeyError(name)


def nrm(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


def parallel(a, b, tol=TOL):
    return abs(abs(np.vdot(a, b)) - 1.0) < tol


def dedupe_bases(bases):
    out = []
    for B in bases:
        B = [nrm(v) for v in B]
        dup = False
        for C in out:
            if all(any(parallel(u, w) for w in C) for u in B):
                dup = True
                break
        if not dup:
            out.append(B)
    return out


class Model:
    def __init__(self, bases):
        self.bases = dedupe_bases(bases)
        for B in self.bases:
            for u, w in itertools.combinations(B, 2):
                assert abs(np.vdot(u, w)) < 1e-7
        self.m = len(self.bases)
        # distinct rays
        self.rays = []
        self.slot_ray = []
        for B in self.bases:
            row = []
            for v in B:
                k = None
                for i, r in enumerate(self.rays):
                    if parallel(v, r):
                        k = i
                        break
                if k is None:
                    self.rays.append(v)
                    k = len(self.rays) - 1
                row.append(k)
            self.slot_ray.append(row)
        self.words = list(itertools.product(*[range(len(B)) for B in self.bases]))
        self.nw = len(self.words)
        self.word_rays = [frozenset(self.slot_ray[x][o] for x, o in enumerate(w)) for w in self.words]
        # special lines
        lines = []
        for i, j in itertools.combinations(range(len(self.rays)), 2):
            c = np.conj(np.cross(self.rays[i], self.rays[j]))
            n = np.linalg.norm(c)
            if n < 1e-10:
                continue
            c = c / n
            if not any(parallel(c, l) for l in lines):
                lines.append(c)
        self.lines = lines
        self.line_orth = [frozenset(r for r, a in enumerate(self.rays) if abs(np.vdot(a, l)) < TOL) for l in lines]
        for s in self.line_orth:
            assert len(s) >= 2
        # plane bases U (3x2 orthonormal basis of a^perp)
        self.planes = []
        for a in self.rays:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ U, 0, atol=1e-12)
            self.planes.append(U)
        self.nl = len(lines)
        self.ng = self.nl + len(self.rays)
        # E(w): eligible generators of word w (python int bitmask)
        self.E = []
        for wr in self.word_rays:
            e = 0
            for g, orth in enumerate(self.line_orth):
                if orth & wr:
                    e |= 1 << g
            for r in wr:
                e |= 1 << (self.nl + r)
            self.E.append(e)
        # Hermitian orthonormal basis
        Bs = []
        for k in range(3):
            M = np.zeros((3, 3), complex); M[k, k] = 1; Bs.append(M)
        for (i, j) in [(0, 1), (0, 2), (1, 2)]:
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1 / np.sqrt(2); Bs.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = 1j / np.sqrt(2); M[j, i] = -1j / np.sqrt(2); Bs.append(M)
        self.HB = Bs
        # precompute linear maps
        self.line_rows = np.array([[np.real(np.vdot(l, B @ l)) for B in Bs] for l in lines])  # nl x 9
        self.plane_maps = []
        for U in self.planes:
            rows = np.zeros((4, 9))
            for k, B in enumerate(Bs):
                M = U.conj().T @ B @ U
                al, de, be = M[0, 0].real, M[1, 1].real, M[0, 1]
                rows[:, k] = [al + de, al - de, 2 * be.real, 2 * be.imag]
            self.plane_maps.append(rows)
        self.cache = {}
        self.G = None
        self.stats = {'solves': 0, 'certified_infeasible': 0, 'feasible': 0, 'ambiguous': 0}

    def set_G(self, G):
        G = np.asarray(G, dtype=complex)
        G = 3 * G / np.trace(G).real
        assert np.allclose(G, G.conj().T)
        self.G = G
        self.q = np.array([np.real(np.trace(B @ G)) for B in self.HB])
        self.cache = {}

    def Z_of(self, z):
        return sum(zk * B for zk, B in zip(z, self.HB))

    def feasible(self, E):
        """True = excludable (or not certifiably non-excludable)."""
        if E in self.cache:
            return self.cache[E]
        Ls = [g for g in range(self.nl) if (E >> g) & 1]
        Ps = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        rowsA = []
        bvec = []
        cones = []
        if Ls:
            rowsA.append(-self.line_rows[Ls])
            bvec.append(np.zeros(len(Ls)))
            cones.append(clarabel.NonnegativeConeT(len(Ls)))
        for p in Ps:
            rowsA.append(-self.plane_maps[p])
            bvec.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        rowsA.append(np.vstack([np.zeros((1, 9)), -np.eye(9)]))
        bvec.append(np.concatenate([[1.0], np.zeros(9)]))
        cones.append(clarabel.SecondOrderConeT(10))
        A = sp.csc_matrix(np.vstack(rowsA))
        b = np.concatenate(bvec)
        P = sp.csc_matrix((9, 9))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.tol_gap_abs = 1e-10
        st.tol_gap_rel = 1e-10
        st.tol_feas = 1e-10
        solver = clarabel.DefaultSolver(P, self.q, A, b, cones, st)
        sol = solver.solve()
        self.stats['solves'] += 1
        z = np.array(sol.x)
        val = float(self.q @ z)
        res = True
        if val < -1e-6:
            # verify separator
            Z = self.Z_of(z)
            mins = []
            for g in Ls:
                l = self.lines[g]
                mins.append(np.real(np.vdot(l, Z @ l)))
            for p in Ps:
                U = self.planes[p]
                mins.append(np.linalg.eigvalsh(U.conj().T @ Z @ U).min())
            viol = max(0.0, -min(mins)) if mins else 0.0
            val2 = np.real(np.trace((Z + viol * np.eye(3)) @ self.G))
            if val2 <= -MARGIN:
                res = False
                self.stats['certified_infeasible'] += 1
            else:
                self.stats['ambiguous'] += 1
        else:
            self.stats['feasible'] += 1
        self.cache[E] = res
        return res

    def sep_value(self, E):
        """Raw optimal value of the separation SOCP (0 = feasible)."""
        self.cache.pop(E, None)
        Ls = [g for g in range(self.nl) if (E >> g) & 1]
        Ps = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        rowsA, bvec, cones = [], [], []
        if Ls:
            rowsA.append(-self.line_rows[Ls]); bvec.append(np.zeros(len(Ls))); cones.append(clarabel.NonnegativeConeT(len(Ls)))
        for p in Ps:
            rowsA.append(-self.plane_maps[p]); bvec.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        rowsA.append(np.vstack([np.zeros((1, 9)), -np.eye(9)])); bvec.append(np.concatenate([[1.0], np.zeros(9)]))
        cones.append(clarabel.SecondOrderConeT(10))
        st = clarabel.DefaultSettings(); st.verbose = False
        solver = clarabel.DefaultSolver(sp.csc_matrix((9, 9)), self.q, sp.csc_matrix(np.vstack(rowsA)), np.concatenate(bvec), cones, st)
        sol = solver.solve()
        return float(self.q @ np.array(sol.x))


def closed_feasible_sets(M, S, limit=5_000_000):
    """LCM-style enumeration of all closed excludable subsets of word list S.
    closure(T) = {w in S : E(T) subset E(w)}.  Returns list of (frozenset, E)."""
    n = len(S)
    Es = [M.E[w] for w in S]
    ALL = (1 << M.ng) - 1

    def clo(E):
        return frozenset(i for i in range(n) if (Es[i] & E) == E)

    out = []
    nodes = [0]
    root_E = ALL
    root = clo(root_E)
    # root is closure of empty set; E(empty)=ALL (not a real column unless nonempty)
    stack = [(root, root_E, -1)]
    while stack:
        P, EP, core = stack.pop()
        if P:
            out.append((P, EP))
        for j in range(core + 1, n):
            if j in P:
                continue
            EQ = EP & Es[j]
            if EQ == 0:
                continue
            Q = clo(EQ)
            # prefix-preserving test
            if any((i in Q) != (i in P) for i in range(j)):
                continue
            nodes[0] += 1
            if nodes[0] > limit:
                raise RuntimeError('enumeration limit')
            if M.feasible(EQ):
                stack.append((Q, EQ, j))
    return out, nodes[0]


def cover_lp(S, sets):
    """Fractional cover of S by the given subsets (indices into S)."""
    from scipy.optimize import linprog
    n = len(S)
    # keep maximal sets
    sets = sorted(set(sets), key=len, reverse=True)
    maxi = []
    for s in sets:
        if not any(s <= t for t in maxi):
            maxi.append(s)
    A = np.zeros((n, len(maxi)))
    for j, s in enumerate(maxi):
        for i in s:
            A[i, j] = 1
    if (A.sum(1) == 0).any():
        return float('inf'), None, maxi
    res = linprog(np.ones(len(maxi)), A_ub=-A, b_ub=-np.ones(n), bounds=(0, None), method='highs')
    mu = -res.ineqlin.marginals
    return res.fun, mu, maxi
