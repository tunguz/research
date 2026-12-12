"""Independent geometry + region oracle for the seven-basis Fourier configuration
(standard basis + diag(1,1,zeta^b) F, b=0..5, zeta = exp(i pi/3)).

Built from scratch (does NOT import the track's geom/oracle/cg code).
Rays: the configuration is rebuilt from its definition and its ray ORDER is matched
to the stored steered rays in attack/povm/families/data/cfg_queue1.json (read as input
only, to interpret the track's word indices). Word index = sum_x o_x 3^(6-x).

Generators: special lines = conj(a x b) for all pairs of distinct rays (any settings),
deduplicated; planes a^perp for each ray.  mask(line v) = words containing a ray a with
a^dag v = 0; mask(plane a) = words containing a.

Region oracle (cvxpy, compiled once with DPP parameters switching generators on/off):
  dist(E)  = min ||3G - I||_F  s.t.  G in C(E), Tr G = 1, [Tr(H_i G) >= 0 for cuts]
  slack(E) = max s s.t. G in C(E), Tr G = 1, Tr(Hhat_i G) >= s for all cuts
Plane blocks use Hermitian PSD 2x2 variables (SDP cone), unlike the track's SOC form.
Numerical only.
"""
import itertools
import json
import os

import numpy as np
import cvxpy as cp

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_queue1.json')
NAME = 'mubF6_s6:000|001|002|003|004|005'
TOL = 1e-9


def same_line(u, v, tol=1e-8):
    return abs(abs(np.vdot(u, v)) - 1.0) < tol


def build_rays():
    # definition: standard basis, then diag(1,1,zeta^b) F for b = 0..5
    w = np.exp(2j * np.pi / 3)
    z = np.exp(1j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)   # columns f_j = (1, w^j, w^2j)/sqrt3
    bases = [np.eye(3, dtype=complex)]
    for b in range(6):
        D = np.diag([1, 1, z ** b])
        Bm = D @ F
        bases.append(Bm)
    defn = [[Bm[:, j] / np.linalg.norm(Bm[:, j]) for j in range(3)] for Bm in bases]
    # match to stored steered order (each stored basis must equal one defined basis up to
    # ray permutation and phases; conjugation is checked too)
    cfg = [c for c in json.load(open(CFG)) if c['name'] == NAME][0]['alice']
    stored = [[np.array([complex(*t) for t in v]) for v in B] for B in cfg]
    stored = [[v / np.linalg.norm(v) for v in B] for B in stored]
    used = set()
    conj_flags = set()
    for B in stored:
        found = None
        for conj in (False, True):
            for k, Bd in enumerate(defn):
                Bd2 = [np.conj(v) for v in Bd] if conj else Bd
                if all(any(same_line(v, u) for u in Bd2) for v in B):
                    found = (k, conj)
                    break
            if found:
                break
        assert found is not None, 'stored basis not in definition'
        used.add(found[0])
        conj_flags.add(found[1])
    assert len(used) == 7
    return stored, sorted(conj_flags)


class Geo:
    def __init__(self):
        self.bases, self.conj_flags = build_rays()
        self.m = 7
        self.rays = [v for B in self.bases for v in B]
        for B in self.bases:
            for a, b in itertools.combinations(B, 2):
                assert abs(np.vdot(a, b)) < 1e-12
        self.slot = [(x, o) for x in range(7) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=7))
        self.nw = len(self.words)
        lines = []
        for i, j in itertools.combinations(range(21), 2):
            v = np.conj(np.cross(self.rays[i], self.rays[j]))
            v = v / np.linalg.norm(v)
            if not any(same_line(v, u) for u in lines):
                lines.append(v)
        self.lines = lines
        self.nl = len(lines)
        # incidences
        self.line_inc = [[s for s, a in enumerate(self.rays) if abs(np.vdot(a, v)) < 1e-9] for v in lines]
        W = np.array(self.words)
        self.wordarr = W
        def mask_slots(slots):
            mk = np.zeros(self.nw, dtype=bool)
            for s in slots:
                x, o = self.slot[s]
                mk |= (W[:, x] == o)
            return mk
        self.gmask = [mask_slots(I) for I in self.line_inc] + [mask_slots([s]) for s in range(21)]
        self.ng = len(self.gmask)
        GM = np.array(self.gmask)               # ng x nw
        self.elig = []
        for i in range(self.nw):
            e = 0
            for g in np.nonzero(GM[:, i])[0]:
                e |= 1 << int(g)
            self.elig.append(e)
        # plane bases
        self.planes = []
        for a in self.rays:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ U, 0, atol=1e-12)
            self.planes.append(U)

    def widx(self, w):
        return sum(o * 3 ** (6 - x) for x, o in enumerate(w))


def hmat(x):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
    M[0, 1] = x[3] + 1j * x[4]
    M[0, 2] = x[5] + 1j * x[6]
    M[1, 2] = x[7] + 1j * x[8]
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


def load_cuts(path):
    return [hmat(c['H']) for c in json.load(open(path))['cuts']]


class RegionOracle:
    """mode 'ball': value = min ||3G-I||_F (inf if infeasible); feasible iff value <= r + tol.
       mode 'slack': value = max min_i Tr(Hhat_i G); feasible iff value >= -tol."""

    def __init__(self, geo, cuts=None, mode='ball', r=None, tol=1e-7, solver='CLARABEL', solver_opts=None):
        self.geo, self.mode, self.r, self.tol, self.solver = geo, mode, r, tol, solver
        self.solver_opts = solver_opts or {}
        nl = geo.nl
        self.pl = cp.Parameter(nl, nonneg=True)
        self.pp = cp.Parameter(21, nonneg=True)
        c = cp.Variable(nl, nonneg=True)
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in range(21)]
        Vs = [np.outer(v, v.conj()) for v in geo.lines]
        Gexpr = sum(c[l] * Vs[l] for l in range(nl))
        for p in range(21):
            U = geo.planes[p]
            Gexpr = Gexpr + U @ Xs[p] @ U.conj().T
        cons = [X >> 0 for X in Xs]
        cons += [c <= 2 * self.pl]
        cons += [cp.real(cp.trace(Xs[p])) <= 2 * self.pp[p] for p in range(21)]
        cons += [cp.real(cp.trace(Gexpr)) == 1]
        self.cuts = cuts or []
        Hn = [H / np.linalg.norm(H) for H in self.cuts]
        # explicit G variable in real hvec form g (9 reals); cuts act on g only
        g = cp.Variable(9)
        Gv = [[g[0], g[3] + 1j * g[4], g[5] + 1j * g[6]],
              [g[3] - 1j * g[4], g[1], g[7] + 1j * g[8]],
              [g[5] - 1j * g[6], g[7] - 1j * g[8], g[2]]]
        cons += [Gexpr[a, b] == Gv[a][b] for a in range(3) for b in range(a, 3)]
        TWv = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float)
        if Hn:
            Hm = np.array([[H[0, 0].real, H[1, 1].real, H[2, 2].real, H[0, 1].real, H[0, 1].imag,
                            H[0, 2].real, H[0, 2].imag, H[1, 2].real, H[1, 2].imag] for H in Hn]) * TWv
        if mode == 'ball':
            if Hn:
                cons += [Hm @ g >= 0]
            t = cp.Variable()
            cvec = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0]) / 3.0
            cons += [cp.norm(cp.multiply(3 * np.sqrt(TWv), g - cvec)) <= t]
            obj = cp.Minimize(t)
        else:
            s = cp.Variable()
            cons += [Hm @ g >= s]
            cons += [s <= 1]
            obj = cp.Maximize(s)
        self.G = Gexpr
        self.prob = cp.Problem(obj, cons)
        self.cache = {}
        self.calls = 0

    def value(self, E):
        if E in self.cache:
            return self.cache[E]
        geo = self.geo
        al = np.array([(E >> l) & 1 for l in range(geo.nl)], dtype=float)
        ap = np.array([(E >> (geo.nl + p)) & 1 for p in range(21)], dtype=float)
        if al.sum() + ap.sum() == 0:
            v = np.inf if self.mode == 'ball' else -np.inf
            self.cache[E] = v
            return v
        self.pl.value = al
        self.pp.value = ap
        self.calls += 1
        try:
            self.prob.solve(solver=self.solver, **self.solver_opts)
            st = self.prob.status
        except Exception:
            st = 'error'
        if st in ('optimal', 'optimal_inaccurate'):
            v = float(self.prob.value)
        elif st in ('infeasible', 'infeasible_inaccurate'):
            v = np.inf if self.mode == 'ball' else -np.inf
        else:
            v = np.nan
        self.cache[E] = v
        return v

    def feasible(self, E):
        v = self.value(E)
        if np.isnan(v):
            return True        # conservative for upper bounds on max weight (counted & logged)
        if self.mode == 'ball':
            return v <= self.r + self.tol
        return v >= -self.tol
