#!/usr/bin/env python3
"""Fast minimal-rayset POVM screening & conic optimization engine for PC-1816
fixed-larger-party (m = 8, 9, 10, 11) configurations.

Everything in this module is NUMERICAL (Clarabel SOCP, HiGHS LP/MILP, float64
incidences at tol=1e-9). Exact-arithmetic certificates and standalone stdlib
verifiers live in separate scripts (verify_*.py).

Mathematical conventions (steered coordinates, matching search/povm_check.py
and round2/anystate/core.py):
  - Fixed party has m rank-one settings S_0, ..., S_{m-1} (typically 3-outcome
    orthonormal bases, or arbitrary finite rank-one POVMs such as the 8-outcome
    settings of the reversed real 5x11 game).
  - A word w = (o_0, ..., o_{m-1}) yields a set of distinct rays R(w). If
    R(w_1) subseteq R(w_2), every effect orthogonal to a ray of w_1 is also
    orthogonal to a ray of w_2, so inclusion-minimal ray sets preserve W, every
    exclusion cone C(T), the fractional cover LP, and the integer cover number.
  - Any subset S of words gives valid lower bounds LP(S) <= LP(all) and
    min_cover(S) <= min_cover(all), using ALL special lines and planes of the
    full configuration so C_S(T) = C_full(T) for all T subseteq S.
  - For all-real configurations and real symmetric G, taking entrywise real
    parts preserves PSD-ness, sum = G, and every orthogonality to real rays
    (cf. followup/README.md §1), so 6-dim real symmetric representation with
    3-dim SOC blocks is exact even for complex mixed states and complex POVMs.
  - Away from G = I/3, ALWAYS check G in W first and filter seed columns
    (filter_seeds=True) to avoid unattainable G = I projective columns
    (HANDOFF.md §6).
"""
import heapq
import itertools
import json
import os
import random
import sys
import time
import warnings

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

warnings.filterwarnings("ignore")

import clarabel
import highspy
import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "search"))
sys.path.insert(0, os.path.join(ROOT, "round2", "anystate"))

import library_sweep as LS  # noqa: E402
from evaluator import is_orth, normalize, perp, same_ray  # noqa: E402
from cover import maximal_masks, milp_min_cover  # noqa: E402

DW9 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0])
DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0])
PAIRS = [(0, 1), (0, 2), (1, 2)]
SOLVED = ("Solved", "AlmostSolved")

_LIB_CACHE = {}


def load_lib(name):
    """Return cached (rays, bases) for a search/library_sweep.py library."""
    if name not in _LIB_CACHE:
        rays = LS.library(name)
        bases = LS.bases_of(rays)
        _LIB_CACHE[name] = (rays, bases)
    return _LIB_CACHE[name]


def canon_int_vec(v):
    """Canonical integer ray representative up to sign (gcd-reduced)."""
    from math import gcd
    g = 0
    for x in v:
        g = gcd(g, abs(int(x)))
    v = tuple(int(x) // g for x in v)
    for x in v:
        if x != 0:
            return tuple(-c for c in v) if x < 0 else v
    raise ValueError("zero vector")


def load_real5x11_reversed():
    """Load the exact real 5x11 game from followup/real-analogue-game.json (read-only),
    oriented with the 11 Bob settings as the fixed party (9 projective bases +
    2 eight-outcome POVMs) and the 5 Alice projective bases as the opposing witness."""
    path = os.path.join(ROOT, "followup", "real-analogue-game.json")
    data = json.loads(open(path).read())
    int_rays = []
    r2i = {}
    settings_ridx = []
    settings_weights = []
    for s in data["bob"]:
        cur = []
        ws = []
        for o in s:
            cv = canon_int_vec(o["vector"])
            if cv not in r2i:
                r2i[cv] = len(int_rays)
                int_rays.append(cv)
            cur.append(r2i[cv])
            ws.append(tuple(o["weight"]))
        settings_ridx.append(tuple(cur))
        settings_weights.append(ws)
    ray_vecs = [normalize(np.array(v, dtype=complex)) for v in int_rays]
    alice5_int = [[tuple(int(c) for c in o["vector"]) for o in s] for s in data["alice"]]
    alice5_vecs = [[normalize(np.array(v, dtype=complex)) for v in s] for s in alice5_int]
    return ray_vecs, int_rays, settings_ridx, settings_weights, alice5_vecs, alice5_int


def hvec9(M):
    M = np.asarray(M)
    return np.array([
        M[0, 0].real, M[1, 1].real, M[2, 2].real,
        M[0, 1].real, M[0, 1].imag,
        M[0, 2].real, M[0, 2].imag,
        M[1, 2].real, M[1, 2].imag,
    ], dtype=float)


def hmat9(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(PAIRS):
        M[i, j] = v[3 + 2 * k] + 1j * v[4 + 2 * k]
        M[j, i] = np.conj(M[i, j])
    return M


def rvec6(M):
    M = np.asarray(M)
    return np.array([
        M[0, 0].real, M[1, 1].real, M[2, 2].real,
        M[0, 1].real, M[0, 2].real, M[1, 2].real,
    ], dtype=float)


def rmat6(v):
    M = np.zeros((3, 3), dtype=float)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    M[0, 1] = M[1, 0] = v[3]
    M[0, 2] = M[2, 0] = v[4]
    M[1, 2] = M[2, 1] = v[5]
    return M


def plane_basis_c(a):
    _, _, vh = np.linalg.svd(np.asarray(a, dtype=complex).conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def plane_basis_r(a):
    ar = np.asarray(a, dtype=float).real
    _, _, vh = np.linalg.svd(ar[None, :])
    return np.array([vh[1], vh[2]]).T


def block_matrix9(U):
    u1, u2 = U[:, 0], U[:, 1]
    o11 = np.outer(u1, u1.conj())
    o22 = np.outer(u2, u2.conj())
    o12 = np.outer(u1, u2.conj())
    o21 = np.outer(u2, u1.conj())
    cols = [(o11 + o22) / 2, (o11 - o22) / 2, (o12 + o21) / 2, (1j * o12 - 1j * o21) / 2]
    return np.array([hvec9(c) for c in cols]).T


def block_matrix6(U):
    u1, u2 = U[:, 0].real, U[:, 1].real
    o11 = np.outer(u1, u1)
    o22 = np.outer(u2, u2)
    o12 = np.outer(u1, u2)
    cols = [(o11 + o22) / 2, (o11 - o22) / 2, (o12 + o12.T) / 2]
    return np.array([rvec6(c) for c in cols]).T


def _dedupe_fast(vecs, tol=1e-9):
    """Deduplicate normalized complex 3-vectors using quantized hash + exact check."""
    out = []
    buckets = {}
    for v in vecs:
        if v is None:
            continue
        # Canonical phase: first entry with |z| > 1e-4 made positive real
        vc = v
        for z in vc:
            if abs(z) > 1e-4:
                vc = vc * (abs(z) / z)
                break
        key = tuple(int(round(x * 1e4)) for x in (vc[0].real, vc[0].imag, vc[1].real, vc[1].imag, vc[2].real, vc[2].imag))
        dup = False
        # Check neighboring hash keys? Simpler: exact check in same + coarse bucket if needed.
        # Coarse check against out when small; hash when large.
        if key in buckets:
            for idx in buckets[key]:
                if abs(abs(np.vdot(vc, out[idx])) - 1.0) < tol:
                    dup = True
                    break
        if not dup:
            # Verify against all out using vectorized dot if out not huge
            if out:
                # only fallback check if near boundary of rounding bin
                near_b = any(abs(x * 1e4 - round(x * 1e4)) > 0.45 for x in (vc[0].real, vc[0].imag, vc[1].real, vc[1].imag, vc[2].real, vc[2].imag))
                near_z = any(1e-7 < abs(z) <= 2e-4 for z in v)
                if near_b or near_z:
                    for u in out:
                        if abs(abs(np.vdot(vc, u)) - 1.0) < tol:
                            dup = True
                            break
        if not dup:
            idx = len(out)
            out.append(vc)
            buckets.setdefault(key, []).append(idx)
    return out


def compute_minimal_rayset_masks(settings_ridx, max_total=None):
    """Compute exact inclusion-minimal ray-set bitmasks hitting every setting.
    Splits settings into ray-sharing connected components for speed.
    Returns (masks, total_count); if max_total is given and product exceeds
    max_total, returns (None, total_count)."""
    r_count = {}
    for s in settings_ridx:
        for r in s:
            r_count[r] = r_count.get(r, 0) + 1
    shared_s = [tuple(s) for s in settings_ridx if any(r_count[r] > 1 for r in s)]
    disj_s = [tuple(s) for s in settings_ridx if all(r_count[r] == 1 for r in s)]

    comps = []
    rem = list(shared_s)
    while rem:
        comp = [rem.pop(0)]
        cset = set(comp[0])
        changed = True
        while changed:
            changed = False
            for s in list(rem):
                if cset.intersection(s):
                    comp.append(s)
                    cset.update(s)
                    rem.remove(s)
                    changed = True
        comps.append(comp)

    comp_masks = []
    for comp in comps:
        # Order by most-shared rays first to keep intermediate sets small
        comp_ord = sorted(comp, key=lambda s: (-sum(r_count[r] for r in s), len(s)))
        cur = {0}
        for s in comp_ord:
            sbits = 0
            for r in s:
                sbits |= 1 << r
            nxt = set()
            for m in cur:
                if m & sbits:
                    nxt.add(m)
                else:
                    for r in s:
                        nxt.add(m | (1 << r))
            by_p = {}
            for m in nxt:
                by_p.setdefault(m.bit_count(), []).append(m)
            kept = []
            for p in sorted(by_p):
                for m in by_p[p]:
                    if not any((k & m) == k for k in kept):
                        kept.append(m)
            cur = set(kept)
        comp_masks.append(sorted(cur, key=lambda x: (x.bit_count(), x)))

    total = 1
    for cm in comp_masks:
        total *= len(cm)
    for s in disj_s:
        total *= len(s)
    if max_total is not None and total > max_total:
        return None, total

    masks = [0]
    for cm in comp_masks:
        masks = [a | b for a in masks for b in cm]
    for s in disj_s:
        rbs = [1 << r for r in s]
        masks = [a | rb for a in masks for rb in rbs]
    return masks, total


def sample_minimal_rayset_masks(settings_ridx, n_sample, seed=0, include_smallest=True):
    """Return a list of distinct inclusion-minimal ray-set bitmasks (up to n_sample)
    without materializing the entire Cartesian product when total is large."""
    r_count = {}
    for s in settings_ridx:
        for r in s:
            r_count[r] = r_count.get(r, 0) + 1
    shared_s = [tuple(s) for s in settings_ridx if any(r_count[r] > 1 for r in s)]
    disj_s = [tuple(s) for s in settings_ridx if all(r_count[r] == 1 for r in s)]

    comps = []
    rem = list(shared_s)
    while rem:
        comp = [rem.pop(0)]
        cset = set(comp[0])
        changed = True
        while changed:
            changed = False
            for s in list(rem):
                if cset.intersection(s):
                    comp.append(s)
                    cset.update(s)
                    rem.remove(s)
                    changed = True
        comps.append(comp)

    factors = []
    for comp in comps:
        cm, _ = compute_minimal_rayset_masks(comp)
        factors.append(cm)
    for s in disj_s:
        factors.append([1 << r for r in s])

    total = 1
    for f in factors:
        total *= len(f)
    if total <= n_sample:
        masks = [0]
        for f in factors:
            masks = [a | b for a in masks for b in f]
        return masks, total, True

    rng = random.Random(seed)
    chosen = set()
    out = []
    if include_smallest:
        # Take biased draws towards smallest ray-set elements of each factor
        n_small = min(n_sample // 3, total)
        small_factors = [f[:min(len(f), 12)] for f in factors]
        for _ in range(n_small * 8):
            if len(out) >= n_small:
                break
            m = 0
            for f in small_factors:
                m |= f[rng.randrange(len(f))]
            if m not in chosen:
                chosen.add(m)
                out.append(m)
    for _ in range(n_sample * 15):
        if len(out) >= n_sample:
            break
        m = 0
        for f in factors:
            m |= f[rng.randrange(len(f))]
        if m not in chosen:
            chosen.add(m)
            out.append(m)
    return out, total, False


def build_generators(distinct_rays, tol=1e-9):
    """Compute (lines, line_inc_masks) for all distinct ray pairs in distinct_rays."""
    nr = len(distinct_rays)
    R = np.array(distinct_rays, dtype=complex)
    # All pairwise cross products
    cands = []
    for i in range(nr):
        ai = R[i]
        for j in range(i + 1, nr):
            c = np.conj(np.cross(ai, R[j]))
            nm = np.linalg.norm(c)
            if nm > 1e-11:
                cands.append(c / nm)
    lines = _dedupe_fast(cands, tol=tol)
    if lines:
        L = np.array(lines, dtype=complex)
        orth = np.abs(L.conj() @ R.T) < tol
        line_inc = []
        for li in range(len(lines)):
            bm = 0
            for r in np.nonzero(orth[li])[0]:
                bm |= 1 << int(r)
            line_inc.append(bm)
    else:
        line_inc = []
    return lines, line_inc


class MinConfig:
    """Configuration over a list of ray-set bitmasks (either ALL inclusion-minimal
    ray sets, or a subset S when is_complete=False). Always builds generators from
    ALL distinct rays of the configuration so C(T) is exact for every T subseteq words."""

    def __init__(self, ray_vecs, settings_ridx, rset_masks=None, is_complete=True, tol=1e-9,
                 precomp_gens=None):
        self.tol = tol
        self.distinct = [normalize(v) for v in ray_vecs]
        self.nr = len(self.distinct)
        self.settings = [tuple(s) for s in settings_ridx]
        self.m = len(self.settings)
        self.is_real = all(np.max(np.abs(v.imag)) < 1e-12 for v in self.distinct)
        if rset_masks is None:
            rset_masks, total = compute_minimal_rayset_masks(self.settings)
            self.total_min_raysets = total
            self.is_complete = True
        else:
            self.rset_masks = list(rset_masks)
            self.is_complete = is_complete
            self.total_min_raysets = len(rset_masks) if is_complete else None
        self.rset_masks = list(rset_masks)
        self.nw = len(self.rset_masks)
        self.words = self.rset_masks
        self.ALL = (1 << self.nw) - 1

        if precomp_gens is None:
            self.lines, self.line_inc = build_generators(self.distinct, tol=tol)
        else:
            self.lines, self.line_inc = precomp_gens
        self.nl = len(self.lines)
        self.ng = self.nl + self.nr

        # Per-ray word bitmask
        self.ray_wmask = [0] * self.nr
        for wi, rm in enumerate(self.rset_masks):
            bit = 1 << wi
            x = rm
            while x:
                lb = x & -x
                self.ray_wmask[lb.bit_length() - 1] |= bit
                x ^= lb

        self.gen_masks = []
        for inc in self.line_inc:
            hm = 0
            x = inc
            while x:
                lb = x & -x
                hm |= self.ray_wmask[lb.bit_length() - 1]
                x ^= lb
            self.gen_masks.append(hm)
        for r in range(self.nr):
            self.gen_masks.append(self.ray_wmask[r])

        # Generator incidence masks over rays (useful for fast elig(rm))
        self.gen_inc = list(self.line_inc) + [1 << r for r in range(self.nr)]
        # Precompute per-ray eligible generator bitmask!
        self.ray_elig = [0] * self.nr
        for g, inc in enumerate(self.gen_inc):
            gb = 1 << g
            x = inc
            while x:
                lb = x & -x
                self.ray_elig[lb.bit_length() - 1] |= gb
                x ^= lb

    def elig_word(self, wi):
        """Bitmask of generators orthogonal to at least one ray in word wi."""
        e = 0
        x = self.rset_masks[wi]
        re = self.ray_elig
        while x:
            lb = x & -x
            e |= re[lb.bit_length() - 1]
            x ^= lb
        return e

    def rep_word(self, wi):
        """Return a genuine full outcome tuple (o_0, ..., o_{m-1}) whose ray set
        is contained in (hence equals, when minimal) self.rset_masks[wi]."""
        rm = self.rset_masks[wi]
        out = []
        for s in self.settings:
            hit = next((o for o, r in enumerate(s) if (rm >> r) & 1), None)
            if hit is None:
                raise RuntimeError("ray-set mask failed to hit setting")
            out.append(hit)
        return tuple(out)

    def hit_mask_vec(self, v):
        hm = 0
        for r, a in enumerate(self.distinct):
            if is_orth(a, v, self.tol):
                hm |= self.ray_wmask[r]
        return hm

    def proj_masks(self, include_type_iii=True, max_iii_lines=180):
        """Projective (orthonormal-basis) columns at G = I/3 from special lines
        and planes (types i, ii, iii, iv of evaluator.Config). Always attainable
        at G = I/3; for G != I/3 MUST be filtered with filter_seeds=True."""
        S = self.lines
        n = self.nl
        hit = self.gen_masks[:n]
        out = set()
        if n > 0:
            Sm = np.array(S, dtype=complex)
            orthm = np.abs(Sm.conj() @ Sm.T) < self.tol
            for i in range(n):
                js = np.nonzero(orthm[i, i + 1:])[0] + (i + 1)
                for j in js:
                    j = int(j)
                    t = perp(S[i], S[j])
                    if t is None:
                        continue
                    m = hit[i] & hit[j] & self.hit_mask_vec(t)
                    if m:
                        out.add(m)
        if include_type_iii and n <= max_iii_lines:
            R = np.array(self.distinct, dtype=complex)
            for i in range(n):
                r = S[i]
                hi = hit[i]
                for ri in range(self.nr):
                    a = R[ri]
                    if abs(abs(np.vdot(a, r)) - 1.0) < self.tol:
                        continue
                    v2 = np.conj(np.cross(r, a))
                    n2 = np.linalg.norm(v2)
                    if n2 < 1e-11:
                        continue
                    v2 /= n2
                    v3 = np.conj(np.cross(r, v2))
                    n3 = np.linalg.norm(v3)
                    if n3 < 1e-11:
                        continue
                    v3 /= n3
                    m = hi & self.hit_mask_vec(v2) & self.hit_mask_vec(v3)
                    if m:
                        out.add(m)
        # type (iv)
        for ri, a in enumerate(self.distinct):
            m = self.ray_wmask[ri] & self.hit_mask_vec(a)
            if m:
                out.add(m)
        return maximal_masks(list(out))

    def from_lib(lib_name, idx, max_total=None, sample_n=None, seed=0):
        rays, bases = load_lib(lib_name)
        used = sorted({r for b in idx for r in bases[b]})
        rmap = {r: i for i, r in enumerate(used)}
        rvecs = [rays[r] for r in used]
        sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]
        if sample_n is not None:
            masks, total, complete = sample_minimal_rayset_masks(sridx, sample_n, seed=seed)
            mc = MinConfig(rvecs, sridx, rset_masks=masks, is_complete=complete)
            mc.total_min_raysets = total
            return mc
        masks, total = compute_minimal_rayset_masks(sridx, max_total=max_total)
        if masks is None:
            return None, total
        return MinConfig(rvecs, sridx, rset_masks=masks, is_complete=True)

    from_lib = staticmethod(from_lib)


class FastCone:
    """SOCP feasibility oracle for G in cone(E), supporting both 6-dim real
    symmetric mode (exact for real rays + real symmetric G) and 9-dim complex
    Hermitian mode. Also caches answers and checks single-word K(w) membership."""

    def __init__(self, MC, G=None, tol=1e-9, force_complex=False):
        self.MC = MC
        self.C = MC
        self.lines = MC.lines
        self.nl = MC.nl
        self.nr = MC.nr
        self.masks = MC.gen_masks
        self.tol = tol
        if G is None:
            G = np.eye(3, dtype=complex)
        G = np.asarray(G, dtype=complex)
        G = (G + G.conj().T) / 2.0
        self.Gfix = 3.0 * G / np.trace(G).real
        self.real_mode = (not force_complex) and MC.is_real and (np.max(np.abs(self.Gfix.imag)) < 1e-12)
        if self.real_mode:
            self.dim = 6
            self.soc_d = 3
            self.dw = DW6
            self.gvec = rvec6(self.Gfix)
            self.lines_use = [np.asarray(v.real / np.linalg.norm(v.real), dtype=float) for v in self.lines]
            self.planes = [plane_basis_r(a) for a in MC.distinct]
            self.Lvec = [rvec6(np.outer(v, v)) for v in self.lines_use]
            self.Pmat = [block_matrix6(U) for U in self.planes]
        else:
            self.dim = 9
            self.soc_d = 4
            self.dw = DW9
            self.gvec = hvec9(self.Gfix)
            self.lines_use = self.lines
            self.planes = [plane_basis_c(a) for a in MC.distinct]
            self.Lvec = [hvec9(np.outer(v, v.conj())) for v in self.lines]
            self.Pmat = [block_matrix9(U) for U in self.planes]
        self.Lmat = np.array(self.Lvec, dtype=float).T if self.nl else np.zeros((self.dim, 0))
        self.cache = {}
        self.nsolve = 0

    def in_K(self, rset_mask):
        """Test G in K(w) = sum_{r in w} PSD(r^perp)."""
        E = rset_mask << self.nl
        return self.feasible(E)

    def feasible(self, E):
        res = self.cache.get(E)
        if res is not None:
            return res
        if E == 0:
            self.cache[E] = False
            return False
        nl = self.nl
        line_bits = E & ((1 << nl) - 1)
        plane_bits = E >> nl
        Ls, Ps = [], []
        x = line_bits
        while x:
            lb = x & -x
            Ls.append(lb.bit_length() - 1)
            x ^= lb
        x = plane_bits
        while x:
            lb = x & -x
            Ps.append(lb.bit_length() - 1)
            x ^= lb
        nL, nP = len(Ls), len(Ps)
        if nP == 0 and nL < 3:
            self.cache[E] = False
            return False
        if nP == 1 and nL == 0:
            self.cache[E] = False
            return False
        # Fast rank check when total vectors small
        if nL + 2 * nP <= 12:
            span = [self.lines_use[g] for g in Ls] + [self.planes[p][:, k] for p in Ps for k in (0, 1)]
            if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
                self.cache[E] = False
                return False
        ok = self._solve(Ls, Ps)
        self.cache[E] = ok
        return ok

    def _solve(self, Ls, Ps, return_dual=False):
        nL, nP = len(Ls), len(Ps)
        d = self.dim
        sd = self.soc_d
        nvar = nL + sd * nP
        rows, cols, vals = [], [], []
        for q, g in enumerate(Ls):
            lv = self.Lvec[g]
            for i in range(d):
                if lv[i] != 0.0:
                    rows.append(i)
                    cols.append(q)
                    vals.append(lv[i])
        for q, p in enumerate(Ps):
            Bm = self.Pmat[p]
            c0 = nL + sd * q
            for i in range(d):
                for j in range(sd):
                    v = Bm[i, j]
                    if v != 0.0:
                        rows.append(i)
                        cols.append(c0 + j)
                        vals.append(v)
        b = list(self.gvec)
        r = d
        cones = [clarabel.ZeroConeT(d)]
        if nL:
            for q in range(nL):
                rows.append(r + q)
                cols.append(q)
                vals.append(-1.0)
                b.append(0.0)
            r += nL
            cones.append(clarabel.NonnegativeConeT(nL))
        for q in range(nP):
            c0 = nL + sd * q
            for j in range(sd):
                rows.append(r + j)
                cols.append(c0 + j)
                vals.append(-1.0)
                b.append(0.0)
            r += sd
            cones.append(clarabel.SecondOrderConeT(sd))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 120
        st.tol_gap_abs = self.tol
        st.tol_gap_rel = self.tol
        st.tol_feas = self.tol
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
        self.nsolve += 1
        status = str(sol.status).split(".")[-1]
        ok = status in SOLVED
        if not return_dual:
            return ok
        if ok:
            return True, None
        z = np.array(sol.z[:d])
        # Clarabel Farkas dual satisfies b^T z < 0, A^T z in dual cone => z . vec(gen) >= 0
        hv = z / self.dw
        H = rmat6(hv) if self.real_mode else hmat9(hv)
        if np.trace(H @ self.Gfix).real > 0:
            H = -H
        return False, H

    def dual_separator(self, E):
        """Return (feasible, H) where if infeasible, H is Hermitian (or real sym)
        with tr(H G) < 0 and H >= 0 on all lines and planes of E (numerical)."""
        nl = self.nl
        Ls = [g for g in range(nl) if (E >> g) & 1]
        Ps = [p for p in range(self.nr) if (E >> (nl + p)) & 1]
        return self._solve(Ls, Ps, return_dual=True)

    def word_margin_dual(self, rset_mask):
        """Return (val, H) minimizing tr(H G) over H in K(w)^*, ||sqrt(dw)*h||_2 <= 1."""
        Ps = [r for r in range(self.nr) if (rset_mask >> r) & 1]
        d = self.dim
        sd = self.soc_d
        rows, cols, vals, b = [], [], [], []
        r = 0
        cones = []
        for p in Ps:
            Bm = self.Pmat[p]  # d x sd: tr(H * (U Y U^dag)) = (dw * h)^T Bm y = (Bm^T diag(dw) h) . y
            # Y >= 0 iff y in SOC(sd) (self-dual!), so U^dag H U >= 0 iff Bm^T diag(dw) h in SOC(sd)!
            M = Bm.T * self.dw[None, :]  # sd x d
            for i in range(sd):
                for k in range(d):
                    if M[i, k] != 0.0:
                        rows.append(r + i)
                        cols.append(k)
                        vals.append(-M[i, k])
                b.append(0.0)
            r += sd
            cones.append(clarabel.SecondOrderConeT(sd))
        b.append(1.0)
        r += 1
        sq = np.sqrt(self.dw)
        for k in range(d):
            rows.append(r + k)
            cols.append(k)
            vals.append(-sq[k])
            b.append(0.0)
        r += d
        cones.append(clarabel.SecondOrderConeT(d + 1))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, d))
        q = self.dw * self.gvec
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 150
        sol = clarabel.DefaultSolver(sp.csc_matrix((d, d)), q, A, np.array(b), cones, st).solve()
        hv = np.array(sol.x)
        H = rmat6(hv) if self.real_mode else hmat9(hv)
        return float(sol.obj_val), H


def lp_dual_highs(masks, nbits, ipm=False):
    """Solve fractional set-cover LP min sum x : A x >= 1, x >= 0 via HiGHS."""
    starts = [0]
    index = []
    for mk in masks:
        x = mk
        while x:
            low = x & -x
            index.append(low.bit_length() - 1)
            x ^= low
        starts.append(len(index))
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    if ipm:
        h.setOptionValue("solver", "ipm")
        h.setOptionValue("run_crossover", "off")
    lp = highspy.HighsLp()
    n = len(masks)
    lp.num_col_ = n
    lp.num_row_ = nbits
    lp.col_cost_ = np.ones(n, dtype=float)
    lp.col_lower_ = np.zeros(n, dtype=float)
    lp.col_upper_ = np.full(n, highspy.kHighsInf, dtype=float)
    lp.row_lower_ = np.ones(nbits, dtype=float)
    lp.row_upper_ = np.full(nbits, highspy.kHighsInf, dtype=float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = np.array(starts, dtype=np.int32)
    lp.a_matrix_.index_ = np.array(index, dtype=np.int32)
    lp.a_matrix_.value_ = np.ones(len(index), dtype=float)
    h.passModel(lp)
    h.run()
    sol = h.getSolution()
    mu = np.maximum(np.array(sol.row_dual, dtype=float), 0.0)
    val = float(h.getInfo().objective_function_value)
    return val, mu


def closure_mask(MC, E):
    clo = MC.ALL
    gm = MC.gen_masks
    x = E
    while x:
        lb = x & -x
        clo &= gm[lb.bit_length() - 1]
        x ^= lb
    return clo


def col_elig(MC, mask):
    E = 0
    for g, mk in enumerate(MC.gen_masks):
        if (mask & mk) == mask:
            E |= 1 << g
    return E


def price_best_first(MC, mu, cone, node_budget=30000, deadline=None, max_collect=0, stop_w=None):
    """Best-first branch-and-bound for max mu(T) over cone-feasible word sets T.
    Returns (best, bestT, U, nodes, exact, collected). U >= max mu(T) always.
    If stop_w is given, may NOT tighten U below stop_w, wait: only breaks early
    when U <= stop_w (meaning Farley LB = sum(mu)/U already achieved!)."""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    if not words:
        return 0.0, None, 0.0, 0, True, []
    elig = [MC.elig_word(w) for w in words]
    wmu = [float(mu[w]) for w in words]
    n = len(words)
    allE = (1 << MC.ng) - 1
    best = 0.0
    bestT = None
    collected = []
    heap = [(-sum(wmu), 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True, collected
        if stop_w is not None and b < stop_w and best < stop_w:
            # Upper bound b < stop_w guarantees Farley LB = sum(mu)/b > sum(mu)/stop_w!
            return best, bestT, b, nodes, False, collected
        nodes += 1
        if nodes > node_budget or (deadline is not None and time.time() > deadline):
            return best, bestT, max(best, b), nodes, False, collected
        for q in range(pos, n):
            E2 = E & elig[q]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + wmu[q]
            T2 = T + (words[q],)
            if max_collect and wT2 > 1.0 + 1e-6 and len(collected) < max_collect:
                collected.append((wT2, E2))
            if wT2 > best:
                best = wT2
                bestT = (T2, E2)
            rest = 0.0
            for q2 in range(q + 1, n):
                if E2 & elig[q2]:
                    rest += wmu[q2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True, collected


def run_cg(MC, cone, init_cols=None, seed_proj=False, filter_seeds=False,
           stop_lb=None, seconds=60.0, max_iter=150, node_budget=30000,
           multi_col=4, use_ipm=False, check_singletons=True):
    """Column generation with Farley lower bounds and early stopping when
    best_lb > stop_lb. Always returns best_mu (valid dual giving best_lb) when
    possible.

    SAFETY: if check_singletons=True and a word in the dual support is itself
    infeasible (G not in K(w)), returns dead_word immediately instead of a bogus
    restricted-master LP value (HANDOFF.md §6).
    """
    nb = MC.nw
    seeds = list(init_cols or [])
    if seed_proj:
        seeds += MC.proj_masks()
    nseed0 = len(seeds)
    if filter_seeds:
        seeds = [c for c in seeds if cone.feasible(col_elig(MC, c))]
    cols = maximal_masks([1 << i for i in range(nb)] + seeds)

    t0 = time.time()
    deadline = t0 + seconds
    best_lb = 0.0
    best_mu_info = None
    val = None
    complete = False
    iters = 0
    last_mu = None

    for it in range(max_iter):
        if time.time() > deadline:
            break
        iters = it + 1
        val, mu = lp_dual_highs(cols, nb, ipm=(use_ipm and it < max_iter - 1))
        last_mu = mu
        # Dual feasibility normalization guard: ensure every master col has weight <= 1
        msum = float(mu.sum())
        if check_singletons:
            nz = np.nonzero(mu > 1e-9)[0]
            for wi in nz:
                if not cone.in_K(MC.rset_masks[int(wi)]):
                    return {
                        "status": "dead",
                        "dead_word_idx": int(wi),
                        "dead_word": list(MC.rep_word(int(wi))),
                        "best_lb": float("inf"),
                        "lp_restricted": None,
                        "complete": True,
                        "iters": iters,
                        "nsolve": cone.nsolve,
                        "time": round(time.time() - t0, 3),
                        "cols": cols,
                        "n_seeds": nseed0,
                        "n_seeds_feasible": len(seeds),
                    }
        stop_w = (msum / (stop_lb + 1e-5)) if (stop_lb is not None and msum > stop_lb + 1e-5) else None
        best, bestT, U, nodes, exact, collected = price_best_first(
            MC, mu, cone, node_budget=node_budget, deadline=deadline,
            max_collect=multi_col * 3 if multi_col > 1 else 0,
            stop_w=stop_w,
        )
        lb = float(msum / max(1.0, U)) if U > 0 else float("inf")
        if lb > best_lb:
            best_lb = lb
            supp = [(int(i), float(mu[i])) for i in np.nonzero(mu > 1e-9)[0]]
            best_mu_info = {"sum": msum, "U": float(U), "lb": lb, "supp": supp}
        if exact and best <= 1.0 + 1e-7:
            if use_ipm:
                # Re-solve with simplex to get clean exact vertex dual
                val, mu = lp_dual_highs(cols, nb, ipm=False)
                last_mu = mu
                best2, bestT2, U2, _, exact2, _ = price_best_first(MC, mu, cone, node_budget=node_budget, deadline=deadline)
                if exact2 and best2 <= 1.0 + 1e-7:
                    complete = True
                    best_lb = max(best_lb, float(val))
                    break
                best, bestT = best2, bestT2
            else:
                complete = True
                best_lb = max(best_lb, float(val))
                break
        if stop_lb is not None and best_lb > stop_lb + 1e-5:
            break
        added = []
        seen_E = set()
        if bestT is not None and best > 1.0 + 1e-7:
            added.append(closure_mask(MC, bestT[1]))
            seen_E.add(bestT[1])
        if multi_col > 1 and collected:
            collected.sort(key=lambda t: -t[0])
            for _, E2 in collected:
                if E2 not in seen_E:
                    added.append(closure_mask(MC, E2))
                    seen_E.add(E2)
                    if len(added) >= multi_col:
                        break
        if not added:
            break
        old_n = len(cols)
        cols = maximal_masks(cols + added)
        if len(cols) == old_n and all(a in cols for a in added):
            break

    return {
        "status": "complete" if complete else ("stopped_lb" if (stop_lb is not None and best_lb > stop_lb + 1e-5) else "incomplete"),
        "lp_restricted": None if val is None else float(val),
        "best_lb": float(best_lb),
        "complete": bool(complete),
        "iters": iters,
        "nsolve": cone.nsolve,
        "time": round(time.time() - t0, 3),
        "cols": cols,
        "last_mu": last_mu,
        "best_mu": best_mu_info,
        "n_seeds": nseed0,
        "n_seeds_feasible": len(seeds),
    }


def tight_sets_and_splits(MC, cone, mu, K, tol=1e-7, cap=50):
    """Complementary slackness test (matching review/slack.py) on MinConfig."""
    supp = [int(i) for i in range(len(mu)) if mu[i] > 1e-9]
    words = sorted(supp, key=lambda i: -mu[i])
    elig = {w: MC.elig_word(w) for w in words}
    tight = []
    top = [0.0]

    def rec(pos, T, wT, E):
        if wT > top[0]:
            top[0] = wT
        if wT >= 1.0 - tol:
            tight.append((frozenset(T), E))
        rest = sum(mu[w] for w in words[pos:] if E & elig[w])
        if wT + rest < 1.0 - tol:
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            rec(q + 1, T + [w], wT + mu[w], E2)

    rec(0, [], 0.0, (1 << MC.ng) - 1)

    found = set()

    def srec(rem, chosen):
        if not rem:
            found.add(tuple(sorted(chosen)))
            return
        if len(chosen) == K or len(found) > cap:
            return
        w = min(rem)
        for i, (t, _E) in enumerate(tight):
            if w in t and t <= rem:
                srec(rem - t, chosen + [i])

    srec(frozenset(supp), [])
    return supp, tight, float(top[0]), sorted(found)


def extend_splits(MC, cone, tight, parts, time_limit=120.0):
    """Try extending each dual-support split to cover ALL words in MC."""
    results = []
    for pi, part in enumerate(parts):
        Es = [tight[i][1] for i in part]
        clos = [closure_mask(MC, E) for E in Es]
        un = MC.ALL
        for c in clos:
            un &= ~c
        U = []
        x = un
        while x:
            lb = x & -x
            U.append(lb.bit_length() - 1)
            x ^= lb
        eU = {w: MC.elig_word(w) for w in U}
        opts = {w: [j for j in range(len(Es)) if (Es[j] & eU[w]) and cone.feasible(Es[j] & eU[w])] for w in U}
        dead = [w for w in U if not opts[w]]
        if dead:
            results.append({"split": pi, "uncovered": len(U), "dead": len(dead), "status": "killed_immediate"})
            continue
        order = sorted(U, key=lambda w: len(opts[w]))
        t0 = time.time()
        nodes = [0]
        found = [None]

        def assign(pos, Ecur):
            nodes[0] += 1
            if found[0] is not None or time.time() - t0 > time_limit:
                return
            while pos < len(order) and any((Ecur[j] & ~eU[order[pos]]) == 0 for j in range(len(Ecur))):
                pos += 1
            if pos == len(order):
                found[0] = list(Ecur)
                return
            w = order[pos]
            for j in opts[w]:
                E2 = Ecur[j] & eU[w]
                if E2 and cone.feasible(E2):
                    En = list(Ecur)
                    En[j] = E2
                    assign(pos + 1, En)
                    if found[0] is not None:
                        return

        sys.setrecursionlimit(max(sys.getrecursionlimit(), len(order) + 2000))
        assign(0, list(Es))
        timed_out = (found[0] is None) and (time.time() - t0 > time_limit)
        results.append({
            "split": pi,
            "uncovered": len(U),
            "dead": 0,
            "nodes": nodes[0],
            "sec": round(time.time() - t0, 2),
            "status": "FOUND" if found[0] is not None else ("timeout" if timed_out else "killed_dfs"),
            "E": found[0],
        })
        if found[0] is not None:
            break
    return results


def find_clique(MC, cone, pool_idx, target_k, budget=100000):
    """Search for a pairwise-incompatible clique of size >= target_k among pool_idx."""
    pool = list(pool_idx)
    eligs = [MC.elig_word(w) for w in pool]
    n = len(pool)
    adj = [set() for _ in range(n)]
    for i in range(n):
        ei = eligs[i]
        for j in range(i + 1, n):
            if not cone.feasible(ei & eligs[j]):
                adj[i].add(j)
                adj[j].add(i)
    order = sorted(range(n), key=lambda u: -len(adj[u]))
    best = []
    cnt = [0]

    def expand(R, P):
        cnt[0] += 1
        if cnt[0] > budget:
            raise StopIteration
        nonlocal best
        if len(R) > len(best):
            best = list(R)
            if len(best) >= target_k:
                raise StopIteration
        if len(R) + len(P) <= len(best):
            return
        for v in list(P):
            if len(R) + len(P) <= len(best):
                return
            expand(R + [v], [u for u in P if u in adj[v]])
            P = [u for u in P if u != v]

    try:
        expand([], order)
    except StopIteration:
        pass
    return [pool[i] for i in best]


def check_in_W(MC, G, tol=1e-9):
    """Return (in_W, first_dead_idx) checking EVERY ray-set mask in MC."""
    cone = FastCone(MC, G=G, tol=tol)
    for wi, rm in enumerate(MC.rset_masks):
        if not cone.in_K(rm):
            return False, wi
    return True, None


def solve_W_active(MC, objective_D=None, init_words=None, max_rounds=40, batch_add=12,
                   tol=1e-9, force_complex=False):
    """Active-set SOCP over ALL words in MC: maximizes tr(D G) over G in W (tr G = 1),
    or finds a feasible G in W when objective_D is None.
    Uses 6-dim real symmetric mode automatically when MC.is_real and D is real symmetric."""
    real_mode = (not force_complex) and MC.is_real and (
        objective_D is None or np.max(np.abs(np.asarray(objective_D).imag)) < 1e-12
    )
    d = 6 if real_mode else 9
    sd = 3 if real_mode else 4
    dw = DW6 if real_mode else DW9
    Pmat = [block_matrix6(plane_basis_r(a)) if real_mode else block_matrix9(plane_basis_c(a))
            for a in MC.distinct]

    if init_words is None:
        # start with up to 24 smallest minimal ray sets
        order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        active = list(order[:min(24, MC.nw)])
    else:
        active = list(init_words)
    active_set = set(active)

    def _solve_sub(wlist):
        # variables: g (d), then for each word wi and each ray r in word wi, y (sd)
        word_rays = []
        tot_blocks = 0
        for wi in wlist:
            rm = MC.rset_masks[wi]
            rs = []
            x = rm
            while x:
                lb = x & -x
                rs.append(lb.bit_length() - 1)
                x ^= lb
            word_rays.append(rs)
            tot_blocks += len(rs)
        nvar = d + sd * tot_blocks
        rows, cols, vals, b = [], [], [], []
        r = 0
        # tr(G) = 1
        for k in range(3):
            rows.append(r); cols.append(k); vals.append(1.0)
        b.append(1.0)
        r += 1
        blk = 0
        for rs in word_rays:
            for ri in rs:
                Bm = Pmat[ri]
                c0 = d + sd * blk
                for i in range(d):
                    for j in range(sd):
                        v = Bm[i, j]
                        if v != 0.0:
                            rows.append(r + i); cols.append(c0 + j); vals.append(v)
                blk += 1
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0)
                b.append(0.0)
            r += d
        nzero = r
        cones = [clarabel.ZeroConeT(nzero)]
        for bi in range(tot_blocks):
            c0 = d + sd * bi
            for j in range(sd):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0)
                b.append(0.0)
            r += sd
            cones.append(clarabel.SecondOrderConeT(sd))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        q = np.zeros(nvar)
        if objective_D is not None:
            dv = rvec6(objective_D) if real_mode else hvec9(objective_D)
            q[:d] = -(dw * dv)
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 200
        st.tol_gap_abs = tol
        st.tol_gap_rel = tol
        st.tol_feas = tol
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st).solve()
        status = str(sol.status).split(".")[-1]
        if status not in SOLVED:
            return False, None, None, status
        gv = np.array(sol.x[:d])
        G = rmat6(gv).astype(complex) if real_mode else hmat9(gv)
        val = float(-sol.obj_val) if objective_D is not None else 0.0
        return True, G, val, status

    for rnd in range(max_rounds):
        ok, G, val, status = _solve_sub(active)
        if not ok:
            return {"feasible": False, "status": status, "rounds": rnd + 1, "active": active}
        # Note: G in K(w) for nonempty w automatically implies G PSD! Double check eigenvalues.
        cone = FastCone(MC, G=G, tol=tol, force_complex=not real_mode)
        viol = []
        for wi in range(MC.nw):
            if wi in active_set:
                continue
            if not cone.in_K(MC.rset_masks[wi]):
                viol.append(wi)
                if len(viol) >= batch_add:
                    break
        if not viol:
            # Verify PSD
            ev = np.linalg.eigvalsh((G + G.conj().T) / 2.0)
            return {
                "feasible": True,
                "status": status,
                "G": G,
                "value": val,
                "min_eig": float(ev[0]),
                "rounds": rnd + 1,
                "active": active,
            }
        for wi in viol:
            active.append(wi)
            active_set.add(wi)
    return {"feasible": None, "status": "max_rounds", "rounds": max_rounds, "active": active}


def map_W_supports(MC, tol=1e-9, check_imag=False):
    """Compute diagonal and off-diagonal support bounds of W for MC (real or complex)."""
    dirs = []
    for i in range(3):
        M = np.zeros((3, 3), dtype=complex); M[i, i] = 1.0
        dirs.append((f"G{i}{i}_max", M))
        dirs.append((f"G{i}{i}_min", -M))
    for i, j in PAIRS:
        Mr = np.zeros((3, 3), dtype=complex); Mr[i, j] = Mr[j, i] = 0.5
        dirs.append((f"ReG{i}{j}_max", Mr))
        dirs.append((f"ReG{i}{j}_min", -Mr))
        if not MC.is_real or check_imag:
            Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 0.5j; Mi[j, i] = -0.5j
            dirs.append((f"ImG{i}{j}_max", Mi))
            dirs.append((f"ImG{i}{j}_min", -Mi))
    out = {}
    samples = []
    shared_active = None
    for name, D in dirs:
        r = solve_W_active(MC, objective_D=D, init_words=shared_active, tol=tol, force_complex=check_imag)
        if not r["feasible"]:
            return {"empty": True, "at": name, "status": r["status"]}
        shared_active = r["active"]
        sign = -1.0 if name.endswith("_min") else 1.0
        out[name] = sign * r["value"]
        samples.append((name, r["G"]))
    return {"empty": False, "supports": out, "samples": samples, "n_active": len(shared_active), "active": list(shared_active)}
