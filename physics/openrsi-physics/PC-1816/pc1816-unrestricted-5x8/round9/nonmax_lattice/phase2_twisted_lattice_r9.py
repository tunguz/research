#!/usr/bin/env python3
"""Round 9 Phase 2: Start from a small rational non-maximal state G FIRST,
then build twisted (Q_G-orthogonal) vs standard (I-orthogonal) integer lattices
across Z^3, Z[i]^3, Z[omega]^3, and Z[sqrt(2)]^3!

Exact coordinate equivalence (proved & verified algebraically):
  For Hermitian PD rational G (Tr G = 1) with integer Q_G proportional to G^{-1}
  (Q_G * G = c * I_3, c > 0), changing coordinates a_tilde = G^{1/2} a and
  F_tilde_{y,b} = G^{-1/2} G_{y,b} G^{-1/2} gives:
    - Alice ONB condition:  a_i^dag a_j = 0  <=>  a_tilde_i^dag Q_G a_tilde_j = 0
    - Bob completeness:     sum_b G_{y,b} = G <=> sum_b F_tilde_{y,b} = I_3
    - Born zero condition:  a^dag G_{y,b} a = 0 <=> a_tilde^dag F_tilde_{y,b} a_tilde = 0
    - Rank-1 Bob ONB B*:    b_j*^dag b_k* = 0 (standard I) and a_tilde^dag b* = 0!

Runs:
  1. Mandatory positive controls:
     - Coordinate-transform identity (physical G vs tilde I_3 agreement on words & LP)
     - Exact 90/243 single-Bob-basis kill witnesses (diag(4,3,2)/9 and nondiag M5(1/2))
     - At G = (1,1,1): Cabello 5x9 (Zw3), F7 7x7 (Zw3), Peres-33 7x7 (Zsqrt2_3), Real 5x11 (Z3)
  2. Systematic twisted-lattice enumeration & game hunt across:
     - 12 diagonal rational states: (4,3,2), (5,4,3), (5,3,3), (3,2,2), (2,2,1),
       (7,5,4), (6,5,4), (5,4,2), (4,4,3), (3,3,2), (5,5,3), (6,4,3)
     - 3 non-diagonal rational states: M5(1/2), M5(1/3), coupled3
     - 4 rings: Z3, Zi3, Zw3, Zsqrt2_3
     - m = 4 non-Hesse viability test (testing W != empty at G != I_3/3!)
     - m = 5, 6, 7 & reversed m = 8..11: BOTH standard-lattice projective Bob MILP
       AND arbitrary finite complex Bob POVM CG (run_cg_rigorous + MILP in tilde coords)!

Concurrency strictly <= 5 processes (OMP/OPENBLAS/VECLIB/MKL_NUM_THREADS=1).
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)
SQRT3 = math.sqrt(3.0)
OMEGA_C = complex(-0.5, SQRT3 / 2.0)


# ==================== EXACT RING ARITHMETIC (4 RINGS) ====================

class RingZ:
    name = "Z3"
    is_real = True
    zero = 0

    @staticmethod
    def add(x, y): return x + y
    @staticmethod
    def sub(x, y): return x - y
    @staticmethod
    def cj(x): return x
    @staticmethod
    def mul(x, y): return x * y
    @staticmethod
    def scale(k, x): return k * x
    @staticmethod
    def norm2_int(x): return x * x
    @staticmethod
    def to_c(x): return complex(float(x), 0.0)

    @staticmethod
    def canon(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        if g == 0:
            return None
        v = (v[0] // g, v[1] // g, v[2] // g)
        for c in v:
            if c != 0:
                return (-v[0], -v[1], -v[2]) if c < 0 else v
        return None

    @staticmethod
    def vec_size(v):
        return max(abs(v[0]), abs(v[1]), abs(v[2]))

    @staticmethod
    def base_rays(max_abs=3, max_n2=14):
        rays = set()
        for v in itertools.product(range(-max_abs, max_abs + 1), repeat=3):
            n2 = v[0]*v[0] + v[1]*v[1] + v[2]*v[2]
            if 0 < n2 <= max_n2:
                cv = RingZ.canon(v)
                if cv is not None:
                    rays.add(cv)
        return sorted(rays)


class RingZi:
    name = "Zi3"
    is_real = False
    zero = (0, 0)

    @staticmethod
    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    @staticmethod
    def sub(x, y): return (x[0] - y[0], x[1] - y[1])
    @staticmethod
    def cj(x): return (x[0], -x[1])
    @staticmethod
    def mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    @staticmethod
    def scale(k, x): return (k * x[0], k * x[1])
    @staticmethod
    def norm2_int(x): return x[0]*x[0] + x[1]*x[1]
    @staticmethod
    def to_c(x): return complex(float(x[0]), float(x[1]))

    @staticmethod
    def canon(v):
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g == 0:
            return None
        v = tuple((a // g, b // g) for a, b in v)
        while all((a + b) % 2 == 0 for a, b in v):
            v = tuple(((a + b) // 2, (b - a) // 2) for a, b in v)
        # Rotate by unit in {1, -1, i, -i} so first nonzero entry has a > 0, b >= 0
        for a, b in v:
            if a != 0 or b != 0:
                if a > 0 and b >= 0:
                    u = (1, 0)
                elif a <= 0 and b > 0:
                    u = (0, -1)
                elif a < 0 and b <= 0:
                    u = (-1, 0)
                else:
                    u = (0, 1)
                return tuple(RingZi.mul(u, c) for c in v)
        return None

    @staticmethod
    def vec_size(v):
        return max(c[0]*c[0] + c[1]*c[1] for c in v)

    @staticmethod
    def base_rays(max_n2=6):
        # Includes all gauss2 entries {0, +-1, +-i, +-1+-i} plus {+-2, +-2i} with total norm2 <= max_n2
        vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1),
                (2, 0), (-2, 0), (0, 2), (0, -2)]
        rays = set()
        for v in itertools.product(vals, repeat=3):
            n2 = sum(c[0]*c[0] + c[1]*c[1] for c in v)
            if 0 < n2 <= max_n2:
                cv = RingZi.canon(v)
                if cv is not None:
                    rays.add(cv)
        return sorted(rays)


class RingZw:
    name = "Zw3"
    is_real = False
    zero = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))

    @staticmethod
    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    @staticmethod
    def sub(x, y): return (x[0] - y[0], x[1] - y[1])
    @staticmethod
    def cj(x): return (x[0] - x[1], -x[1])
    @staticmethod
    def mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    @staticmethod
    def scale(k, x): return (k * x[0], k * x[1])
    @staticmethod
    def norm2_int(x): return x[0]*x[0] - x[0]*x[1] + x[1]*x[1]
    @staticmethod
    def to_c(x): return complex(x[0] - 0.5 * x[1], 0.5 * SQRT3 * x[1])

    @staticmethod
    def canon(v):
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g == 0:
            return None
        v = tuple((a // g, b // g) for a, b in v)
        while all((a + b) % 3 == 0 for a, b in v):
            v = tuple(((2 * a - b) // 3, (a + b) // 3) for a, b in v)
        best = None
        for u in RingZw.units:
            w = tuple(RingZw.mul(u, c) for c in v)
            k = 0 if w[0] != (0, 0) else (1 if w[1] != (0, 0) else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]

    @staticmethod
    def vec_size(v):
        return max(RingZw.norm2_int(c) for c in v)

    @staticmethod
    def base_rays(max_n2=5):
        # All E57 entries (0 + 6 units) + norm-3 (1-w, ...) + norm-4 (+-2, ...)
        vals = [(0, 0)] + list(RingZw.units) + [
            (1, -1), (-1, 1), (2, 1), (-2, -1), (1, 2), (-1, -2),
            (2, 0), (-2, 0), (0, 2), (0, -2), (2, 2), (-2, -2),
        ]
        rays = set()
        for v in itertools.product(vals, repeat=3):
            n2 = sum(RingZw.norm2_int(c) for c in v)
            if 0 < n2 <= max_n2:
                cv = RingZw.canon(v)
                if cv is not None:
                    rays.add(cv)
        return sorted(rays)


class RingZ2:
    name = "Zsqrt2_3"
    is_real = True
    zero = (0, 0)

    @staticmethod
    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    @staticmethod
    def sub(x, y): return (x[0] - y[0], x[1] - y[1])
    @staticmethod
    def cj(x): return x
    @staticmethod
    def mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    @staticmethod
    def scale(k, x): return (k * x[0], k * x[1])
    @staticmethod
    def to_c(x): return complex(x[0] + x[1] * S2, 0.0)

    @staticmethod
    def gt0(x):
        a, b = x
        if a == 0 and b == 0: return False
        if a >= 0 and b >= 0: return True
        if a <= 0 and b <= 0: return False
        return (a * a > 2 * b * b) if a > 0 else (2 * b * b > a * a)

    @staticmethod
    def canon(v):
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g == 0:
            return None
        v = tuple((a // g, b // g) for a, b in v)
        while all(a % 2 == 0 for a, _ in v):
            v = tuple((b, a // 2) for a, b in v)
        for c in v:
            if c != (0, 0):
                if not RingZ2.gt0(c):
                    return tuple((-a, -b) for a, b in v)
                return v
        return None

    @staticmethod
    def vec_size(v):
        return max(a*a + 2*b*b for a, b in v)

    @staticmethod
    def base_rays(max_n2=6):
        # Contains all Peres-33 entries (0, +-1, +-sqrt2) plus +-2, +-1+-sqrt2;
        # deduplicate exact projective rays (mod Z[sqrt(2)]* units like 1+sqrt(2)!) keeping smallest rep!
        vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0),
                (1, 1), (1, -1), (-1, 1), (-1, -1)]
        cands = []
        for v in itertools.product(vals, repeat=3):
            n2 = sum(a*a + 2*b*b for a, b in v)
            if 0 < n2 <= max_n2:
                cv = RingZ2.canon(v)
                if cv is not None:
                    cands.append((n2, cv))
        cands.sort()
        rays = []
        r_np = []
        for _, cv in cands:
            vn = np.array([cv[0][0] + cv[0][1]*S2, cv[1][0] + cv[1][1]*S2, cv[2][0] + cv[2][1]*S2], dtype=float)
            vn /= np.linalg.norm(vn)
            # Fast float check + exact cross-product verification
            dup = False
            for idx_r, rn in enumerate(r_np):
                if abs(float(np.dot(vn, rn))) > 1.0 - 1e-9:
                    u = rays[idx_r]
                    c0 = RingZ2.sub(RingZ2.mul(u[1], cv[2]), RingZ2.mul(u[2], cv[1]))
                    c1 = RingZ2.sub(RingZ2.mul(u[2], cv[0]), RingZ2.mul(u[0], cv[2]))
                    c2 = RingZ2.sub(RingZ2.mul(u[0], cv[1]), RingZ2.mul(u[1], cv[0]))
                    if c0 == (0, 0) and c1 == (0, 0) and c2 == (0, 0):
                        dup = True; break
            if not dup:
                rays.append(cv); r_np.append(vn)
        return sorted(rays)


RINGS = {"Z3": RingZ, "Zi3": RingZi, "Zw3": RingZw, "Zsqrt2_3": RingZ2}


def r_sdot(R, u, v):
    """Standard Hermitian dot u^dag v."""
    return R.add(R.add(R.mul(R.cj(u[0]), v[0]), R.mul(R.cj(u[1]), v[1])), R.mul(R.cj(u[2]), v[2]))


def r_qvec(R, Q, v):
    """Q * v for integer 3x3 matrix Q."""
    out = []
    for i in range(3):
        s = R.zero
        for j in range(3):
            if Q[i][j] != 0:
                s = R.add(s, R.scale(Q[i][j], v[j]))
        out.append(s)
    return tuple(out)


def r_qdot(R, u, v, Q):
    """u^dag Q v."""
    qv = r_qvec(R, Q, v)
    return r_sdot(R, u, qv)


def r_cross_conj(R, x, y):
    """conj(x x y) so that w^dag x = 0 and w^dag y = 0."""
    c0 = R.sub(R.mul(x[1], y[2]), R.mul(x[2], y[1]))
    c1 = R.sub(R.mul(x[2], y[0]), R.mul(x[0], y[2]))
    c2 = R.sub(R.mul(x[0], y[1]), R.mul(x[1], y[0]))
    return (R.cj(c0), R.cj(c1), R.cj(c2))


def r_vec_to_np(R, v):
    a = np.array([R.to_c(c) for c in v], dtype=complex)
    return a / np.linalg.norm(a)


def make_state_spec(name, G_num, G_den):
    """Build exact state spec with integer Q_G proportional to G^{-1} (Q_G * G = c * I_3)."""
    G_f = np.array(G_num, dtype=float) / float(G_den)
    ev = np.linalg.eigvalsh(G_f)[::-1]
    s = np.sqrt(np.maximum(ev, 0.0))
    assert ev[-1] > 1e-9, f"{name} not PD"
    heron_gap = float(s[1] + s[2] - s[0])
    assert heron_gap > 1e-9, f"{name} fails Heron"
    # Exact adjugate of G_num
    M = G_num
    adj = [
        [M[1][1]*M[2][2] - M[1][2]*M[2][1], -(M[0][1]*M[2][2] - M[0][2]*M[2][1]), M[0][1]*M[1][2] - M[0][2]*M[1][1]],
        [-(M[1][0]*M[2][2] - M[1][2]*M[2][0]), M[0][0]*M[2][2] - M[0][2]*M[2][0], -(M[0][0]*M[1][2] - M[0][2]*M[1][0])],
        [M[1][0]*M[2][1] - M[1][1]*M[2][0], -(M[0][0]*M[2][1] - M[0][1]*M[2][0]), M[0][0]*M[1][1] - M[0][1]*M[1][0]],
    ]
    g = 0
    for r in adj:
        for x in r:
            g = math.gcd(g, abs(x))
    Q_G = [[x // g for x in r] for r in adj]
    # Check Q_G * G_num == c * I_3 with c > 0
    c0 = sum(Q_G[0][k] * M[k][0] for k in range(3))
    if c0 < 0:
        Q_G = [[-x for x in r] for r in Q_G]
        c0 = -c0
    for i in range(3):
        for j in range(3):
            assert sum(Q_G[i][k] * M[k][j] for k in range(3)) == (c0 if i == j else 0)
    tr_g2 = Fraction(sum(M[i][j]*M[j][i] for i in range(3) for j in range(3)), G_den * G_den)
    return {
        "name": name, "G_num": G_num, "G_den": G_den, "Q_G": Q_G,
        "eig": [round(float(x), 6) for x in ev],
        "tr_G2_frac": f"{tr_g2.numerator}/{tr_g2.denominator}",
        "tr_G2": round(float(tr_g2), 6),
        "heron_gap": round(heron_gap, 6),
    }


def build_twisted_and_std_bases(R, Q_G, base_rays, max_comp_size, max_twisted_bases=400, std_bases_cache=None):
    """Enumerate standard I-ONBs (from base_rays) and twisted Q_G-ONBs (all pairs in base_rays
    plus exact Q_G-orthogonal completions up to max_comp_size, AND skew-resonant completions
    from standard Bob ONBs!)."""
    # Standard I-ONBs (using exact ring orthogonality!)
    if std_bases_cache is None:
        nr = len(base_rays)
        r_np = np.array([r_vec_to_np(R, v) for v in base_rays], dtype=complex)
        orth = np.abs(r_np.conj() @ r_np.T) < 1e-9
        std_set = set()
        for i in range(nr):
            nbrs = np.nonzero(orth[i, i + 1:])[0] + (i + 1)
            for idx_a in range(len(nbrs)):
                j = int(nbrs[idx_a])
                for idx_b in range(idx_a + 1, len(nbrs)):
                    k = int(nbrs[idx_b])
                    if orth[j, k]:
                        # Confirm exact ring orthogonality!
                        vi, vj, vk = base_rays[i], base_rays[j], base_rays[k]
                        if r_sdot(R, vi, vj) == R.zero and r_sdot(R, vi, vk) == R.zero and r_sdot(R, vj, vk) == R.zero:
                            std_set.add(tuple(sorted((vi, vj, vk))))
        std_bases = sorted(std_set)
    else:
        std_bases = std_bases_cache

    # Twisted Q_G-ONBs: fast float prefilter on u^dag Q_G v == 0 then EXACT ring check + completion!
    Q_f = np.array(Q_G, dtype=float)
    r_np = np.array([r_vec_to_np(R, v) for v in base_rays], dtype=complex)
    nr = len(base_rays)
    q_gram = np.abs(r_np.conj() @ Q_f @ r_np.T)
    # Normalize each row/col by diag(r^dag Q r)
    qn = np.sqrt(np.real(np.sum(r_np.conj() * (r_np @ Q_f.T), axis=1)))
    q_orth = (q_gram / np.outer(qn, qn)) < 1e-9

    # Also build skew-resonant rays (G * b for every standard Bob ray b!)
    G_f_inv = np.linalg.inv(Q_f)
    # Integer multiple of Q_G^{-1} is just G_num (adj(Q_G)!)
    det_Q = int(round(np.linalg.det(Q_f)))
    adj_Q = [[int(round(G_f_inv[i, j] * det_Q)) for j in range(3)] for i in range(3)]
    g_adj = 0
    for row in adj_Q:
        for x in row: g_adj = math.gcd(g_adj, abs(x))
    adj_Q = [[x // g_adj for x in row] for row in adj_Q]

    twisted_set = set()
    # 1. Exact Q_G-orthogonal triples completely inside base_rays (highest priority!)
    in_box_bases = set()
    for i in range(nr):
        nbrs = np.nonzero(q_orth[i, i + 1:])[0] + (i + 1)
        for idx_a in range(len(nbrs)):
            j = int(nbrs[idx_a])
            for idx_b in range(idx_a + 1, len(nbrs)):
                k = int(nbrs[idx_b])
                if q_orth[j, k]:
                    vi, vj, vk = base_rays[i], base_rays[j], base_rays[k]
                    if r_qdot(R, vi, vj, Q_G) == R.zero and r_qdot(R, vi, vk, Q_G) == R.zero and r_qdot(R, vj, vk, Q_G) == R.zero:
                        bt = tuple(sorted((vi, vj, vk)))
                        in_box_bases.add(bt)
                        twisted_set.add(bt)

    # 2. Exact skew-resonant completions: for every std Bob ONB (b0, b1, b2), try
    #    pair (G b_i, b_j) when (G b_i)^dag Q_G b_j = b_i^dag b_j == 0 -> gives z=5 or z=4!
    skew_res_bases = set()
    for b_trip in std_bases:
        for i in range(3):
            for j in range(3):
                if i == j: continue
                bi, bj = b_trip[i], b_trip[j]
                gbi = R.canon(r_qvec(R, adj_Q, bi))
                if gbi is None or R.vec_size(gbi) > max_comp_size:
                    continue
                if r_qdot(R, gbi, bj, Q_G) == R.zero:
                    w = R.canon(r_cross_conj(R, r_qvec(R, Q_G, gbi), r_qvec(R, Q_G, bj)))
                    if w is not None and R.vec_size(w) <= max_comp_size:
                        if r_qdot(R, gbi, w, Q_G) == R.zero and r_qdot(R, bj, w, Q_G) == R.zero:
                            bt = tuple(sorted((gbi, bj, w)))
                            skew_res_bases.add(bt)
                            twisted_set.add(bt)

    # 3. Exact Q_G-completions of all Q_G-orthogonal pairs in base_rays up to max_comp_size
    if len(twisted_set) < max_twisted_bases:
        comp_cands = []
        for i in range(nr):
            nbrs = np.nonzero(q_orth[i, i + 1:])[0] + (i + 1)
            for j in nbrs:
                vi, vj = base_rays[i], base_rays[int(j)]
                if r_qdot(R, vi, vj, Q_G) != R.zero:
                    continue
                w = R.canon(r_cross_conj(R, r_qvec(R, Q_G, vi), r_qvec(R, Q_G, vj)))
                if w is None:
                    continue
                sz = R.vec_size(w)
                if sz <= max_comp_size:
                    bt = tuple(sorted((vi, vj, w)))
                    if bt not in twisted_set:
                        comp_cands.append((sz, max(R.vec_size(vi), R.vec_size(vj)), bt))
        comp_cands.sort()
        for _, _, bt in comp_cands:
            if len(twisted_set) >= max_twisted_bases:
                break
            twisted_set.add(bt)

    # Deduplicate twisted & std bases by exact projective ray classes (crucial for Z[sqrt(2)] units!)
    def dedup_ray_list(ray_list):
        out = []; r_np_l = []; mapping = {}
        for v in sorted(ray_list, key=lambda x: (R.vec_size(x), x)):
            vn = r_vec_to_np(R, v)
            hit = None
            for k, rn in enumerate(r_np_l):
                if abs(np.vdot(vn, rn)) > 1.0 - 1e-9:
                    # Confirm exact collinearity: cross(u, v) == 0
                    u = out[k]
                    c0 = R.sub(R.mul(u[1], v[2]), R.mul(u[2], v[1]))
                    c1 = R.sub(R.mul(u[2], v[0]), R.mul(u[0], v[2]))
                    c2 = R.sub(R.mul(u[0], v[1]), R.mul(u[1], v[0]))
                    if c0 == R.zero and c1 == R.zero and c2 == R.zero:
                        hit = k; break
            if hit is None:
                hit = len(out); out.append(v); r_np_l.append(vn)
            mapping[v] = hit
        return out, np.array(r_np_l, dtype=complex) if out else np.zeros((0, 3), complex), mapping

    t_rays, t_np, t_r2i = dedup_ray_list({v for bas in twisted_set for v in bas})
    tb_dedup = {}
    for bas in sorted(twisted_set):
        bi_t = tuple(sorted(t_r2i[v] for v in bas))
        if len(set(bi_t)) == 3 and bi_t not in tb_dedup:
            tb_dedup[bi_t] = tuple(t_rays[i] for i in bi_t)
    t_bidx = sorted(tb_dedup.keys())
    twisted_bases = [tb_dedup[k] for k in t_bidx]

    b_rays, b_np, b_r2i = dedup_ray_list({v for bas in std_bases for v in bas})
    bb_dedup = {}
    for bas in sorted(std_bases):
        bi_t = tuple(sorted(b_r2i[v] for v in bas))
        if len(set(bi_t)) == 3 and bi_t not in bb_dedup:
            bb_dedup[bi_t] = tuple(b_rays[i] for i in bi_t)
    b_bidx = sorted(bb_dedup.keys())
    std_bases = [bb_dedup[k] for k in b_bidx]

    # Exact orthogonality matrix between t_rays and b_rays (float prefilter + exact ring verify on hits!)
    if len(t_rays) and len(b_rays):
        tb_hit = np.abs(t_np.conj() @ b_np.T) < 1e-9
        # Verify hits exact!
        ti_arr, bi_arr = np.nonzero(tb_hit)
        for ti, bi in zip(ti_arr.tolist(), bi_arr.tolist()):
            if r_sdot(R, t_rays[ti], b_rays[bi]) != R.zero:
                tb_hit[ti, bi] = False
        Z = np.zeros((len(twisted_bases), len(std_bases)), dtype=int)
        for ai, ab in enumerate(t_bidx):
            sub = tb_hit[list(ab), :]  # 3 x nb_rays
            for bi, bb in enumerate(b_bidx):
                Z[ai, bi] = int(sub[:, list(bb)].sum())
    else:
        tb_hit = np.zeros((len(t_rays), len(b_rays)), dtype=bool)
        Z = np.zeros((len(twisted_bases), len(std_bases)), dtype=int)

    return {
        "t_rays": t_rays, "t_bidx": t_bidx, "t_np": t_np, "n_in_box": len(in_box_bases),
        "n_skew_res": len(skew_res_bases),
        "b_rays": b_rays, "b_bidx": b_bidx, "b_np": b_np,
        "tb_hit": tb_hit, "Z": Z, "twisted_bases": twisted_bases, "std_bases": std_bases,
    }


def eval_std_bob_covers(lat, a_idxs):
    """Given twisted-Alice basis indices a_idxs (size m), compute exact word-kill masks
    for every standard Bob ONB in lat['std_bases'] (and exact projective-lattice MILP)."""
    m = len(a_idxs)
    t_bidx = lat["t_bidx"]
    b_bidx = lat["b_bidx"]
    tb_hit = lat["tb_hit"]
    a_rays = [t_bidx[a] for a in a_idxs]
    words = list(itertools.product(range(3), repeat=m))
    nw = len(words)
    # Precompute for each Bob ray br which Alice words have >= 1 ray orthogonal to br
    nb_rays = len(lat["b_rays"])
    # For each (x, o), bitmask of Bob rays hitting a_rays[x][o]
    br_word_mask = [0] * nb_rays
    # Vectorized via numpy!
    # W_hit[br, wi] = True iff some x has tb_hit[a_rays[x][w[x]], br]
    # Fast loop over b_rays (only ~40-150 rays)
    w_arr = np.array(words, dtype=int)  # nw x m
    ar_arr = np.array(a_rays, dtype=int)  # m x 3
    w_ray_idx = ar_arr[np.arange(m)[None, :], w_arr]  # nw x m
    # For each Bob basis, compute 3 booleans over nw words
    bob_masks = []
    max_kill = 0
    best_bi = -1
    for bi, bb in enumerate(b_bidx):
        ok = np.ones(nw, dtype=bool)
        for br in bb:
            ok &= np.any(tb_hit[w_ray_idx, br], axis=1)
        k = int(ok.sum())
        if k > 0:
            if k > max_kill:
                max_kill = k; best_bi = bi
            # Convert bool array to python int bitmask
            bm = 0
            for wi in np.nonzero(ok)[0].tolist():
                bm |= 1 << wi
            bob_masks.append((bi, k, bm))
    # Check union coverage by all std Bob ONBs
    u_mask = 0
    for _, _, bm in bob_masks:
        u_mask |= bm
    all_w = (1 << nw) - 1
    uncov = (all_w & ~u_mask).bit_count()
    milp_k = None
    if uncov == 0:
        uniq_m = COV.maximal_masks([bm for _, _, bm in bob_masks])
        milp_k, _ = COV.milp_min_cover(uniq_m, nw, time_limit=8.0)
    return {
        "nw": nw, "max_single_bob_kill": max_kill, "best_bob_idx": best_bi,
        "n_active_std_bobs": len(bob_masks), "std_bob_uncovered": uncov, "std_bob_milp": milp_k,
    }


def eval_twisted_alice_tuple(lat, a_idxs, is_real_ring, run_general_povm=True, time_cg=8.0):
    """Evaluate a twisted-Alice tuple a_idxs at G (via exact tilde -> I_3 equivalence!):
      - Check exact G in W_A (in tilde coords: I_3 in K(w) for all minimal raysets!)
      - If viable: run standard-lattice Bob MILP + arbitrary complex Bob POVM CG + MILP!
    """
    m = len(a_idxs)
    tgt = 44 // m
    t_bidx = lat["t_bidx"]
    t_np = lat["t_np"]
    sgr = [t_bidx[a] for a in a_idxs]
    used = sorted({r for s in sgr for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    rv = [t_np[r] for r in used]
    sr = [tuple(g2l[r] for r in s) for s in sgr]

    max_ex = 3000 if m <= 7 else 2500
    masks, tot = E.compute_minimal_rayset_masks(sr, max_total=max_ex)
    comp = masks is not None
    if not comp:
        _mc0 = E.MinConfig(rv, sr, rset_masks=[sum(1 << s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        hard = RK.build_hard_pool(rv, sr, lines, linc, n_pool=320, seed=sum(a_idxs) * 11 + m)
        rs_s = E.sample_minimal_rayset_masks(sr, 120, seed=sum(a_idxs) + m, include_smallest=True)
        sm = rs_s[0] if isinstance(rs_s, tuple) else rs_s
        masks = list(dict.fromkeys(list(hard) + list(sm)))
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=False, precomp_gens=(lines, linc))
    else:
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=True)

    # Check I_3 in W_tilde (= G in W_A!)
    cone = E.FastCone(MC, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC.is_real))
    dead_w = None
    for wi in range(MC.nw):
        if not cone.in_K(MC.rset_masks[wi]):
            dead_w = list(MC.rep_word(wi))
            break
    if dead_w is not None:
        return {
            "a_idxs": list(a_idxs), "m": m, "target": tgt, "nr": MC.nr, "nl": MC.nl,
            "nw": MC.nw, "comp": comp, "viable_at_G": False, "dead_word": dead_w,
            "alarm_44": False, "alarm_48_real": False,
        }

    # Viable at G!! Check standard-lattice Bob covers (for m <= 6 exact 3^m)
    bob_info = eval_std_bob_covers(lat, a_idxs) if m <= 6 else None
    out = {
        "a_idxs": list(a_idxs), "m": m, "target": tgt, "nr": MC.nr, "nl": MC.nl,
        "nw": MC.nw, "comp": comp, "viable_at_G": True,
        "std_bob": bob_info,
    }
    if not run_general_povm:
        out["alarm_44"] = False
        out["alarm_48_real"] = False
        return out

    # General arbitrary finite complex Bob POVM bound at G (exact in tilde coords at I_3!)
    el = [MC.elig_word(i) for i in range(MC.nw)]
    oe = sorted(range(MC.nw), key=lambda i: el[i].bit_count())
    hp = list(dict.fromkeys(oe[:65] + oe[65:min(MC.nw, 440):max(1, min(MC.nw, 440) // 45)]))[:110]
    tgt_real = 48 // m if is_real_ring else tgt
    req_k = max(tgt, tgt_real)

    cl = E.find_clique(MC, cone, hp, req_k + 1, budget=40000)
    if len(cl) >= req_k + 1:
        out.update({"povm_status": "excluded_clique", "best_lb": float(len(cl)), "lp_restricted": None,
                    "alarm_44": False, "alarm_48_real": False})
        return out

    # Fast direct K-partition refutation BEFORE slow CG
    seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 7 - len(cl))]
    ok_k, S_k, nd_k = RK.refute_kpart(MC, cone, K=tgt, seed_wis=seeds, max_steps=40, node_cap=15000, time_cap=2.5)
    a44 = not ok_k
    if ok_k:
        out["kpart_refuted_tgt"] = {"K": tgt, "n_S": len(S_k), "nodes": nd_k}
    if is_real_ring:
        if tgt_real == tgt:
            a48 = a44
        else:
            ok_r, S_r, nd_r = RK.refute_kpart(MC, cone, K=tgt_real, seed_wis=seeds, max_steps=40, node_cap=15000, time_cap=2.5)
            a48 = not ok_r
            if ok_r:
                out["kpart_refuted_real"] = {"K": tgt_real, "n_S": len(S_r), "nodes": nd_r}
    else:
        a48 = False

    if not a44 and not a48:
        out.update({
            "povm_status": f"excluded_{req_k}part", "best_lb": float(req_k + 1),
            "lp_restricted": None, "cg_complete": False,
            "alarm_44": False, "alarm_48_real": False,
        })
        return out

    # Only run full Farley CG if K-partition did NOT already exclude!
    pm = MC.proj_masks(include_type_iii=(m <= 6))
    rc = C.run_cg_rigorous(
        MC, cone, init_cols=pm, filter_seeds=True,
        stop_lb=req_k + 0.02, seconds=time_cg, max_iter=50, node_budget=15000, mu_cut=1e-9,
    )
    lb = float(rc["best_lb"])
    lp = float(rc["lp_restricted"]) if rc["lp_restricted"] is not None else None
    if a44 and lb > tgt + 1e-4:
        a44 = False
    if a48 and lb > tgt_real + 1e-4:
        a48 = False
    out.update({
        "povm_status": "alarm" if (a44 or a48) else "excluded_cg",
        "best_lb": round(lb, 6), "lp_restricted": round(lp, 6) if lp is not None else None,
        "cg_complete": rc["status"] == "complete",
        "alarm_44": a44, "alarm_48_real": a48,
    })
    return out


def run_positive_controls():
    """Mandatory Phase 2 positive controls:
    1. Exact tilde <-> physical equivalence on G = diag(4,3,2)/9 & M5(1/2) (90/243 witnesses + LP agreement)
    2. G = (1,1,1) recovery of Cabello 5x9 (Zw3), F7 7x7 (Zw3), Peres-33 7x7 (Zsqrt2_3), Real 5x11 (Z3).
    """
    t0 = time.time()
    ctrl = {}

    # Control 1: Exact tilde <-> physical equivalence at diag(4,3,2)/9 and M5(1/2)
    def verify_tilde_vs_phys(name, G_num, G_den, Q_G, alice_tilde_int, bob_star_int):
        G_f = np.array(G_num, dtype=float) / float(G_den)
        # Compute G^{1/2} and G^{-1/2} via eigendecomposition
        ev, U = np.linalg.eigh(G_f)
        G_half = U @ np.diag(np.sqrt(ev)) @ U.T
        G_mhalf = U @ np.diag(1.0 / np.sqrt(ev)) @ U.T
        # Physical Alice vectors a_i = G^{-1/2} a_tilde_i / norm
        phys_s = []
        tilde_s = []
        for bas in alice_tilde_int:
            pb = []; tb = []
            for v in bas:
                vt = np.array(v, dtype=complex)
                tb.append(vt / np.linalg.norm(vt))
                vp = G_mhalf @ vt
                pb.append(vp / np.linalg.norm(vp))
            # Check physical ONB orthonormality!
            M_p = np.column_stack(pb)
            err_onb = float(np.max(np.abs(M_p.conj().T @ M_p - np.eye(3))))
            assert err_onb < 1e-13, f"{name} physical ONB err={err_onb}"
            phys_s.append(pb); tilde_s.append(tb)
        # Check physical vs tilde Born zeros against bob_star_int
        bob_u = [np.array(b, dtype=complex) / np.linalg.norm(b) for b in bob_star_int]
        max_born_diff = 0.0
        for x in range(5):
            for a in range(3):
                for b in range(3):
                    # Exact identity: (a^dag G^{1/2} b*)^2 * (a_tilde^dag G^{-1} a_tilde) == (a_tilde^dag b*)^2
                    vt = np.array(alice_tilde_int[x][a], dtype=complex)
                    lhs = abs(np.vdot(phys_s[x][a], G_half @ bob_u[b])) ** 2 * float(np.real(vt.conj() @ np.linalg.inv(G_f) @ vt))
                    rhs = abs(np.vdot(vt, bob_u[b])) ** 2
                    max_born_diff = max(max_born_diff, abs(lhs - rhs))
        # Build MinConfig in BOTH physical (at G) and tilde (at I_3) and compare every word's in_K(w)!
        def to_mc(sets):
            dv = []; sr = []
            for s in sets:
                cur = []
                for v in s:
                    hit = next((k for k, u in enumerate(dv) if abs(np.vdot(u, v)) > 1.0 - 1e-10), None)
                    if hit is None:
                        hit = len(dv); dv.append(v)
                    cur.append(hit)
                sr.append(tuple(cur))
            return E.MinConfig(dv, sr, is_complete=True, tol=1e-9)
        mc_p = to_mc(phys_s); mc_t = to_mc(tilde_s)
        co_p = E.FastCone(mc_p, G=G_f * 3.0, tol=1e-9, force_complex=False)
        co_t = E.FastCone(mc_t, G=np.eye(3), tol=1e-9, force_complex=False)
        assert mc_p.nw == mc_t.nw == 243
        in_p = [co_p.in_K(mc_p.rset_masks[i]) for i in range(mc_p.nw)]
        in_t = [co_t.in_K(mc_t.rset_masks[i]) for i in range(mc_t.nw)]
        assert in_p == in_t, f"{name} physical vs tilde in_K mismatch!"
        killed = sum(1 for w in itertools.product(range(3), repeat=5)
                     if all(any(sum(alice_tilde_int[x][w[x]][k]*bob_star_int[b][k] for k in range(3)) == 0
                                for x in range(5)) for b in range(3)))
        assert killed == 90
        return {
            "G_num": G_num, "G_den": G_den, "Q_G": Q_G,
            "alice_tilde": alice_tilde_int, "bob_star": bob_star_int,
            "killed_of_243": killed, "max_born_identity_err": max_born_diff,
            "phys_vs_tilde_243_inK_exact_match": True, "n_inK_words": sum(in_t),
        }

    def comp_q(v0, v1, Q):
        qv0 = [sum(Q[i][j]*v0[j] for j in range(3)) for i in range(3)]
        qv1 = [sum(Q[i][j]*v1[j] for j in range(3)) for i in range(3)]
        v2 = (qv0[1]*qv1[2]-qv0[2]*qv1[1], qv0[2]*qv1[0]-qv0[0]*qv1[2], qv0[0]*qv1[1]-qv0[1]*qv1[0])
        g = math.gcd(abs(v2[0]), math.gcd(abs(v2[1]), abs(v2[2])))
        return [list(v0), list(v1), [x // g for x in v2]]

    Q_A = [[3,0,0],[0,4,0],[0,0,6]]
    ctrl["twisted_90_diag432"] = verify_tilde_vs_phys(
        "diag432", [[4,0,0],[0,3,0],[0,0,2]], 9, Q_A,
        [[[2,0,1],[0,1,0],[1,0,-1]], comp_q((1,0,2),(4,1,-1),Q_A), comp_q((1,0,-2),(4,1,1),Q_A),
         comp_q((1,1,1),(2,-3,1),Q_A), comp_q((1,2,1),(4,-3,2),Q_A)],
        [[1,0,1],[0,1,0],[1,0,-1]],
    )
    Q_B = [[4,-2,0],[-2,5,0],[0,0,4]]
    ctrl["twisted_90_nondiag_M5"] = verify_tilde_vs_phys(
        "M5_12", [[5,2,0],[2,4,0],[0,0,4]], 13, Q_B,
        [[[5,2,0],[0,1,0],[0,0,1]], comp_q((1,0,1),(1,4,1),Q_B), comp_q((1,0,-1),(1,4,-1),Q_B),
         comp_q((1,1,0),(3,-2,1),Q_B), comp_q((1,-1,0),(7,6,1),Q_B)],
        [[1,0,0],[0,1,0],[0,0,1]],
    )

    # Control 2: G = (1,1,1) lattice recovery of Cabello 5x9 (Zw3), F7 7x7 (Zw3), Peres-33 7x7 (Zsqrt2_3), Real 5x11 (Z3)
    I3_Q = [[1,0,0],[0,1,0],[0,0,1]]
    # (a) Zw3: Cabello 5x9 & F7 7x7
    G57 = C.GlobalE57()
    zw_rays = RingZw.base_rays(max_n2=3)  # exact E57!
    assert len(zw_rays) == 57
    lat_zw = build_twisted_and_std_bases(RingZw, I3_Q, zw_rays, max_comp_size=1, max_twisted_bases=100)
    assert len(lat_zw["twisted_bases"]) == 22 and len(lat_zw["std_bases"]) == 22
    # Match E57 bases [0,10,13,18,21] (Cabello-5) and [0,10,11,12,13,14,15]? Let's match exact rays!
    def match_bases(lat, vec_bases):
        t_np = lat["t_np"]; t_bidx = lat["t_bidx"]
        out = []
        for vb in vec_bases:
            rset = frozenset(int(np.argmax([abs(np.vdot(u, v / np.linalg.norm(v))) for u in t_np])) for v in vb)
            bi = next(i for i, tb in enumerate(t_bidx) if frozenset(tb) == rset)
            out.append(bi)
        return out

    cab5_idx = match_bases(lat_zw, [[G57.rays_c[r] for r in G57.bases[b]] for b in (0, 10, 13, 18, 21)])
    cab5_bob = eval_std_bob_covers(lat_zw, cab5_idx)
    cab5_sgr = [lat_zw["t_bidx"][a] for a in cab5_idx]
    cab5_u = sorted({r for s in cab5_sgr for r in s})
    cab5_g2l = {r: i for i, r in enumerate(cab5_u)}
    mc_cab = E.MinConfig([lat_zw["t_np"][r] for r in cab5_u], [tuple(cab5_g2l[r] for r in s) for s in cab5_sgr], is_complete=True)
    co_cab = E.FastCone(mc_cab, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=True)
    rc_cab = C.run_cg_rigorous(mc_cab, co_cab, init_cols=mc_cab.proj_masks(), filter_seeds=True, stop_lb=9.5, seconds=12.0, max_iter=60, mu_cut=1e-9)
    assert cab5_bob["std_bob_milp"] == 9 and cab5_bob["std_bob_uncovered"] == 0 and abs(rc_cab["best_lb"] - 9.0) < 1e-4
    ctrl["I3_cabello_5x9_Zw3"] = {"std_bob": cab5_bob, "cg_lb": round(float(rc_cab["best_lb"]), 6), "cg_lp": round(float(rc_cab["lp_restricted"]), 6)}

    # F7 7x7: I_3 + diag(1, 1, zeta^b) F for b = 0..5 (exact Fourier F7 inside Zw3 / E57!)
    zeta = np.exp(1j * math.pi / 3.0)
    om = np.exp(2j * math.pi / 3.0)
    f7_vecs = [[np.eye(3, dtype=complex)[k] for k in range(3)]] + [
        [np.array([1.0, om**k, (zeta**b) * (om**(2*k))], dtype=complex) / SQRT3 for k in range(3)]
        for b in range(6)
    ]
    f7_idx = match_bases(lat_zw, f7_vecs)
    f7_mc_res = eval_twisted_alice_tuple(lat_zw, f7_idx, False, run_general_povm=True, time_cg=10.0)
    ctrl["I3_F7_7x7_Zw3"] = {"a_idxs": f7_idx, "viable_at_G": f7_mc_res["viable_at_G"], "cg_lb": f7_mc_res["best_lb"], "cg_lp": f7_mc_res["lp_restricted"]}

    # (b) Zsqrt2_3: Peres-33 7x7 = 49 (contains (1, sqrt(2), sqrt(2)) with norm2 = 5!)
    p33_json = json.loads((ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json").read_text())
    z2_rays = RingZ2.base_rays(max_n2=6)
    lat_z2 = build_twisted_and_std_bases(RingZ2, I3_Q, z2_rays, max_comp_size=6, max_twisted_bases=250)
    p7_vecs = [[np.array([c[0] + c[1]*S2 for c in v], dtype=complex) for v in bas] for bas in p33_json["alice_z2"]]
    p7_idx = match_bases(lat_z2, p7_vecs)
    p7_res = eval_twisted_alice_tuple(lat_z2, p7_idx, True, run_general_povm=True, time_cg=10.0)
    ctrl["I3_Peres33_7x7_Zsqrt2"] = {"a_idxs": p7_idx, "viable_at_G": p7_res["viable_at_G"], "cg_lb": p7_res["best_lb"], "cg_lp": p7_res["lp_restricted"]}

    # (c) Z3: Real 5x11 = 55
    real_json = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    z3_rays = RingZ.base_rays(max_abs=2, max_n2=9)
    lat_z3 = build_twisted_and_std_bases(RingZ, I3_Q, z3_rays, max_comp_size=4, max_twisted_bases=150)
    r5_vecs = [[np.array(o["vector"], dtype=complex) for o in bas] for bas in real_json["alice"]]
    r5_idx = match_bases(lat_z3, r5_vecs)
    r5_bob = eval_std_bob_covers(lat_z3, r5_idx)
    r5_res = eval_twisted_alice_tuple(lat_z3, r5_idx, True, run_general_povm=True, time_cg=10.0)
    ctrl["I3_Real_5x11_Z3"] = {"a_idxs": r5_idx, "std_bob": r5_bob, "cg_lb": r5_res["best_lb"], "cg_lp": r5_res["lp_restricted"]}

    ctrl["elapsed_sec"] = round(time.time() - t0, 2)
    print(f"POSITIVE CONTROLS OK in {ctrl['elapsed_sec']}s: "
          f"90/243 diag & M5 exact, Cab5={cab5_bob['std_bob_milp']}/LP={ctrl['I3_cabello_5x9_Zw3']['cg_lp']}, "
          f"F7 LP={f7_mc_res['lp_restricted']}, P33 LP={p7_res['lp_restricted']}, Real5 LP={r5_res['lp_restricted']}", flush=True)
    return ctrl


def select_candidates(lat, m, n_max=10):
    """Build diverse high-signal twisted-Alice m-tuples from lat using 4 strategies:
    1. Top standard-Bob skew-kill hubs (maximizing Z[a, b] >= 2..5 against top b*)
    2. Maximum special-line / shared-ray density (greedy clique in shared-ray & high-Z graph)
    3. Hitting-set / multi-Bob high zero-count cover (maximizing sum of top-8 Bob rows)
    4. Mixed diverse high-degree twisted bases.
    """
    Z = lat["Z"]
    na, nb = Z.shape
    if na < m:
        return []
    t_bidx = lat["t_bidx"]
    # Ray sharing matrix between twisted bases
    r_sets = [set(b) for b in t_bidx]
    share = np.zeros((na, na), dtype=int)
    for i in range(na):
        for j in range(i + 1, na):
            if r_sets[i] & r_sets[j]:
                share[i, j] = share[j, i] = 1

    # Score each twisted basis by total high-Z edges + shared-ray degree
    row_score = (Z >= 5).sum(axis=1) * 20 + (Z >= 4).sum(axis=1) * 10 + (Z >= 3).sum(axis=1) * 5 + (Z >= 2).sum(axis=1) * 2 + (Z >= 1).sum(axis=1) + share.sum(axis=1) * 3
    order_a = np.argsort(-row_score).tolist()

    cands = []
    seen = set()

    def add(lst, strat):
        t = tuple(sorted(set(lst)))
        if len(t) == m and t not in seen:
            seen.add(t)
            cands.append((strat, t))

    # Strategy 1: Top-Bob hub neighborhoods (pick b* with highest sum of top-m Z[:, b*])
    if nb > 0:
        bob_scores = []
        for bi in range(nb):
            col = np.sort(Z[:, bi])[::-1]
            bob_scores.append((int(col[:m].sum()), int((Z[:, bi] >= 4).sum()), int((Z[:, bi] >= 2).sum()), bi))
        bob_scores.sort(reverse=True)
        for _, _, _, bi in bob_scores[:4]:
            # Top-m twisted Alice bases for this Bob hub (with tiebreak by row_score)
            a_ord = sorted(range(na), key=lambda a: (-int(Z[a, bi]), -int(row_score[a]), a))
            add(a_ord[:m], f"bob_hub_{bi}")
            # Variant mixing top-2 on bi + highest shared-ray partners
            cur = list(a_ord[:min(2, m)])
            while len(cur) < m:
                best = max((a for a in range(na) if a not in cur),
                           key=lambda a: (int(Z[a, bi]) * 3 + sum(int(share[a, c]) for c in cur) * 4 + int(row_score[a]) * 0.05))
                cur.append(best)
            add(cur, f"bob_hub_share_{bi}")

    # Strategy 2: Greedy maximum shared-ray + high-Z clique
    for seed_a in order_a[:3]:
        cur = [seed_a]
        while len(cur) < m:
            best = max((a for a in range(na) if a not in cur),
                       key=lambda a: (sum(int(share[a, c]) for c in cur) * 10 + int(row_score[a]) * 0.1))
            cur.append(best)
        add(cur, f"dense_share_{seed_a}")

    # Strategy 3: Global top-scored twisted bases (and shifted windows for diversity)
    add(order_a[:m], "top_score_0")
    if na >= m + 2:
        add(order_a[1:m + 1], "top_score_1")
        add([order_a[0]] + order_a[2:m + 1], "top_score_skip1")

    # Strategy 4: Multi-Bob zero density (top-8 Bob bases)
    if nb >= 4:
        top_b = [bi for _, _, bi in sorted(((int(Z[:, b].sum()), int((Z[:, b] >= 3).sum()), b) for b in range(nb)), reverse=True)[:min(10, nb)]]
        sub_s = Z[:, top_b].sum(axis=1)
        a_mb = np.argsort(-sub_s).tolist()
        add(a_mb[:m], "multi_bob_top")

    return cands[:n_max]


def _worker_ring_state(task):
    """Run full enumeration + m=4 non-Hesse viability test + m=5..11 game hunt on ONE (ring, state)."""
    t0 = time.time()
    ring_name, st, cfg = task
    R = RINGS[ring_name]
    base_rays = cfg["base_rays"]
    std_bases = cfg["std_bases"]
    max_comp = cfg["max_comp"]
    max_tb = cfg["max_tb"]

    lat = build_twisted_and_std_bases(R, st["Q_G"], base_rays, max_comp_size=max_comp,
                                      max_twisted_bases=max_tb, std_bases_cache=std_bases)
    Z = lat["Z"]
    z_hist = {str(k): int((Z == k).sum()) for k in range(7) if (Z == k).sum() > 0}
    na = len(lat["twisted_bases"]); nb = len(lat["std_bases"])

    # ---- Step B: m=4 non-Hesse viability screen (testing up to 120 high-signal twisted quadruples!) ----
    m4_tested = 0; m4_viable = 0; m4_viable_list = []
    if na >= 4:
        # Select top 18 twisted bases by row_score & skew connectivity + hub quadruples
        r_sets = [set(b) for b in lat["t_bidx"]]
        r_sh = np.array([sum(1 for j in range(na) if j != i and (r_sets[i] & r_sets[j])) for i in range(na)])
        row_s = (Z >= 4).sum(axis=1) * 12 + (Z >= 2).sum(axis=1) * 3 + (Z >= 1).sum(axis=1) + r_sh * 2
        top14 = np.argsort(-row_s)[:min(12, na)].tolist()
        q_cands = []
        seen_q = set()
        for _, q in select_candidates(lat, 4, n_max=16):
            if q not in seen_q:
                seen_q.add(q); q_cands.append(q)
        # Also sample diverse 4-combos from top12 (up to 100 total)
        for comb in itertools.combinations(top14, 4):
            if len(q_cands) >= 100:
                break
            if comb not in seen_q:
                seen_q.add(comb); q_cands.append(comb)
        for q in q_cands:
            m4_tested += 1
            res4 = eval_twisted_alice_tuple(lat, q, R.is_real, run_general_povm=False)
            if res4["viable_at_G"]:
                m4_viable += 1
                # Full CG check on any viable m=4!!
                res4_full = eval_twisted_alice_tuple(lat, q, R.is_real, run_general_povm=True, time_cg=15.0)
                m4_viable_list.append(res4_full)

    # ---- Step C: m=5, 6, 7 and reversed m=8, 9, 10, 11 hunt ----
    best_kill_5 = 0
    best_std_milp = {}
    best_povm_lb = {}
    viable_counts = Counter()
    tested_counts = Counter()
    viable_rows = []
    alarms_44 = []
    alarms_48_real = []

    m_budgets = [(5, 12, 8.0), (6, 10, 8.0), (7, 8, 8.0), (8, 5, 8.0), (9, 4, 8.0), (10, 3, 8.0), (11, 3, 8.0)]
    for m, n_cands, t_cg in m_budgets:
        if na < m:
            continue
        cands = select_candidates(lat, m, n_max=n_cands)
        for strat, tup in cands:
            tested_counts[m] += 1
            # Always record max single-Bob kill for m=5 even if not viable at G (diagnostic!)
            if m == 5 and nb > 0:
                bi_info = eval_std_bob_covers(lat, tup)
                if bi_info["max_single_bob_kill"] > best_kill_5:
                    best_kill_5 = bi_info["max_single_bob_kill"]
            res = eval_twisted_alice_tuple(lat, tup, R.is_real, run_general_povm=True, time_cg=t_cg)
            if res["viable_at_G"]:
                viable_counts[m] += 1
                res["strategy"] = strat
                res["ring"] = ring_name
                res["state"] = st["name"]
                viable_rows.append(res)
                if res.get("std_bob") and res["std_bob"].get("std_bob_milp") is not None:
                    mk = res["std_bob"]["std_bob_milp"]
                    if m not in best_std_milp or mk < best_std_milp[m]:
                        best_std_milp[m] = mk
                lb = res.get("best_lb")
                if lb is not None and (m not in best_povm_lb or lb < best_povm_lb[m]):
                    best_povm_lb[m] = lb
                if res["alarm_44"]:
                    alarms_44.append(res)
                if res["alarm_48_real"]:
                    alarms_48_real.append(res)

    return {
        "ring": ring_name, "is_real": R.is_real, "state": st["name"],
        "G_num": st["G_num"], "G_den": st["G_den"], "Q_G": st["Q_G"],
        "tr_G2_frac": st["tr_G2_frac"], "heron_gap": st["heron_gap"],
        "n_base_rays": len(base_rays), "n_std_bases": nb,
        "n_twisted_rays": len(lat["t_rays"]), "n_twisted_bases": na,
        "n_in_box_twisted": lat["n_in_box"], "n_skew_res_twisted": lat["n_skew_res"],
        "Z_hist": z_hist, "max_single_bob_kill_m5": best_kill_5,
        "m4_tested": m4_tested, "m4_viable": m4_viable, "m4_viable_rows": m4_viable_list,
        "tested_by_m": {str(k): v for k, v in sorted(tested_counts.items())},
        "viable_by_m": {str(k): v for k, v in sorted(viable_counts.items())},
        "best_std_milp_by_m": {str(k): v for k, v in sorted(best_std_milp.items())},
        "best_povm_lb_by_m": {str(k): round(v, 5) for k, v in sorted(best_povm_lb.items())},
        "viable_rows": viable_rows,
        "n_alarms_44": len(alarms_44), "n_alarms_48_real": len(alarms_48_real),
        "alarms_44": alarms_44, "alarms_48_real": alarms_48_real,
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=5)
    args = ap.parse_args()
    assert 1 <= args.procs <= 5
    t0 = time.time()

    print("=== Phase 2A: Mandatory Positive Controls ===", flush=True)
    controls = run_positive_controls()

    # Define ALL 12 diagonal rational states + 3 non-diagonal rational states!
    diag_triples = [
        (4, 3, 2), (5, 4, 3), (5, 3, 3), (3, 2, 2), (2, 2, 1), (7, 5, 4),
        (6, 5, 4), (5, 4, 2), (4, 4, 3), (3, 3, 2), (5, 5, 3), (6, 4, 3),
    ]
    states = [
        make_state_spec(f"diag_{p}_{q}_{r}", [[p, 0, 0], [0, q, 0], [0, 0, r]], p + q + r)
        for p, q, r in diag_triples
    ]
    states.extend([
        make_state_spec("nondiag_M5_12", [[5, 2, 0], [2, 4, 0], [0, 0, 4]], 13),
        make_state_spec("nondiag_M5_13", [[10, 3, 0], [3, 9, 0], [0, 0, 9]], 28),
        make_state_spec("nondiag_coupled3", [[5, 1, 1], [1, 4, 1], [1, 1, 3]], 12),
    ])
    print(f"Prepared {len(states)} rational non-maximal states (12 diagonal + 3 non-diagonal), all Heron-valid!", flush=True)

    # Precompute base_rays & standard I-ONBs ONCE per ring!
    ring_cfgs = {}
    I3_Q = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    ring_params = [
        ("Z3",       lambda: RingZ.base_rays(max_abs=3, max_n2=14), 12, 320),
        ("Zi3",      lambda: RingZi.base_rays(max_n2=6),            12, 320),
        ("Zw3",      lambda: RingZw.base_rays(max_n2=5),            12, 320),
        ("Zsqrt2_3", lambda: RingZ2.base_rays(max_n2=6),            14, 320),
    ]
    for rname, fn, mc, mtb in ring_params:
        R = RINGS[rname]
        br = fn()
        # Precompute std_bases
        lat0 = build_twisted_and_std_bases(R, I3_Q, br, max_comp_size=mc, max_twisted_bases=10)
        sb = lat0["std_bases"]
        ring_cfgs[rname] = {"base_rays": br, "std_bases": sb, "max_comp": mc, "max_tb": mtb}
        print(f"  Ring {rname:8s}: {len(br):3d} base rays, {len(sb):3d} standard I-ONBs", flush=True)

    tasks = [(rname, st, ring_cfgs[rname]) for rname in ("Z3", "Zi3", "Zw3", "Zsqrt2_3") for st in states]
    print(f"\n=== Phase 2B: Launching {len(tasks)} (ring x state) twisted-lattice hunts on {args.procs} cores ===", flush=True)

    out_jsonl = HERE / "results" / "phase2_twisted_lattice_r9.jsonl"
    rows = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        with open(out_jsonl, "w", encoding="utf-8") as fh:
            for i, res in enumerate(ex.map(_worker_ring_state, tasks), 1):
                rows.append(res)
                fh.write(json.dumps(res) + "\n")
                fh.flush()
                print(f"  [{i:2d}/{len(tasks)}] {res['ring']:8s} {res['state']:16s} "
                      f"tb={res['n_twisted_bases']:3d}(box={res['n_in_box_twisted']:2d},sk={res['n_skew_res_twisted']:2d}) "
                      f"maxK5={res['max_single_bob_kill_m5']:3d} m4={res['m4_viable']}/{res['m4_tested']} "
                      f"viab={sum(res['viable_by_m'].values()):2d}/{sum(res['tested_by_m'].values()):2d} "
                      f"a44={res['n_alarms_44']} a48r={res['n_alarms_48_real']} ({res['sec']}s)", flush=True)

    # Aggregate summary
    tot_m4_t = sum(r["m4_tested"] for r in rows)
    tot_m4_v = sum(r["m4_viable"] for r in rows)
    tot_m5_11_t = sum(sum(r["tested_by_m"].values()) for r in rows)
    tot_m5_11_v = sum(sum(r["viable_by_m"].values()) for r in rows)
    tot_a44 = sum(r["n_alarms_44"] for r in rows)
    tot_a48r = sum(r["n_alarms_48_real"] for r in rows)
    max_k5_global = max((r["max_single_bob_kill_m5"] for r in rows), default=0)
    z_totals = Counter()
    for r in rows:
        for k, v in r["Z_hist"].items():
            z_totals[k] += v

    summary = {
        "kind": "round9_phase2_twisted_lattice_hunt",
        "claim_label": "numerical / negative search (controls exact where stated)",
        "controls": controls,
        "n_rings": 4, "n_states": len(states), "n_ring_state_pairs": len(rows),
        "ring_stats": {rn: {"n_base_rays": len(ring_cfgs[rn]["base_rays"]), "n_std_bases": len(ring_cfgs[rn]["std_bases"])}
                       for rn in ring_cfgs},
        "total_twisted_bases_enumerated": sum(r["n_twisted_bases"] for r in rows),
        "total_Z_hist": dict(sorted(z_totals.items())),
        "max_single_bob_kill_m5_native": max_k5_global,
        "m4_total_tested": tot_m4_t, "m4_total_viable": tot_m4_v,
        "m5_to_11_total_tested": tot_m5_11_t, "m5_to_11_total_viable": tot_m5_11_v,
        "total_alarms_44": tot_a44, "total_alarms_48_real": tot_a48r,
        "m4_viable_details": [x for r in rows for x in r["m4_viable_rows"]],
        "alarm_44_details": [x for r in rows for x in r["alarms_44"]],
        "alarm_48_real_details": [x for r in rows for x in r["alarms_48_real"]],
        "by_ring": {
            rn: {
                "pairs": sum(1 for r in rows if r["ring"] == rn),
                "twisted_bases": sum(r["n_twisted_bases"] for r in rows if r["ring"] == rn),
                "max_k5": max((r["max_single_bob_kill_m5"] for r in rows if r["ring"] == rn), default=0),
                "m4_tested": sum(r["m4_tested"] for r in rows if r["ring"] == rn),
                "m4_viable": sum(r["m4_viable"] for r in rows if r["ring"] == rn),
                "m5_11_tested": sum(sum(r["tested_by_m"].values()) for r in rows if r["ring"] == rn),
                "m5_11_viable": sum(sum(r["viable_by_m"].values()) for r in rows if r["ring"] == rn),
                "alarms_44": sum(r["n_alarms_44"] for r in rows if r["ring"] == rn),
                "alarms_48_real": sum(r["n_alarms_48_real"] for r in rows if r["ring"] == rn),
            }
            for rn in ("Z3", "Zi3", "Zw3", "Zsqrt2_3")
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase2_twisted_lattice_r9.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== PHASE 2 COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    print(f"m4 viable: {tot_m4_v}/{tot_m4_t} | m5..11 viable: {tot_m5_11_v}/{tot_m5_11_t} | "
          f"maxK5={max_k5_global} | alarms_44={tot_a44} | alarms_48_real={tot_a48r}", flush=True)


if __name__ == "__main__":
    main()
