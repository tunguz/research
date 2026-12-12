#!/usr/bin/env python3
"""Offline generator for PC-1816 Round 9 (proj13_skel) exact zero-float Farkas certificates:
  1. certs/thm_5x8_sab_ge3.json.gz:
       Proves Theorem T1 [exact] purely from the 3x3 unitary 2-zero rule (zero C4-free needed!):
         - Every projective-both-sides 5x8 PT game at |Phi_3> satisfies sum_{x,y} E_{x,y} >= 3
           unconditionally (closing all 5 exhaustive cases of d=0, S_AB=2: 1a, 1b, 2a, 2b, 2c).
         - If d = |A_bases cap B*_bases| >= 1, then sum_{x,y} E_{x,y} >= 4
           (closing d=1, S_AB=3 where B*_0 = A_0 and all other 7 Bob bases have s1 = 0).
  2. certs/thm_a0star_4mask.json.gz:
       Proves Theorem T2 [exact]:
         - No 4 unitary 2-column masks on {0,1,2}^4 (81 words, sizes <= 25) can cover all 81 words
           (exact max is 77/81), closing 5x8 A_0-star partitions (4,4,0), (4,3,1), (4,2,2), (5,2,1)
           at the Cabello n=(0,0,0) regime (while 5/10 partitions close unconditionally for all n).

Every leaf certificate is an exact sparse nonnegative integer weight vector W supported on the
uncovered word set U such that:
    sum_{u in U} W[u]  >  k_rem * max_{m in M} sum_{u in m} W[u]
checked in exact arbitrary-precision Python int arithmetic (zero floats in certificate!).
Shared Farkas pooling reuses verified weight vectors across hundreds of cases/children for ultra-fast
stdlib replay in verify_proj13_skel_r9.py.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import gzip
import itertools
import json
import time
from pathlib import Path

import highspy
import numpy as np

HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
CERTS.mkdir(parents=True, exist_ok=True)

WORDS5 = np.array(list(itertools.product(range(3), repeat=5)), dtype=np.int8)
WORDS4 = np.array(list(itertools.product(range(3), repeat=4)), dtype=np.int8)


def mask_to_int(arr_bool):
    val = 0
    for i in np.nonzero(arr_bool)[0]:
        val |= (1 << int(i))
    return val


def build_M0_m5(shared_aa=None):
    """Exact deterministic set of all maximal s1=0 Bob masks on m=5 (243 words).
    If shared_aa is None: 6075 unique masks (25 partitions x 243).
    If shared_aa = (x1, a1, x2, a2): 2862 unique masks enforcing A[x1][a1] == A[x2][a2]."""
    parts = sorted({
        tuple(sorted(tuple(i for i in range(5) if assign[i] == c) for c in range(3)))
        for assign in itertools.product(range(3), repeat=5)
        if len(set(assign)) == 3
    })
    masks_int = set()
    if shared_aa is None:
        for gr0, gr1, gr2 in parts:
            for a in itertools.product(range(3), repeat=5):
                h0 = np.zeros(243, dtype=bool)
                for x in gr0: h0 |= (WORDS5[:, x] == a[x])
                h1 = np.zeros(243, dtype=bool)
                for x in gr1: h1 |= (WORDS5[:, x] == a[x])
                h2 = np.zeros(243, dtype=bool)
                for x in gr2: h2 |= (WORDS5[:, x] == a[x])
                masks_int.add(mask_to_int(h0 & h1 & h2))
    else:
        x1, a1, x2, a2 = shared_aa
        free_x = [x for x in range(5) if x not in (x1, x2)]
        # Case 1: shared ray is orthogonal to one Bob ray (col 0), leaving >=1 base in col 1 and >=1 in col 2
        for assign in itertools.product(range(3), repeat=3):
            if 1 not in assign or 2 not in assign:
                continue
            g0 = [free_x[i] for i in range(3) if assign[i] == 0]
            g1 = [free_x[i] for i in range(3) if assign[i] == 1]
            g2 = [free_x[i] for i in range(3) if assign[i] == 2]
            if g1 > g2:
                continue
            for a_vals in itertools.product(range(3), repeat=3):
                amap = dict(zip(free_x, a_vals))
                h0 = (WORDS5[:, x1] == a1) | (WORDS5[:, x2] == a2)
                for x in g0: h0 |= (WORDS5[:, x] == amap[x])
                h1 = np.zeros(243, dtype=bool)
                for x in g1: h1 |= (WORDS5[:, x] == amap[x])
                h2 = np.zeros(243, dtype=bool)
                for x in g2: h2 |= (WORDS5[:, x] == amap[x])
                masks_int.add(mask_to_int(h0 & h1 & h2))
        # Case 2: shared ray is NOT orthogonal to any Bob ray
        doms = [
            [a for a in range(3) if a != a1] if x == x1 else
            ([a for a in range(3) if a != a2] if x == x2 else [0, 1, 2])
            for x in range(5)
        ]
        for gr0, gr1, gr2 in parts:
            for a in itertools.product(*doms):
                h0 = np.zeros(243, dtype=bool)
                for x in gr0: h0 |= (WORDS5[:, x] == a[x])
                h1 = np.zeros(243, dtype=bool)
                for x in gr1: h1 |= (WORDS5[:, x] == a[x])
                h2 = np.zeros(243, dtype=bool)
                for x in gr2: h2 |= (WORDS5[:, x] == a[x])
                masks_int.add(mask_to_int(h0 & h1 & h2))
    sorted_ints = sorted(masks_int)
    arr = np.zeros((len(sorted_ints), 243), dtype=np.uint8)
    for idx, mi in enumerate(sorted_ints):
        # unpack bits
        tmp = mi
        while tmp:
            lsb = tmp & -tmp
            arr[idx, lsb.bit_length() - 1] = 1
            tmp ^= lsb
    return sorted_ints, arr


def build_M2_m4():
    """All maximal 2-column unitary masks on {0,1,2}^4 (81 words): (2,2) size 25 and (1,3) size 19."""
    masks_int = set()
    for assign in itertools.product(range(2), repeat=4):
        if 0 not in assign or 1 not in assign:
            continue
        g0 = tuple(i for i in range(4) if assign[i] == 0)
        g1 = tuple(i for i in range(4) if assign[i] == 1)
        if g0 > g1:
            continue
        for a in itertools.product(range(3), repeat=4):
            h0 = np.zeros(81, dtype=bool)
            for x in g0: h0 |= (WORDS4[:, x] == a[x])
            h1 = np.zeros(81, dtype=bool)
            for x in g1: h1 |= (WORDS4[:, x] == a[x])
            masks_int.add(mask_to_int(h0 & h1))
    sorted_ints = sorted(masks_int)
    arr = np.zeros((len(sorted_ints), 81), dtype=np.uint8)
    for idx, mi in enumerate(sorted_ints):
        tmp = mi
        while tmp:
            lsb = tmp & -tmp
            arr[idx, lsb.bit_length() - 1] = 1
            tmp ^= lsb
    return sorted_ints, arr


class FarkasPool:
    """Pooled exact integer Farkas certificate manager for a fixed mask matrix M_arr."""
    def __init__(self, family_tag, M_arr, n_words):
        self.family_tag = family_tag
        self.M_arr = M_arr
        self.n_words = n_words
        self.M_int = M_arr.astype(np.int64)
        self.pool = []       # list of sparse [[w, wt], ...]
        self._cap = 256
        self._W_buf = np.zeros((self._cap, n_words), dtype=np.int64)
        self._max_buf = np.zeros(self._cap, dtype=np.int64)
        self.lp_calls = 0
        self.pool_hits = 0

    def try_existing(self, unc_bool, k_rem):
        """Return pool_id if an existing Farkas vector strictly refutes (unc_bool, k_rem)."""
        n = len(self.pool)
        if n == 0:
            return None
        lhs_all = self._W_buf[:n] @ unc_bool.astype(np.int64)
        rhs_all = self._max_buf[:n] * int(k_rem)
        hits = np.nonzero(lhs_all > rhs_all)[0]
        if len(hits) > 0:
            self.pool_hits += 1
            return int(hits[0])
        return None

    def _add_vec(self, w_dense, max_m, sparse):
        n = len(self.pool)
        if n >= self._cap:
            new_cap = self._cap * 2
            nb = np.zeros((new_cap, self.n_words), dtype=np.int64)
            nb[:n] = self._W_buf[:n]
            nm = np.zeros(new_cap, dtype=np.int64)
            nm[:n] = self._max_buf[:n]
            self._W_buf = nb
            self._max_buf = nm
            self._cap = new_cap
        self._W_buf[n] = w_dense
        self._max_buf[n] = max_m
        self.pool.append(sparse)
        return n

    def solve_lp(self, unc_bool):
        self.lp_calls += 1
        U_idx = np.nonzero(unc_bool)[0]
        m_du = len(U_idx)
        if m_du == 0:
            return 0.0, None
        M_sub = self.M_arr[:, U_idx]
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.changeObjectiveSense(highspy.ObjSense.kMaximize)
        h.addVars(m_du, np.zeros(m_du), np.full(m_du, highspy.kHighsInf))
        h.changeColsCost(m_du, np.arange(m_du, dtype=np.int32), np.ones(m_du))
        nz_r, nz_c = np.nonzero(M_sub)
        starts = np.searchsorted(nz_r, np.arange(self.M_arr.shape[0], dtype=np.int32))
        h.addRows(self.M_arr.shape[0], np.full(self.M_arr.shape[0], -highspy.kHighsInf),
                  np.ones(self.M_arr.shape[0]),
                  len(nz_r), starts.astype(np.int32), nz_c.astype(np.int32), np.ones(len(nz_r)))
        h.run()
        obj = float(h.getObjectiveValue())
        sol = np.array(h.getSolution().col_value, dtype=np.float64)
        return obj, (U_idx, sol)

    def certify(self, unc_bool, k_rem):
        """Return (pool_id, None) if refutable at depth 0, else (None, (obj, U_idx, sol))."""
        hit = self.try_existing(unc_bool, k_rem)
        if hit is not None:
            return hit, None
        obj, dual = self.solve_lp(unc_bool)
        if obj <= k_rem + 1e-6:
            return None, (obj, dual)
        U_idx, sol = dual
        # Round dual weights to small exact positive integers and verify EXACTLY!
        for scale in (20, 100, 1000, 10000, 100000, 1000000):
            w_dense = np.zeros(self.n_words, dtype=np.int64)
            w_int = np.maximum(0, np.rint(sol * scale).astype(np.int64))
            w_dense[U_idx] = w_int
            if not np.any(w_dense):
                continue
            lhs = int(np.sum(w_dense[U_idx]))
            m_dots = self.M_int @ w_dense
            max_m = int(np.max(m_dots))
            if lhs > int(k_rem) * max_m:
                nz = np.nonzero(w_dense)[0]
                g = int(np.gcd.reduce(w_dense[nz]))
                if g > 1:
                    w_dense //= g
                    max_m //= g
                    lhs //= g
                assert lhs > int(k_rem) * max_m
                sparse = [[int(u), int(w_dense[u])] for u in nz]
                pid = self._add_vec(w_dense, max_m, sparse)
                return pid, None
        raise RuntimeError(f"Failed integer rounding for LP obj={obj} vs k_rem={k_rem}")

    def certify_branch(self, unc_bool, k_rem, max_depth=1):
        """Certify (unc_bool, k_rem) at depth 0 or via recursive branching on 1 uncovered word."""
        pid, info = self.certify(unc_bool, k_rem)
        if pid is not None:
            return {"t": "f", "id": pid}
        if max_depth <= 0 or k_rem <= 1:
            raise RuntimeError(f"Cannot certify at max_depth={max_depth}: LP={info[0]:.6f} <= {k_rem}")
        obj, (U_idx, sol) = info
        # Pick uncovered word with highest dual weight (breaks ties by fewest covering masks)
        cov_cnt = self.M_arr[:, U_idx].sum(axis=0)
        # Try top dual-weight word first; verify all covering masks close!
        top_order = np.argsort(-sol + 1e-9 * cov_cnt)
        w_star = int(U_idx[int(top_order[0])])
        cands = np.nonzero(self.M_arr[:, w_star] == 1)[0]
        children = []
        for ci in cands:
            child_unc = unc_bool & ~(self.M_arr[ci].astype(bool))
            ch_node = self.certify_branch(child_unc, k_rem - 1, max_depth=max_depth - 1)
            children.append(ch_node)
        # Compact format if all children are depth-0 Farkas leaves: store flat list of ids!
        if all(ch["t"] == "f" for ch in children):
            return {"t": "b1", "w": w_star, "ids": [ch["id"] for ch in children]}
        return {"t": "b", "w": w_star, "ch": children}


def make_s1_mask(sx, sa, g0, g1, g2, amap):
    is_sa = (WORDS5[:, sx] == sa)
    h0 = ~is_sa
    for x in g0: h0 = h0 | (WORDS5[:, x] == amap[x])
    if g1 and g2:
        h1 = is_sa.copy()
        for x in g1: h1 |= (WORDS5[:, x] == amap[x])
        h2 = is_sa.copy()
        for x in g2: h2 |= (WORDS5[:, x] == amap[x])
        return h0 & h1 & h2
    return h0 & is_sa


def enum_all_s1_masks(sx, sa, only_maximal=False, require_g0=None, forbid_g0=None, binary_a=False):
    """Deterministically enumerate s1=1 Bob masks sharing (sx, sa).
    If binary_a=True, restricts a_x in {0, 1} for all other x (exact 1<->2 outcome WLOG symmetry
    when B0 has fixed at most a_x = 0 for every other Alice basis x!)."""
    other = [x for x in range(5) if x != sx]
    parts = set()
    for assign in itertools.product(range(3), repeat=4):
        g0 = tuple(other[i] for i in range(4) if assign[i] == 0)
        g1 = tuple(other[i] for i in range(4) if assign[i] == 1)
        g2 = tuple(other[i] for i in range(4) if assign[i] == 2)
        if g1 > g2:
            g1, g2 = g2, g1
        if not g0 and (not g1 or not g2):
            continue
        if only_maximal:
            if (not g1 or not g2) and len(g0) < 4:
                continue
        if require_g0 is not None and not set(require_g0).issubset(g0):
            continue
        if forbid_g0 is not None and (set(forbid_g0) & set(g0)):
            continue
        parts.add((g0, g1, g2))
    out = []
    seen_bits = set()
    a_dom = (0, 1) if binary_a else (0, 1, 2)
    for g0, g1, g2 in sorted(parts):
        active = list(g0) + (list(g1) + list(g2) if (g1 and g2) else [])
        for a_vals in itertools.product(a_dom, repeat=len(active)):
            amap = dict(zip(active, a_vals))
            if require_g0 is not None:
                ok = True
                for rx, ra in require_g0.items():
                    if amap.get(rx) != ra:
                        ok = False; break
                if not ok: continue
            k = make_s1_mask(sx, sa, g0, g1, g2, amap)
            bi = mask_to_int(k)
            if bi == 0 or bi in seen_bits:
                continue
            seen_bits.add(bi)
            out.append((k, bi, g0, g1, g2))
    return out


def generate_thm1():
    t0 = time.time()
    print("=== Generating Theorem T1 exact zero-float certificate (5x8 S_AB >= 3, d>=1 => S_AB >= 4) ===")
    m0_full_ints, M0_full = build_M0_m5(None)
    m0_aa01_ints, M0_aa01 = build_M0_m5((0, 0, 1, 0))
    m0_aa02_ints, M0_aa02 = build_M0_m5((0, 2, 1, 0))
    print(f"Mask tables: M0_full={len(m0_full_ints)}, M0_aa01={len(m0_aa01_ints)}, M0_aa02={len(m0_aa02_ints)} ({time.time()-t0:.2f}s)")

    pool_full = FarkasPool("full", M0_full, 243)
    pool_aa01 = FarkasPool(["aa", 0, 0, 1, 0], M0_aa01, 243)
    pool_aa02 = FarkasPool(["aa", 0, 2, 1, 0], M0_aa02, 243)

    # ------------------------------------------------------------------
    # Case 1a: B0[0] = A0[0] = A1[0], B1..B7 s1=0 (uses pool_aa01, k_rem=7)
    # 6 canonical shapes (n0, n1, n2) summing to 3 with n1 <= n2
    # ------------------------------------------------------------------
    case_1a = []
    for n0 in range(4):
        for n1 in range(4 - n0):
            n2 = 3 - n0 - n1
            if n1 > n2: continue
            g0 = list(range(2, 2 + n0))
            g1 = list(range(2 + n0, 2 + n0 + n1))
            g2 = list(range(2 + n0 + n1, 5))
            h0 = (WORDS5[:, 0] != 0) | (WORDS5[:, 1] != 0)
            for x in g0: h0 |= (WORDS5[:, x] == 0)
            h1 = (WORDS5[:, 0] == 0) | (WORDS5[:, 1] == 0)
            for x in g1: h1 |= (WORDS5[:, x] == 0)
            h2 = (WORDS5[:, 0] == 0) | (WORDS5[:, 1] == 0)
            for x in g2: h2 |= (WORDS5[:, x] == 0)
            k = h0 & h1 & h2
            cert = pool_aa01.certify_branch(~k, 7, max_depth=0)
            case_1a.append({"shape": [n0, n1, n2], "k_size": int(k.sum()), "proof": cert})
    print(f"Case (1a): {len(case_1a)}/6 shapes certified at depth 0 (pool_aa01={len(pool_aa01.pool)})")

    # ------------------------------------------------------------------
    # Case 1b: B0[0] = A0[0], B0[1] = A1[0], B1..B7 s1=0 (uses pool_full, k_rem=7)
    # 6 canonical shapes (n0, n1, n2) summing to 3 with n0 <= n1
    # ------------------------------------------------------------------
    case_1b = []
    for n0 in range(4):
        for n1 in range(4 - n0):
            n2 = 3 - n0 - n1
            if n0 > n1: continue
            g0 = list(range(2, 2 + n0))
            g1 = list(range(2 + n0, 2 + n0 + n1))
            g2 = list(range(2 + n0 + n1, 5))
            h0 = (WORDS5[:, 0] != 0) | (WORDS5[:, 1] == 0)
            for x in g0: h0 |= (WORDS5[:, x] == 0)
            h1 = (WORDS5[:, 0] == 0) | (WORDS5[:, 1] != 0)
            for x in g1: h1 |= (WORDS5[:, x] == 0)
            h2 = (WORDS5[:, 0] == 0) | (WORDS5[:, 1] == 0)
            for x in g2: h2 |= (WORDS5[:, x] == 0)
            k = h0 & h1 & h2
            cert = pool_full.certify_branch(~k, 7, max_depth=1)
            case_1b.append({"shape": [n0, n1, n2], "k_size": int(k.sum()), "proof": cert})
    print(f"Case (1b): {len(case_1b)}/6 shapes certified (pool_full={len(pool_full.pool)}, lp={pool_full.lp_calls}, hits={pool_full.pool_hits})")

    # ------------------------------------------------------------------
    # Case 2a: B0[0] = A0[0] = B1[0], B2..B7 s1=0 (k_rem=6)
    # n0 >= 1: arithmetic union bound <= 237 < 243!
    # n0 == 0: 2 canonical B0 shapes (0,2,2) and (0,1,3); all B1 with n0=0!
    # ------------------------------------------------------------------
    b1_2a_all = enum_all_s1_masks(0, 0, only_maximal=True, forbid_g0={1, 2, 3, 4}, binary_a=True)
    case_2a = []
    for n1, n2 in ((2, 2), (1, 3)):
        g1 = list(range(1, 1 + n1))
        g2 = list(range(1 + n1, 5))
        k0 = make_s1_mask(0, 0, (), g1, g2, {x: 0 for x in range(1, 5)})
        f_ids = []
        n_triv = 0
        for k1, _, _, _, _ in b1_2a_all:
            u = k0 | k1
            if int(u.sum()) + 150 < 243:
                f_ids.append(-1)  # trivial union count < 93
                n_triv += 1
            else:
                pid, _ = pool_full.certify(~u, 6)
                assert pid is not None, "Case 2a needed depth > 0!"
                f_ids.append(pid)
        case_2a.append({"b0_shape": [0, n1, n2], "n_b1": len(b1_2a_all), "n_triv": n_triv, "farkas_ids": f_ids})
    print(f"Case (2a): {len(case_2a)} B0 shapes x {len(b1_2a_all)} B1 masks certified at depth 0 (pool_full={len(pool_full.pool)})")

    # ------------------------------------------------------------------
    # Case 2b: B0[0] = A0[0], B1[0] = A0[1], B2..B7 s1=0 (k_rem=6)
    # Subcase 2b-I (k >= 1): WLOG 1 in g0(B0) cap g0(B1) => A1[0] = A0[2], uses pool_aa02!
    #   Canonical B0: 1 in g0 with a1=0; remaining {2,3,4} split into (c0, c1, c2) with c1<=c2 and a_2=a_3=a_4=0!
    #   (Only maximal shapes: either c0=3,c1=0,c2=0 OR c1>=1,c2>=1 => 3 shapes: (4,0,0), (2,1,1), (1,1,2)!)
    #   Wait: also include c1=0, c2=3? No, monotonicity on M0_aa02 puts unused into g0 -> (4,0,0)!
    #   Let us check all maximal B0 shapes with (1,0) in g0 and ALL maximal B1 masks with (1,0) in g0!
    # ------------------------------------------------------------------
    b1_2b_k1 = enum_all_s1_masks(0, 1, only_maximal=True, require_g0={1: 0}, binary_a=True)
    case_2b_k1 = []
    for c0, c1, c2 in ((3, 0, 0), (1, 1, 1), (0, 1, 2)):
        g0 = [1] + list(range(2, 2 + c0))
        g1 = list(range(2 + c0, 2 + c0 + c1))
        g2 = list(range(2 + c0 + c1, 5))
        k0 = make_s1_mask(0, 0, g0, g1, g2, {x: 0 for x in range(1, 5)})
        f_ids = []
        n_triv = 0
        for k1, _, _, _, _ in b1_2b_k1:
            u = k0 | k1
            if int(u.sum()) + 150 < 243:
                f_ids.append(-1); n_triv += 1
            else:
                pid, _ = pool_aa02.certify(~u, 6)
                assert pid is not None, f"Case 2b-I needed depth > 0 for {(c0,c1,c2)}!"
                f_ids.append(pid)
        case_2b_k1.append({"b0_shape": [1 + c0, c1, c2], "n_b1": len(b1_2b_k1), "n_triv": n_triv, "farkas_ids": f_ids})
    print(f"Case (2b-I, k>=1): {len(case_2b_k1)} B0 shapes x {len(b1_2b_k1)} B1 masks certified at depth 0 (pool_aa02={len(pool_aa02.pool)})")

    # ------------------------------------------------------------------
    # Subcase 2b-II (k == 0): g0(B0) cap g0(B1) == empty! Uses pool_full (k_rem=6)!
    #   Because g0(B0) cannot absorb bases from g0(B1), include ALL 8 canonical B0 shapes (n0+n1+n2=4, n1<=n2)
    #   with g0 = [1..n0], and ALL B1 masks (maximal or partial g0, i.e., only_maximal=False!) with g0(B1) disjoint from g0(B0)!
    # ------------------------------------------------------------------
    case_2b_k0 = []
    b0_2b_shapes = []
    for n0 in range(5):
        for n1 in range(5 - n0):
            n2 = 4 - n0 - n1
            if n1 > n2: continue
            if n0 == 0 and (n1 == 0 or n2 == 0): continue
            # Note: if n1 == 0 and n2 > 0, g2 is unused -> same mask as (n0, 0, 0), keep canonical representative!
            b0_2b_shapes.append((n0, n1, n2))
    n_b0_2b_d1 = 0
    for n0, n1, n2 in b0_2b_shapes:
        g0 = list(range(1, 1 + n0))
        g1 = list(range(1 + n0, 1 + n0 + n1))
        g2 = list(range(1 + n0 + n1, 5))
        k0 = make_s1_mask(0, 0, g0, g1, g2, {x: 0 for x in range(1, 5)})
        b1_list = enum_all_s1_masks(0, 1, only_maximal=False, forbid_g0=set(g0), binary_a=True)
        f_ids = []
        branches = {}
        n_triv = 0
        for idx1, (k1, _, _, _, _) in enumerate(b1_list):
            u = k0 | k1
            if int(u.sum()) + 150 < 243:
                f_ids.append(-1); n_triv += 1
            else:
                pid, _ = pool_full.certify(~u, 6)
                if pid is not None:
                    f_ids.append(pid)
                else:
                    # Depth-1 branch!
                    br = pool_full.certify_branch(~u, 6, max_depth=1)
                    f_ids.append(-2)
                    branches[str(idx1)] = br
                    n_b0_2b_d1 += 1
        case_2b_k0.append({
            "b0_shape": [n0, n1, n2], "n_b1": len(b1_list), "n_triv": n_triv,
            "n_branch": len(branches), "farkas_ids": f_ids, "branches": branches,
        })
    print(f"Case (2b-II, k==0): {len(case_2b_k0)} B0 shapes certified (depth-1 branches={n_b0_2b_d1}, pool_full={len(pool_full.pool)})")

    # ------------------------------------------------------------------
    # Case 2c: B0[0] = A0[0], B1[0] = A1[0], B2..B7 s1=0 (uses pool_full, k_rem=6)
    # By exact monotonicity, WLOG B0 and B1 are MAXIMAL s1=1 masks!
    # Canonical B0 (distinguishing x=1 in col 0 or col 1, and a1 in {0, 1}, with {2,3,4} ordered, a_2=a_3=a_4=0):
    # Maximal shapes: (4,0,0), (2,1,1), (1,1,2), (0,2,2), (0,1,3)!
    # ------------------------------------------------------------------
    b1_2c_all = enum_all_s1_masks(1, 0, only_maximal=True, binary_a=True)
    b0_2c_canon = []
    for x1_col in (0, 1):
        for a1 in (0, 1):
            for c0 in range(4):
                for c1 in range(4 - c0):
                    c2 = 3 - c0 - c1
                    if x1_col == 0 and c1 > c2: continue
                    g0 = ([1] if x1_col == 0 else []) + list(range(2, 2 + c0))
                    g1 = ([1] if x1_col == 1 else []) + list(range(2 + c0, 2 + c0 + c1))
                    g2 = list(range(2 + c0 + c1, 5))
                    if not g0 and (not g1 or not g2): continue
                    # Keep ONLY maximal shapes: either len(g0)==4 OR (len(g1)>=1 and len(g2)>=1)
                    if (not g1 or not g2) and len(g0) < 4: continue
                    amap = {x: (a1 if x == 1 else 0) for x in range(1, 5)}
                    k0 = make_s1_mask(0, 0, g0, g1, g2, amap)
                    b0_2c_canon.append(([x1_col, a1, c0, c1, c2], k0))
    print(f"Case (2c): {len(b0_2c_canon)} canonical maximal B0 shapes x {len(b1_2c_all)} maximal B1 masks...")
    case_2c = []
    n_2c_d1 = 0
    for desc, k0 in b0_2c_canon:
        f_ids = []
        branches = {}
        n_triv = 0
        for idx1, (k1, _, _, _, _) in enumerate(b1_2c_all):
            u = k0 | k1
            if int(u.sum()) + 150 < 243:
                f_ids.append(-1); n_triv += 1
            else:
                pid, _ = pool_full.certify(~u, 6)
                if pid is not None:
                    f_ids.append(pid)
                else:
                    br = pool_full.certify_branch(~u, 6, max_depth=1)
                    f_ids.append(-2)
                    branches[str(idx1)] = br
                    n_2c_d1 += 1
        case_2c.append({
            "b0_desc": desc, "n_b1": len(b1_2c_all), "n_triv": n_triv,
            "n_branch": len(branches), "farkas_ids": f_ids, "branches": branches,
        })
    print(f"Case (2c): ALL {len(case_2c)} B0 shapes certified (depth-1={n_2c_d1}, pool_full={len(pool_full.pool)}, lp={pool_full.lp_calls}, hits={pool_full.pool_hits})")

    # ------------------------------------------------------------------
    # Case d1_sab3: B0 = A0 (E_{0,0}=3), B1..B7 s1=0 (uses pool_full, k_rem=7)
    # 4 canonical partitions of {1,2,3,4} into (n0 <= n1 <= n2) summing to 4
    # ------------------------------------------------------------------
    case_d1 = []
    for n0, n1, n2 in ((0, 0, 4), (0, 1, 3), (0, 2, 2), (1, 1, 2)):
        g0 = list(range(1, 1 + n0))
        g1 = list(range(1 + n0, 1 + n0 + n1))
        g2 = list(range(1 + n0 + n1, 5))
        k = np.zeros(243, dtype=bool)
        for b, gb in enumerate((g0, g1, g2)):
            if not gb: continue
            hb = np.zeros(243, dtype=bool)
            for x in gb: hb |= (WORDS5[:, x] == 0)
            k |= ((WORDS5[:, 0] == b) & hb)
        cert = pool_full.certify_branch(~k, 7, max_depth=1)
        case_d1.append({"shape": [n0, n1, n2], "k_size": int(k.sum()), "proof": cert})
    print(f"Case (d=1, S_AB=3): 4/4 shapes certified (pool_full={len(pool_full.pool)}, total dt={time.time()-t0:.2f}s)")

    out = {
        "schema": "pc1816_r9_thm1_5x8_sab_ge3_v1",
        "pools": {
            "full": {"family": "full", "vectors": pool_full.pool},
            "aa01": {"family": ["aa", 0, 0, 1, 0], "vectors": pool_aa01.pool},
            "aa02": {"family": ["aa", 0, 2, 1, 0], "vectors": pool_aa02.pool},
        },
        "case_1a": case_1a,
        "case_1b": case_1b,
        "case_2a": case_2a,
        "case_2b_k1": case_2b_k1,
        "case_2b_k0": case_2b_k0,
        "case_2c": case_2c,
        "case_d1_sab3": case_d1,
        "stats": {
            "pool_sizes": {
                "full": len(pool_full.pool),
                "aa01": len(pool_aa01.pool),
                "aa02": len(pool_aa02.pool),
            },
            "lp_calls": {
                "full": pool_full.lp_calls,
                "aa01": pool_aa01.lp_calls,
                "aa02": pool_aa02.lp_calls,
            },
            "pool_hits": {
                "full": pool_full.pool_hits,
                "aa01": pool_aa01.pool_hits,
                "aa02": pool_aa02.pool_hits,
            },
            "gen_seconds": round(time.time() - t0, 3),
        },
    }
    p_out = CERTS / "thm_5x8_sab_ge3.json.gz"
    with gzip.open(p_out, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(out, fh, separators=(",", ":"))
    print(f"Wrote {p_out} ({p_out.stat().st_size:,} bytes)")


def generate_thm2_4mask():
    """Certify that NO 4 unitary 2-col masks on {0,1,2}^4 (81 words) cover all 81 words!"""
    t0 = time.time()
    print("\n=== Generating Theorem T2 exact 4-mask impossibility certificate on {0,1,2}^4 ===")
    m2_ints, M2 = build_M2_m4()
    pool = FarkasPool("m4_2col", M2, 81)
    # Fix m_1 WLOG to EITHER canonical (2,2) [{0,1}|{2,3}, a=(0,0,0,0)] OR canonical (1,3) [{0}|{1,2,3}, a=(0,0,0,0)]!
    k_22 = ((WORDS4[:, 0] == 0) | (WORDS4[:, 1] == 0)) & ((WORDS4[:, 2] == 0) | (WORDS4[:, 3] == 0))
    k_13 = (WORDS4[:, 0] == 0) & ((WORDS4[:, 1] == 0) | (WORDS4[:, 2] == 0) | (WORDS4[:, 3] == 0))
    cases = []
    for name, k1 in (("2_2", k_22), ("1_3", k_13)):
        # Depth <= 3 tree (at depth 2, 1 mask left -> trivial check if any single mask covers U, or Farkas with k_rem=1!)
        cert = pool.certify_branch(~k1, 3, max_depth=3)
        cases.append({"shape": name, "k1_size": int(k1.sum()), "proof": cert})
    out = {
        "schema": "pc1816_r9_thm2_4mask_m4_v1",
        "pool": pool.pool,
        "cases": cases,
        "stats": {
            "n_masks": len(m2_ints),
            "pool_size": len(pool.pool),
            "lp_calls": pool.lp_calls,
            "pool_hits": pool.pool_hits,
            "gen_seconds": round(time.time() - t0, 3),
        },
    }
    p_out = CERTS / "thm_a0star_4mask.json.gz"
    with gzip.open(p_out, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(out, fh, separators=(",", ":"))
    print(f"Wrote {p_out} ({p_out.stat().st_size:,} bytes, pool={len(pool.pool)}, dt={time.time()-t0:.2f}s)")


if __name__ == "__main__":
    generate_thm1()
    generate_thm2_4mask()
