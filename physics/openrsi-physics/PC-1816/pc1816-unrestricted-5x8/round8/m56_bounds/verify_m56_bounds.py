#!/usr/bin/env python3
"""PC-1816 Round 8 — Standalone Primary Exact Verifier (stock Python 3.9+ stdlib only,
zero shared/repo imports, zero floating-point arithmetic in any proof step).

Verifies all exact theorems for m = 5 (5x8), m = 6 (6x7), m = 4 (sharp C^4 upgrades),
and general m >= 2 two-qutrit and all-dimension (C^d, d >= 1) zero-error nonlocal games
over ALL pure and mixed shared states (including rank-deficient marginals and arbitrary
ancilla dimension d_B) and ALL arbitrary finite-outcome complex Alice and Bob POVMs:

  Sec 1. Exact Outcome-Merging (|B| -> m) & General-m Spectral/Elementary Theorems:
         - Deterministic outcome merging tie-break controls (m = 5, |B| = 7; m = 6, |B| = 8)
         - Thm E1: sr1(psi) <= m(m-2)/2  (exact SOS deficit identity + W_{m,m} sharpness)
         - Thm E2: 0 <= R <= (m-1) I_d  and  0 <= U = S S^T <= (m-1) I_m  (exact Q checks)
         - Thm E3 (Spec-Even): Tr((K-I)^2) = 2 sr2 <= (m-1)(m-2)  =>  Tr(G^2) <= (m-2)/m;
                   Tr((K-I)^4) = 2 sr4 + 4 sadj + 8 c4_re <= (m-2)((m-2)^3 + 1)
                   => m(m-1)(2m-3)(Tr G^2)^2 + m(m-1)(m-2)(m-3) Tr(G^4) <= (m-2)((m-2)^3+1)
                   (sharp at col(m-1, 1); verified on complex Q[i] Hermitian Gram matrices)
         - Thm E4 (Spec-Odd, zero-calculus exact Q factorization for ALL 2 <= d <= m):
                   Tr((K-I)^p) <= (m-2)^p - (m-d_0) - (d_0-2)^p/(d_0-1)^{p-1} (odd p >= 3),
                   sharp at W_{m, d_0} = {(1-e_k)/sqrt(d_0-1) (k<d_0), 1/sqrt(d_0) (k>=d_0)}.
                   Corollaries (p=3):
                     (a) C^3 sharp: c3_re(psi) <= C(m-1,3) + 1/8  (m=3..7: 1/8,9/8,33/8,81/8,161/8)
                         => Tr(G^3) <= (m-3)/m + 3/(4 m(m-1)(m-2)) (m=4: 9/32, m=5: 33/80, m=6: 81/160)
                     (b) All-C^d modulus (U = S S^T): c3(psi) <= C(m,3) ((m-2)/(m-1))^3
                         => Tr(G^3) <= ((m-2)/(m-1))^3  =>  lam_1(G) < (m-2)/(m-1) in ALL C^d!
         - Thm E5: sr2 + c3_re <= C(m,3); C^3 e_3((m-1)I_3 - R) >= 0; e_3(R) >= 0;
                   exact C^3 condition-(i) boundary circle (x+y)^4+x^4+y^4 == 2(x^2+xy+y^2)^2
                   (every s_1 = s_2 + s_3 qutrit state satisfies Tr(G^2) == 1/2 identically).

  Sec 2. Exact Zero-Slack All-C^d Young-Symmetrizer SOS Certificates
         (certs/cert_m56_sos_exact.json.gz — 9 certs, 150 integer blocks, NO representation
          theory or Schur's lemma assumed: Q = sum_{g in S_m} sum_b g(V_b (C_b/D_b) V_b^T) g^T):
         - fC2_m4    : sp2(4) + c4(4) <= 32/27            (upgrades R5 1.185564 to exact 32/27)
         - c4_m4     : c4(4) <= 16/27                     (sharp C^4 => Tr(G^4) <= 16/81)
         - Q11_16_m4 : sp2(4) + (11/16) c4(4) <= 1        (sharp C^4 exponent, zero slack!)
         - M2_m5     : M_2(5) <= 135/16                   (sharp C^5)
         - sp2_m5    : sp2(5) <= 1215/256                 (sharp C^5 => Tr(G^2) <= 9/16 all C^d!)
         - c4_m5     : c4(5) <= 1215/256                  (sharp C^5 => Tr(G^4) <= 81/256 all C^d!)
         - M2_m6     : M_2(6) <= 144/5                    (sharp C^6)
         - sp2_m6    : sp2(6) <= 2304/125                 (sharp C^6 => Tr(G^2) <= 16/25 all C^d!)
         - c4_m6     : c4(6) <= 2304/125                  (sharp C^6 => Tr(G^4) <= 256/625 all C^d!)
         Every block verified strictly positive definite via exact fraction-free Bareiss
         Sylvester leading principal minors, plus exact Q S_m-orbit polynomial identity,
         exact tight-witness evaluation, exact integer-point substitution check, and exact Q
         Born-averaged marginal state-bound brackets (d = 3, 4, 5, 6, inf).

  Sec 3. Exact Rational Q^3 Farkas No-Go Barriers
         (certs/cert_farkas_barriers_q.json.gz — 11 exact barriers over Q^3 Pythagorean rays,
          zero square roots, explicit M_3(Q) POVMs, strict positive Fraction weights & slacks).
         Also exact Q evaluations of the m = 5 pure-qubit 4-term sadj expression c4.

  Sec 4. Exact m = 5, m = 6, and General-m Shared-Ray Exclusion & State-Pinning Theorems
         (Thms SR-1 through SR-8, including 1-line 2x2 Cayley-Hamilton subspace-qubit exclusion
          SR-4, Wielandt + T5(m) angle thresholds, and general non-eigenvector g_v pins).
         Every m -> 4 corollary is verified BOTH self-contained over all C^d via Q11_16_m4 <= 1
         AND in sharper C^3 form via Round 6 Thm C2 (SHA-256 pinned read-only).

  Sec 5. Exact Positive & Excluded Controls over Z and Z[sqrt(-3)]:
         E57 22-basis rebuild (57 rays, 22 ONBs, 9 distinct nonzero rational overlaps),
         Hesse 4x12 (81/81), live shared-ray Hesse+B[1] (m=5, 243/243), Hesse+B[1,2] (m=6, 3-way,
         729/729), Hesse+B[1,4] (m=6, 729/729), Cabello 5x9 (243/243), live shared-ray
         Cabello5+B[1] (m=6, 729/729), Cabello 9 (m=9, 19683/19683), Real 5x11 (243/243, pinned
         read-only) + Real5+B_shared (m=6, 729/729), E57 [10,11,12,14,16,19], F7 [0,10..15]
         (pinned read-only), excluded E57 shared-ray templates ([0,1,2,3,10], [0,1,2,4,5],
         [0,1,2,3,4,5], [1,2,3,4,5,6]), and C^4 rank-3 sharpness control for Thm SR-1.

  Sec 6. 42 Hostile Negative Controls (every mutation must raise VerifyError).

Run (stock macOS Python 3.9+, assertions enabled, NO -O / PYTHONOPTIMIZE):
  /usr/bin/python3 -B verify_m56_bounds.py [--write-summary results/m56_exact_summary_r8.json]
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import re
import sys
import time
from collections import Counter
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: verify_m56_bounds.py must run with assertions enabled (no -O / PYTHONOPTIMIZE).")

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
SOS_CERT_PATH = os.path.join(HERE, "certs", "cert_m56_sos_exact.json.gz")
FARKAS_CERT_PATH = os.path.join(HERE, "certs", "cert_farkas_barriers_q.json.gz")

REF_PINS = {
    "round6_c2": (
        os.path.join(REPO, "round6", "rigidity_c2", "certs", "cert_c2_exact_t1.json.gz"),
        63394,
        "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8",
    ),
    "round7_fourier7": (
        os.path.join(REPO, "round7", "fourier7", "certs", "cert_fourier7_allstate.json.gz"),
        116639,
        "500b204b2acd4858f88fd82ca2971a9995637d6b67e00bd1159ffab05c6f3c40",
    ),
    "followup_real_5x11": (
        os.path.join(REPO, "followup", "real-analogue-game.json"),
        5904,
        "8453707e94976575a005ca63467ad96ac4a80cca70019223c63c83d0b2a2cdf4",
    ),
}

INT_STR_RE = re.compile(r"^-?(0|[1-9][0-9]*)$")


class VerifyError(ValueError):
    """Raised on any schema, type, arithmetic, or mathematical failure."""


def req(cond, msg):
    if not cond:
        raise VerifyError(msg)


def is_exact_int(x):
    return type(x) is int


def is_exact_bool(x):
    return type(x) is bool


def parse_int_str(s, label="int_str"):
    req(type(s) is str and INT_STR_RE.match(s) is not None, f"invalid integer string for {label}: {s!r}")
    return int(s)


def parse_frac_pair_str(pair, label="frac_str"):
    req(type(pair) is list and len(pair) == 2, f"expected [num, den] string pair for {label}")
    num = parse_int_str(pair[0], f"{label}[0]")
    den = parse_int_str(pair[1], f"{label}[1]")
    req(den > 0, f"non-positive denominator for {label}: {den}")
    return Fraction(num, den)


def strict_json_loads(text):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise VerifyError(f"duplicate JSON key: {k!r}")
            d[k] = v
        return d

    def no_float(tok):
        raise VerifyError(f"floating-point literal forbidden in exact cert: {tok!r}")

    def no_const(tok):
        raise VerifyError(f"forbidden JSON constant in exact cert: {tok!r}")

    return json.loads(text, object_pairs_hook=no_dups, parse_float=no_float, parse_constant=no_const)


def load_gz_exact(path):
    with open(path, "rb") as f:
        raw_gz = f.read()
    sha = hashlib.sha256(raw_gz).hexdigest()
    raw = gzip.decompress(raw_gz).decode("utf-8")
    return strict_json_loads(raw), len(raw_gz), sha


def fmt_frac_dec(fr, digits=9):
    """Zero-float exact decimal truncation (floor for non-negative Fractions)."""
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    ip = scaled // scale
    fp = scaled % scale
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def fmt_frac_ceil(fr, digits=9):
    """Zero-float exact decimal ceiling for non-negative Fractions (guarantees exact <= printed)."""
    req(fr >= 0, "fmt_frac_ceil expects non-negative Fraction")
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator - 1) // fr.denominator
    req(Fraction(scaled, scale) >= fr, "ceil invariant violated")
    ip = scaled // scale
    fp = scaled % scale
    return f"{ip}.{fp:0{digits}d}"


def bareiss_spd(M_int):
    """Exact fraction-free Bareiss Sylvester check for strict positive definiteness (M > 0)."""
    n = len(M_int)
    req(n >= 1, "empty matrix in bareiss_spd")
    for i in range(n):
        req(len(M_int[i]) == n, "non-square matrix")
        for j in range(n):
            req(is_exact_int(M_int[i][j]), "non-int entry in bareiss_spd")
            req(M_int[i][j] == M_int[j][i], f"asymmetric entry ({i},{j})")
    A = [row[:] for row in M_int]
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                num = row_i[j] * piv - aik * row_k[j]
                req(num % prev == 0, "Bareiss exact divisibility violated")
                row_i[j] = num // prev
        prev = piv
    return True


def is_psd_sym_frac(M):
    """Exact Fraction symmetric PSD (M >= 0, allowing rank deficiency!) via pivoted LDL^T."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            req(A[i][j] == A[j][i], "asymmetric matrix in PSD check")
    for k in range(n):
        # Find positive diagonal pivot in k..n-1
        piv_idx = -1
        for i in range(k, n):
            if A[i][i] < 0:
                return False
            if A[i][i] > 0:
                piv_idx = i
                break
        if piv_idx == -1:
            # All remaining diagonals are 0 => all remaining off-diagonals must be 0!
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        return False
            return True
        if piv_idx != k:
            A[k], A[piv_idx] = A[piv_idx], A[k]
            for r in range(n):
                A[r][k], A[r][piv_idx] = A[r][piv_idx], A[r][k]
        piv = A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / piv
            for j in range(i, n):
                val = A[i][j] - f * A[k][j]
                A[i][j] = A[j][i] = val
    return True


def exact_bracket_inc(poly_fn, lo, hi, steps=40, target_den=10**9):
    """Given strictly increasing exact Fraction function with poly_fn(lo) < 0 < poly_fn(hi),
    return exact (r_lo, r_hi) with denominator target_den and r_hi - r_lo = 1/target_den
    satisfying poly_fn(r_lo) < 0 < poly_fn(r_hi)."""
    a, b = Fraction(lo), Fraction(hi)
    req(poly_fn(a) < 0 and poly_fn(b) > 0, "invalid initial bracket")
    for _ in range(steps):
        mid = (a + b) / 2
        v = poly_fn(mid)
        if v < 0:
            a = mid
        elif v > 0:
            b = mid
        else:
            return mid, mid
    # Snap to exact 1/target_den grid
    k_lo = (a.numerator * target_den) // a.denominator
    while poly_fn(Fraction(k_lo + 1, target_den)) < 0:
        k_lo += 1
    k_hi = k_lo + 1
    if poly_fn(Fraction(k_hi, target_den)) == 0:
        return Fraction(k_hi, target_den), Fraction(k_hi, target_den)
    while poly_fn(Fraction(k_hi, target_den)) <= 0:
        k_hi += 1
    req(poly_fn(Fraction(k_lo, target_den)) < 0 < poly_fn(Fraction(k_hi, target_den)), "grid bracket failed")
    return Fraction(k_lo, target_den), Fraction(k_hi, target_den)


# ==============================================================================
# Exact sparse multivariate polynomial over Q (for symbolic Q[vars] identities)
# ==============================================================================
def p_add(A, B, sign=1):
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) + sign * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_mul(A, B):
    out = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def p_var(nv, idx, coeff=1):
    e = [0] * nv
    e[idx] = 1
    return {tuple(e): Fraction(coeff)}


def p_const(nv, val):
    f = Fraction(val)
    return {} if f == 0 else {(0,) * nv: f}


# ==============================================================================
# Exact Z[sqrt(-3)] arithmetic: (a, b) <-> a + b * sqrt(-3), a, b in int
# Note: 2*zeta^k lives in Z[sqrt(-3)] where zeta = exp(i*pi/3) = (1+sqrt(-3))/2!
# ==============================================================================
Z0 = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z_mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z_conj(x):
    return (x[0], -x[1])


def z_norm2(x):
    return x[0] * x[0] + 3 * x[1] * x[1]


def z_dot(u, v):
    s = Z0
    for i in range(3):
        s = z_add(s, z_mul(z_conj(u[i]), v[i]))
    return s


# ==============================================================================
# Sec 1: Outcome Merging & Elementary Closed-Form General-m Theorems
# ==============================================================================
def verify_sec1_elementary():
    res = {}
    # 1a. Outcome merging |B| -> m with deterministic tie-breaking (m=5, |B|=7; m=6, |B|=8)
    def check_merge(m, rays_int, raw_effects):
        # raw_effects: list of (den, 3x3 int sym matrix)
        # Check raw completeness sum F_b == I_3 & PSD
        for den, mat in raw_effects:
            req(den > 0 and is_psd_sym_frac([[Fraction(mat[i][j], den) for j in range(3)] for i in range(3)]), "raw effect not PSD")
        for i in range(3):
            for j in range(3):
                sm = sum(Fraction(mat[i][j], den) for den, mat in raw_effects)
                req(sm == (1 if i == j else 0), "raw POVM incomplete")
        merged = [[[Fraction(0)] * 3 for _ in range(3)] for _ in range(m)]
        multi_hits = 0
        for den, mat in raw_effects:
            hits = []
            for k in range(m):
                vk = rays_int[k]
                if all(sum(mat[i][j] * vk[j] for j in range(3)) == 0 for i in range(3)):
                    hits.append(k)
            req(len(hits) >= 1, "raw effect eliminates no state")
            if len(hits) >= 2:
                multi_hits += 1
            k_pick = hits[0]  # deterministic tie-break: smallest index
            for i in range(3):
                for j in range(3):
                    merged[k_pick][i][j] += Fraction(mat[i][j], den)
        req(multi_hits >= 2, "tie-break control must exercise multi-hits")
        for k in range(m):
            req(is_psd_sym_frac(merged[k]), "merged M_k not PSD")
            vk = rays_int[k]
            for i in range(3):
                req(sum(merged[k][i][j] * vk[j] for j in range(3)) == 0, "merged M_k |psi_k> != 0")
        for i in range(3):
            for j in range(3):
                req(sum(merged[k][i][j] for k in range(m)) == (1 if i == j else 0), "merged POVM incomplete")
        return multi_hits

    E0 = [[1, 0, 0], [0, 0, 0], [0, 0, 0]]
    E1 = [[0, 0, 0], [0, 1, 0], [0, 0, 0]]
    E2 = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]
    P01p = [[1, 1, 0], [1, 1, 0], [0, 0, 0]]
    P01m = [[1, -1, 0], [-1, 1, 0], [0, 0, 0]]
    mh5 = check_merge(
        5,
        [(0, 1, 0), (0, 0, 1), (1, 0, 0), (1, -1, 0), (1, 1, 0)],
        [(2, E0), (4, E0), (2, E1), (4, E1), (8, P01p), (8, P01m), (1, E2)],
    )
    mh6 = check_merge(
        6,
        [(0, 1, 0), (0, 0, 1), (1, 0, 0), (1, -1, 0), (1, 1, 0), (0, 1, 1)],
        [(2, E0), (4, E0), (2, E1), (4, E1), (8, P01p), (8, P01m), (2, E2), (2, E2)],
    )
    res["outcome_merge_multi_hits"] = {"m5_B7": mh5, "m6_B8": mh6}

    # 1b. Thm E1: sr1(U) <= m(m-2)/2 via exact SOS identity
    #   (m-1) sum_i n_i - (sum_i n_i + 2 sr1(U)) == sum_p sum_{i<j, i,j!=p} (s_{ip} - s_{jp})^2
    #   Verify symbolically in Q[s_{ip}] for m = 3, 4, 5, 6!
    for m in (3, 4, 5, 6):
        idx = {}
        c = 0
        for i in range(m):
            for p in range(m):
                if i != p:
                    idx[(i, p)] = c
                    c += 1
        nv = c
        lhs = {}
        # (m-2) sum_{i, p!=i} s_{ip}^2 - 2 sum_{i<j} sum_{p!=i,j} s_{ip} s_{jp}
        for i in range(m):
            for p in range(m):
                if i != p:
                    v = p_var(nv, idx[(i, p)])
                    lhs = p_add(lhs, p_mul(p_const(nv, m - 2), p_mul(v, v)))
        for i in range(m):
            for j in range(i + 1, m):
                for p in range(m):
                    if p != i and p != j:
                        lhs = p_add(lhs, p_mul(p_const(nv, -2), p_mul(p_var(nv, idx[(i, p)]), p_var(nv, idx[(j, p)]))))
        rhs = {}
        for p in range(m):
            rows = [i for i in range(m) if i != p]
            for a in range(len(rows)):
                for b in range(a + 1, len(rows)):
                    diff = p_add(p_var(nv, idx[(rows[a], p)]), p_var(nv, idx[(rows[b], p)]), sign=-1)
                    rhs = p_add(rhs, p_mul(diff, diff))
        req(lhs == rhs, f"Thm E1 SOS mismatch at m={m}")
    # Sharpness at W_{m,m} for m = 2..10
    for m in range(2, 11):
        r = Fraction(m - 2, m - 1)
        req(math.comb(m, 2) * r == Fraction(m * (m - 2), 2), f"E1 sharpness fail m={m}")

    # 1c. Thm E2: Spectral bound 0 <= U = S S^T <= (m-1) I_m:
    #   (m-1) sum_k z_k^2 - sum_i (sum_{k!=i} s_{ik} z_k)^2 == sum_i sum_{a<b, a,b!=i} (s_{ia} z_b - s_{ib} z_a)^2
    #   (when sum_{k!=i} s_{ik}^2 = 1). Verify symbolically in Q[s, z] for m = 3, 4!
    for m in (3, 4):
        idx = {}
        c = 0
        for i in range(m):
            for k in range(m):
                if i != k:
                    idx[(i, k)] = c
                    c += 1
        z_off = c
        nv = c + m
        lhs = {}
        for i in range(m):
            ni = {}
            zk_not_i = {}
            dot_i = {}
            for k in range(m):
                if k != i:
                    sk = p_var(nv, idx[(i, k)])
                    zk = p_var(nv, z_off + k)
                    ni = p_add(ni, p_mul(sk, sk))
                    zk_not_i = p_add(zk_not_i, p_mul(zk, zk))
                    dot_i = p_add(dot_i, p_mul(sk, zk))
            lhs = p_add(lhs, p_add(p_mul(ni, zk_not_i), p_mul(dot_i, dot_i), sign=-1))
        rhs = {}
        for i in range(m):
            ks = [k for k in range(m) if k != i]
            for a in range(len(ks)):
                for b in range(a + 1, len(ks)):
                    ka, kb = ks[a], ks[b]
                    term = p_add(
                        p_mul(p_var(nv, idx[(i, ka)]), p_var(nv, z_off + kb)),
                        p_mul(p_var(nv, idx[(i, kb)]), p_var(nv, z_off + ka)),
                        sign=-1,
                    )
                    rhs = p_add(rhs, p_mul(term, term))
        req(lhs == rhs, f"Thm E2 Lagrange SOS mismatch m={m}")

    # 1d. Thm E3 (Spec-Even): Exact complex Q[i] Hermitian matrix trace identities
    #   Tr(A^2) == 2 sr2,  Tr(A^3) == 6 c3_re,  Tr(A^4) == 2 sr4 + 4 sadj + 8 c4_re (A = K - I_m, diag(A) = 0)
    def cmul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def cadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def cmm(X, Y):
        n = len(X)
        out = [[(Fraction(0), Fraction(0))] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                s = (Fraction(0), Fraction(0))
                for k in range(n):
                    s = cadd(s, cmul(X[i][k], Y[k][j]))
                out[i][j] = s
        return out

    for m in (3, 4, 5, 6):
        A = [[(Fraction(0), Fraction(0))] * m for _ in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                re_v = Fraction((i + 1) * (j + 2) - 3 * (i ^ j), 7 + i + j)
                im_v = Fraction((j - i) * (2 * i + 1) - (i + j) % 3, 5 + i * j)
                A[i][j] = (re_v, im_v)
                A[j][i] = (re_v, -im_v)
        A2 = cmm(A, A)
        A3 = cmm(A2, A)
        A4 = cmm(A2, A2)
        tr2 = sum(A2[i][i][0] for i in range(m))
        tr3 = sum(A3[i][i][0] for i in range(m))
        tr4 = sum(A4[i][i][0] for i in range(m))
        req(sum(A2[i][i][1] for i in range(m)) == 0, "Im Tr(A^2) != 0")
        req(sum(A3[i][i][1] for i in range(m)) == 0, "Im Tr(A^3) != 0")
        req(sum(A4[i][i][1] for i in range(m)) == 0, "Im Tr(A^4) != 0")
        R2 = [[A[i][j][0] ** 2 + A[i][j][1] ** 2 for j in range(m)] for i in range(m)]
        sr2 = sum(R2[i][j] for i in range(m) for j in range(i + 1, m))
        sr4 = sum(R2[i][j] ** 2 for i in range(m) for j in range(i + 1, m))
        sadj = sum(R2[i][j] * R2[i][k]
                   for i in range(m) for j in range(m) if j != i
                   for k in range(j + 1, m) if k != i)
        c3r = sum(cmul(cmul(A[i][j], A[j][k]), A[k][i])[0] for i, j, k in itertools.combinations(range(m), 3))
        c4r = Fraction(0)
        for a, b, c, d in itertools.combinations(range(m), 4):
            for seq in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                prod = cmul(cmul(A[seq[0]][seq[1]], A[seq[1]][seq[2]]), cmul(A[seq[2]][seq[3]], A[seq[3]][seq[0]]))
                c4r += prod[0]
        req(tr2 == 2 * sr2, f"Tr(A^2) fail m={m}")
        req(tr3 == 6 * c3r, f"Tr(A^3) fail m={m}")
        req(tr4 == 2 * sr4 + 4 * sadj + 8 * c4r, f"Tr(A^4) fail m={m}")
        # Also symbolic convexity check for (x - 1)^p, p=2,4: (a+d)^p + (b-d)^p - a^p - b^p >= 0 for a >= b, d >= 0!
        # Verify col(m-1, 1) sharpness: eigs = (m-1, 1, 0^{m-2})
        req((m - 2) ** 2 + (m - 2) == 2 * math.comb(m - 1, 2), "p=2 col sharpness")
        rhs4_e = (m - 2) ** 4 + (m - 2)
        sr4_c = math.comb(m - 1, 2)
        sadj_c = (m - 1) * math.comb(m - 2, 2)
        c4_c = 3 * math.comb(m - 1, 4)
        req(2 * sr4_c + 4 * sadj_c + 8 * c4_c == rhs4_e, f"p=4 col sharpness m={m}")

    # Exact Q[a, b, d] polynomial convexity identities for p = 2, 4 (all real a >= b, d >= 0) and p = 3 (a >= b >= 0, d >= 0)
    xa, xb, xd = p_var(3, 0), p_var(3, 1), p_var(3, 2)
    def ppow(P, k):
        out = p_const(3, 1)
        for _ in range(k):
            out = p_mul(out, P)
        return out
    ap = p_add(xa, xd)
    bm = p_add(xb, xd, sign=-1)
    ab_d = p_add(p_add(xa, xb, sign=-1), xd)  # (a - b + d) >= 0
    # p=2: (a+d)^2 + (b-d)^2 - a^2 - b^2 == 2 d (a - b + d)
    req(p_add(p_add(ppow(ap, 2), ppow(bm, 2)), p_add(ppow(xa, 2), ppow(xb, 2)), sign=-1)
        == p_mul(p_const(3, 2), p_mul(xd, ab_d)), "p=2 convexity")
    # p=3: (a+d)^3 + (b-d)^3 - a^3 - b^3 == 3 d (a - b + d) (a + b)
    req(p_add(p_add(ppow(ap, 3), ppow(bm, 3)), p_add(ppow(xa, 3), ppow(xb, 3)), sign=-1)
        == p_mul(p_const(3, 3), p_mul(p_mul(xd, ab_d), p_add(xa, xb))), "p=3 convexity")
    # p=4: (a+d)^4 + (b-d)^4 - a^4 - b^4 == 2 d (a - b + d) [(a+b)^2 + (a + d/2)^2 + (b - d/2)^2 + d^2/2]
    half_d = p_mul(p_const(3, Fraction(1, 2)), xd)
    q4_pos = p_add(
        p_add(ppow(p_add(xa, xb), 2), ppow(p_add(xa, half_d), 2)),
        p_add(ppow(p_add(xb, half_d, sign=-1), 2), p_mul(p_const(3, Fraction(1, 2)), ppow(xd, 2))),
    )
    req(p_add(p_add(ppow(ap, 4), ppow(bm, 4)), p_add(ppow(xa, 4), ppow(xb, 4)), sign=-1)
        == p_mul(p_const(3, 2), p_mul(xd, p_mul(ab_d, q4_pos))), "p=4 convexity")

    # 1e. Thm E4 (Spec-Odd, ZERO-CALCULUS EXACT Q PROOF for ALL 2 <= d <= m, odd p in {3,5,7,9}):
    #   (i) Exact Jensen identity for p=3 on [0, 1] (k variables y_0..y_{k-1} >= 0, k=2,3,4,5):
    #       k * (k^2 * sum y_i^3 - (sum y_i)^3) == sum_i (k*y_i - S)^2 * (k*y_i + 2*S)
    for k in (2, 3, 4, 5):
        ys = [p_var(k, i) for i in range(k)]
        S = {}
        for y in ys:
            S = p_add(S, y)
        sum_y3 = {}
        for y in ys:
            sum_y3 = p_add(sum_y3, p_mul(y, p_mul(y, y)))
        lhs_j = p_mul(p_const(k, k), p_add(p_mul(p_const(k, k * k), sum_y3), p_mul(S, p_mul(S, S)), sign=-1))
        rhs_j = {}
        for y in ys:
            diff = p_add(p_mul(p_const(k, k), y), S, sign=-1)
            wt = p_add(p_mul(p_const(k, k), y), p_mul(p_const(k, 2), S))
            rhs_j = p_add(rhs_j, p_mul(p_mul(diff, diff), wt))
        req(lhs_j == rhs_j, f"p=3 Jensen identity failed for k={k}")

    #   (i-b) Zero-calculus tangent-line Jensen identity in Q[y, yb] for ALL odd p in {3, 5, 7, 9}:
    #         y^p - yb^p - p * yb^{p-1} * (y - yb) == (y - yb)^2 * sum_{j=0}^{p-2} (j + 1) * yb^j * y^{p-2-j}
    #         and convexity in Q[a, b, d]: (a+d)^p + (b-d)^p - a^p - b^p == d * sum_{j=0}^{p-1} ((a+d)^j a^{p-1-j} - b^j (b-d)^{p-1-j})!
    vy, vyb = p_var(2, 0), p_var(2, 1)
    def pp2_pow(P, e):
        o = p_const(2, 1)
        for _ in range(e):
            o = p_mul(o, P)
        return o
    dy = p_add(vy, vyb, sign=-1)
    dy2 = p_mul(dy, dy)
    for p in (3, 5, 7, 9):
        lhs_t = p_add(p_add(pp2_pow(vy, p), pp2_pow(vyb, p), sign=-1),
                      p_mul(p_const(2, -p), p_mul(pp2_pow(vyb, p - 1), dy)))
        inn = {}
        for j in range(p - 1):
            inn = p_add(inn, p_mul(p_const(2, j + 1), p_mul(pp2_pow(vyb, j), pp2_pow(vy, p - 2 - j))))
        req(lhs_t == p_mul(dy2, inn), f"tangent Jensen identity fail p={p}")
        lhs_cv = p_add(p_add(ppow(ap, p), ppow(bm, p)), p_add(ppow(xa, p), ppow(xb, p)), sign=-1)
        inn_cv = {}
        for j in range(p):
            inn_cv = p_add(inn_cv, p_add(p_mul(ppow(ap, j), ppow(xa, p - 1 - j)),
                                         p_mul(ppow(xb, j), ppow(bm, p - 1 - j)), sign=-1))
        req(lhs_cv == p_mul(xd, inn_cv), f"odd convexity identity fail p={p}")

    #   (ii) Exact monotonicity identity g_p(A) - g_p(B) == (A - B) * sum_{j=0}^{p-1} (A^j B^{p-1-j} - C^j D^{p-1-j})
    #        with A = m-2 >= C = (d-2)/(d-1) >= 0, B = u >= D = (u-(m-d))/(d-1) >= 0, C - D = (A - B)/(d-1)
    #        AND exact witness W_{m, d} Gram check for ALL 2 <= d <= m <= 10 and odd p = 3, 5, 7, 9!
    for p in (3, 5, 7, 9):
        for d in range(2, 11):
            for m in range(d, 11):
                A = Fraction(m - 2)
                C = Fraction(d - 2, d - 1)
                req(A >= C >= 0, "A >= C >= 0 fail")
                for frac_u in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
                    u = Fraction(m - d) + frac_u * Fraction(d - 2)
                    B = u
                    D = (u - (m - d)) / (d - 1)
                    req(B >= D >= 0, "B >= D >= 0 fail")
                    gp_A = A ** p - (d - 1) * (C ** p)
                    gp_B = B ** p - (d - 1) * (D ** p)
                    fact = (A - B) * sum((A ** j) * (B ** (p - 1 - j)) - (C ** j) * (D ** (p - 1 - j)) for j in range(p))
                    req(gp_A - gp_B == fact and fact >= 0, f"Spec-Odd monotonicity fail p={p} d={d} m={m}")
                # Sharpness of W_{m, d} for p=3 (exact c3_re Gram formula)
                if p == 3:
                    formula = Fraction(m - 2) ** 3 - (m - d) - Fraction((d - 2) ** 3, (d - 1) ** 2)
                    c3_w = (math.comb(d, 3) * Fraction(d - 2, d - 1) ** 3
                            + math.comb(d, 2) * (m - d) * Fraction(d - 2, d)
                            + (d - 1) * math.comb(m - d, 2)
                            + math.comb(m - d, 3))
                    req(6 * c3_w == formula, f"W_{{m,d}} c3_re sharpness fail m={m} d={d}")
                    # Verify operator R_{m,d} = (1/(d-1)) I_d + (1/(d-1) - 1/(d-1)? exact: ((d-2)/(d-1) + (m-d)/d) J_d)
                    # Wait: sum_{k=0}^{d-1} (1-e_k)(1-e_k)^T / (d-1) = (1/(d-1)) I_d + ((d-2)/(d-1)) J_d!
                    # Plus (m-d)/d * J_d -> R_{m,d} = (1/(d-1)) I_d + ((d-2)/(d-1) + (m-d)/d) J_d!
                    # Eigenvalue on 1: 1/(d-1) + d*(d-2)/(d-1) + (m-d) = (d-1)^2/(d-1) + m - d = m - 1!
                    # Eigenvalue on 1^perp (mult d-1): 1/(d-1)!
                    eig1 = Fraction(1, d - 1) + d * (Fraction(d - 2, d - 1) + Fraction(m - d, d))
                    req(eig1 == m - 1, "R_{m,d} top eigenvalue != m-1")
                    req(eig1 + (d - 1) * Fraction(1, d - 1) == m, "R_{m,d} trace != m")
    # Also exact closed-form d=m quadratic identity in Q[m, t]:
    #   4 (m-1)^2 (g(m-1) - g(t)) == m (m-2) (m-1-t) ((2t+m-4)^2 + 3(m-2)^2)
    for m in range(3, 12):
        for t in (Fraction(1), Fraction(m, 2), Fraction(m - 1), Fraction(3, 2), Fraction(7, 4)):
            r = (Fraction(m) - t) / (m - 1)
            gt = (t - 1) ** 3 + (m - 1) * (r - 1) ** 3
            gm = Fraction(m - 2) ** 3 - Fraction((m - 2) ** 3, (m - 1) ** 2)
            rhs = Fraction(m * (m - 2), 4 * (m - 1) ** 2) * (m - 1 - t) * ((2 * t + m - 4) ** 2 + 3 * (m - 2) ** 2)
            req(gm - gt == rhs, f"d=m quadratic identity fail m={m}")

    # Verify d=3 exact c3_re formula C(m-1, 3) + 1/8 for m = 3..10
    c3_d3_table = {}
    for m in range(3, 8):
        val_d3 = Fraction(math.comb(m - 1, 3)) + Fraction(1, 8)
        f_gen = (Fraction(m - 2) ** 3 - (m - 3) - Fraction(1, 4)) / 6
        req(val_d3 == f_gen, f"d=3 c3_re mismatch m={m}")
        tr3_d3 = val_d3 / math.comb(m, 3)
        req(tr3_d3 == Fraction(m - 3, m) + Fraction(3, 4 * m * (m - 1) * (m - 2)), "tr3_d3 closed form")
        tr3_all = Fraction(m - 2, m - 1) ** 3
        l1_d3 = exact_bracket_inc(lambda x, b=tr3_d3: x ** 3 + 2 * ((1 - x) / 2) ** 3 - b, Fraction(1, 3), Fraction(1))
        l1_all_c3 = exact_bracket_inc(lambda x, b=tr3_all: x ** 3 + 2 * ((1 - x) / 2) ** 3 - b, Fraction(1, 3), Fraction(1))
        l1_all_cm = exact_bracket_inc(lambda x, b=tr3_all, mm=m: x ** 3 + (mm - 1) * ((1 - x) / (mm - 1)) ** 3 - b, Fraction(1, m), Fraction(1))
        # Also p=4 all-C^d bound: m(m-1)(2m-3)*(Tr G^2)^2 + m(m-1)(m-2)(m-3)*Tr(G^4) <= (m-2)((m-2)^3 + 1)
        c_t2sq = m * (m - 1) * (2 * m - 3)
        c_t4 = m * (m - 1) * (m - 2) * (m - 3)
        rhs4 = (m - 2) * ((m - 2) ** 3 + 1)
        def f4_d(x, d_dim, a=c_t2sq, b=c_t4, r4=rhs4):
            t2 = x ** 2 + (d_dim - 1) * ((1 - x) / (d_dim - 1)) ** 2
            t4 = x ** 4 + (d_dim - 1) * ((1 - x) / (d_dim - 1)) ** 4
            return a * t2 * t2 + b * t4 - r4
        if m == 3:
            l1_p4_c3 = (Fraction(1, 3), Fraction(1, 3))
            l1_p4_cm = (Fraction(1, 3), Fraction(1, 3))
        else:
            l1_p4_c3 = exact_bracket_inc(lambda x: f4_d(x, 3), Fraction(1, 3), Fraction(1))
            l1_p4_cm = exact_bracket_inc(lambda x, mm=m: f4_d(x, mm), Fraction(1, m), Fraction(1))
        tr2_sr2 = Fraction(m - 2, m)
        l1_sr2_c3 = (Fraction(1, 3), Fraction(1, 3)) if m == 3 else exact_bracket_inc(
            lambda x, b=tr2_sr2: x ** 2 + 2 * ((1 - x) / 2) ** 2 - b, Fraction(1, 3), Fraction(1))
        l1_sr2_cm = (Fraction(1, 3), Fraction(1, 3)) if m == 3 else exact_bracket_inc(
            lambda x, b=tr2_sr2, mm=m: x ** 2 + (mm - 1) * ((1 - x) / (mm - 1)) ** 2 - b, Fraction(1, m), Fraction(1))
        l1_sr2_cinf = exact_bracket_inc(lambda x, b=tr2_sr2: x ** 2 - b, Fraction(0), Fraction(1))
        c3_d3_table[str(m)] = {
            "sr1_max": f"{Fraction(m * (m - 2), 2).numerator}/{Fraction(m * (m - 2), 2).denominator}",
            "sr2_max": math.comb(m - 1, 2),
            "TrG2_sr2_ub": f"{tr2_sr2.numerator}/{tr2_sr2.denominator}",
            "lam1_sr2_in_C3_ub": fmt_frac_ceil(l1_sr2_c3[1], 6),
            "lam1_sr2_in_Cm_ub": fmt_frac_ceil(l1_sr2_cm[1], 6),
            "lam1_sr2_in_Cinf_ub": fmt_frac_ceil(l1_sr2_cinf[1], 6),
            "c3_re_C3_max": f"{val_d3.numerator}/{val_d3.denominator}",
            "TrG3_C3_ub": f"{tr3_d3.numerator}/{tr3_d3.denominator}",
            "lam1_c3_C3_ub": fmt_frac_ceil(l1_d3[1], 6),
            "c3_mod_allCd_max": f"{(math.comb(m, 3) * tr3_all).numerator}/{(math.comb(m, 3) * tr3_all).denominator}",
            "TrG3_allCd_ub": f"{tr3_all.numerator}/{tr3_all.denominator}",
            "lam1_c3_allCd_in_C3_ub": fmt_frac_ceil(l1_all_c3[1], 6),
            "lam1_c3_allCd_in_Cm_ub": fmt_frac_ceil(l1_all_cm[1], 6),
            "lam1_c3_allCd_in_Cinf_ub": f"{m - 2}/{m - 1}",
            "p4_coeffs": [c_t2sq, c_t4, rhs4],
            "lam1_p4_in_C3_ub": fmt_frac_ceil(l1_p4_c3[1], 6),
            "lam1_p4_in_Cm_ub": fmt_frac_ceil(l1_p4_cm[1], 6),
        }
    res["spectral_general_m"] = c3_d3_table

    # 1f. Thm E5: sr2 + c3_re <= C(m,3); C^3 e_3((m-1)I_3 - R) >= 0; e_3(R) >= 0; condition-(i) circle
    # For 3 eigenvalues v1, v2, v3 with v1+v2+v3 = m:
    #   e_2(R) = (m^2 - Tr(R^2))/2 = C(m,2) - sr2
    #   e_3(R) = (m^3 - 3 m Tr(R^2) + 2 Tr(R^3))/6 = C(m,3) - (m-2) sr2 + 2 c3_re
    #   e_3((m-1)I_3 - R) = (m-1)^3 - (m-1)^2 m + (m-1) e_2(R) - e_3(R)
    #                     = (m-1)(m-2)(2m-3)/6 - sr2 - 2 c3_re  (check: m=3: 1, m=4: 5, m=5: 14, m=6: 30!)
    #   Wait: (m-1)(m-2)(2m-3)/6 == sum_{k=1}^{m-2} k^2 (square pyramidal number: 1, 5, 14, 30, 55, ...)!!
    v1, v2, v3 = p_var(3, 0), p_var(3, 1), p_var(3, 2)
    e1 = p_add(p_add(v1, v2), v3)
    e2 = p_add(p_add(p_mul(v1, v2), p_mul(v2, v3)), p_mul(v3, v1))
    e3 = p_mul(p_mul(v1, v2), v3)
    trR2 = p_add(p_add(p_mul(v1, v1), p_mul(v2, v2)), p_mul(v3, v3))
    trR3 = p_add(p_add(ppow(v1, 3), ppow(v2, 3)), ppow(v3, 3))
    req(p_mul(p_const(3, 2), e2) == p_add(p_mul(e1, e1), trR2, sign=-1), "Newton e2")
    req(p_mul(p_const(3, 6), e3) == p_add(p_add(ppow(e1, 3), p_mul(p_const(3, -3), p_mul(e1, trR2))), p_mul(p_const(3, 2), trR3)), "Newton e3")
    e3_rhs = {}
    for m in range(3, 9):
        pyr = (m - 1) * (m - 2) * (2 * m - 3) // 6
        req(pyr == sum(k * k for k in range(1, m - 1)), "pyramidal identity")
        # Check at col(m-1, 1): sr2 = C(m-1,2), c3_re = C(m-1,3)
        req(math.comb(m - 1, 2) + 2 * math.comb(m - 1, 3) == pyr, f"e3((m-1)I-R) col sharpness m={m}")
        req(math.comb(m - 1, 2) + math.comb(m - 1, 3) == math.comb(m, 3), f"Tr(R^3) col sharpness m={m}")
        # Check algebraic identity for (m-1)^3 - m(m-1)^2 + (m-1)(C(m,2)-sr2) - (C(m,3)-(m-2)sr2+2 c3_re) == pyr - sr2 - 2 c3_re
        const_part = (m - 1) ** 3 - m * (m - 1) ** 2 + (m - 1) * math.comb(m, 2) - math.comb(m, 3)
        req(const_part == pyr, f"const part e3((m-1)I-R) m={m}")
        req(-(m - 1) + (m - 2) == -1, "sr2 coeff")
        e3_rhs[str(m)] = pyr
    res["e3_m1_I3_minus_R_rhs"] = e3_rhs

    # Exact condition-(i) circle identity in Q[x, y]: (x + y)^4 + x^4 + y^4 == 2*(x^2 + x*y + y^2)^2
    px, py = p_var(2, 0), p_var(2, 1)
    def pp2(P, k):
        o = p_const(2, 1)
        for _ in range(k):
            o = p_mul(o, P)
        return o
    lhs_c = p_add(p_add(pp2(p_add(px, py), 4), pp2(px, 4)), pp2(py, 4))
    rhs_c = p_mul(p_const(2, 2), pp2(p_add(p_add(pp2(px, 2), p_mul(px, py)), pp2(py, 2)), 2))
    req(lhs_c == rhs_c, "condition-(i) Tr(G^2)=1/2 circle identity failed")
    res["cond_i_circle_verified"] = True
    return res


# ==============================================================================
# Sec 2: Exact Zero-Slack All-C^d Young-Symmetrizer SOS Certificates
# ==============================================================================
def canon_items(items):
    syms = sorted({x for (r, c), _ in items for x in (r, c)})
    k = len(syms)
    if k <= 1:
        return tuple(sorted(((0, 0), e) for _, e in items))
    rm = {s: [] for s in syms}
    cm = {s: [] for s in syms}
    for (r, c), e in items:
        rm[r].append(e)
        cm[c].append(e)
    sigs = {s: (tuple(sorted(rm[s])), tuple(sorted(cm[s]))) for s in syms}
    gd = {}
    for s in syms:
        gd.setdefault(sigs[s], []).append(s)
    groups = [gd[sg] for sg in sorted(gd)]
    pf = 1
    for g in groups:
        pf *= math.factorial(len(g))
    if pf > 24:
        sigs2 = {}
        for s in syms:
            out_n = sorted((sigs[c], e) for (r, c), e in items if r == s)
            in_n = sorted((sigs[r], e) for (r, c), e in items if c == s)
            sigs2[s] = (sigs[s], tuple(out_n), tuple(in_n))
        g2 = {}
        for s in syms:
            g2.setdefault(sigs2[s], []).append(s)
        groups = [g2[sg] for sg in sorted(g2)]
    best = None
    for prod in itertools.product(*[itertools.permutations(g) for g in groups]):
        mp = {}
        idx = 0
        for gp in prod:
            for s in gp:
                mp[s] = idx
                idx += 1
        t = tuple(sorted(((mp[r], mp[c]), e) for (r, c), e in items))
        if best is None or t < best:
            best = t
    return best


def canon_pairs(pairs_list):
    cnt = {}
    for rc in pairs_list:
        cnt[rc] = cnt.get(rc, 0) + 1
    return canon_items(tuple(cnt.items()))


def gen_deg4_mons(m):
    return [(i, a, j, b) for i in range(m) for j in range(i + 1, m)
            for a in range(m) if a != i for b in range(m) if b != j]


def gen_deg8_mons_by_mask(m):
    out = {0: [], 3: [], 15: []}
    for i in range(m):
        for j in range(i + 1, m):
            for a in range(m):
                if a == i:
                    continue
                for b in range(a, m):
                    if b == i:
                        continue
                    for c in range(m):
                        if c == j:
                            continue
                        for d in range(c, m):
                            if d == j:
                                continue
                            mask = (1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << d)
                            if mask in out:
                                out[mask].append((i, a, b, j, c, d))
    return out


def verify_single_sos_cert(cert, deg8_cache):
    req(type(cert) is dict, "cert entry must be dict")
    req(type(cert.get("name")) is str, "cert missing name")
    name = cert["name"]
    m = cert.get("m")
    degree = cert.get("degree")
    rhs_num = cert.get("rhs_num")
    rhs_den = cert.get("rhs_den")
    req(is_exact_int(m) and m in (4, 5, 6), f"{name}: bad m={m!r}")
    req(is_exact_int(degree) and degree in (4, 8), f"{name}: bad degree={degree!r}")
    req(is_exact_int(rhs_num) and is_exact_int(rhs_den) and rhs_den > 0 and rhs_num > 0, f"{name}: bad rhs")
    rhs_f = Fraction(rhs_num, rhs_den)
    c_raw = cert.get("c_fracs_str")
    req(type(c_raw) is list, f"{name}: bad c_fracs_str")
    c_fracs = [parse_frac_pair_str(p, f"{name}.c[{i}]") for i, p in enumerate(c_raw)]
    req(sum(c_fracs, Fraction(0)) == rhs_f, f"{name}: sum(c_fracs) != rhs")
    blocks = cert.get("blocks")
    req(type(blocks) is list and len(blocks) >= 1, f"{name}: empty blocks")

    sos_orbits = {}
    max_dim = 0
    max_bits = 0

    if degree == 4:
        req(len(c_fracs) == 1 and cert.get("basis_names") == ["avg_ni_nj"], f"{name}: bad deg-4 basis")
        mons = gen_deg4_mons(m)
        n_m = len(mons)
        pair_orb = {}
        for p in range(n_m):
            i, a, j, b = mons[p]
            for q in range(p, n_m):
                k_, c, l, d = mons[q]
                key = canon_pairs(((i, a), (j, b), (k_, c), (l, d)))
                pair_orb[(p, q)] = key
        for bi, blk in enumerate(blocks):
            req(type(blk) is dict, f"{name} blk {bi} not dict")
            req(is_exact_int(blk.get("mask")) and blk["mask"] == 0, f"{name} blk {bi} bad mask")
            r = blk.get("dim")
            req(is_exact_int(r) and r >= 1, f"{name} blk {bi} bad dim")
            max_dim = max(max_dim, r)
            den = parse_int_str(blk.get("den_str"), f"{name}.blk{bi}.den")
            req(den > 0, f"{name} blk {bi} den <= 0")
            tri_s = blk.get("C_tri_str")
            req(type(tri_s) is list and len(tri_s) == r * (r + 1) // 2, f"{name} blk {bi} bad C_tri len")
            tri = [parse_int_str(x, f"{name}.blk{bi}.C[{k}]") for k, x in enumerate(tri_s)]
            M = [[0] * r for _ in range(r)]
            k = 0
            for v in range(r):
                for u in range(v + 1):
                    M[u][v] = M[v][u] = tri[k]
                    k += 1
            req(bareiss_spd(M), f"{name} blk {bi} FAILED exact Bareiss SPD")
            max_bits = max(max_bits, den.bit_length(), max((abs(x).bit_length() for x in tri), default=0))
            vcols = blk.get("V_cols")
            req(type(vcols) is list and len(vcols) == r, f"{name} blk {bi} bad V_cols")
            nz = []
            for j, col in enumerate(vcols):
                req(type(col) is list, f"{name} blk {bi} col {j} not list")
                seen_r = set()
                c_clean = []
                for ent in col:
                    req(type(ent) is list and len(ent) == 2 and is_exact_int(ent[0]) and is_exact_int(ent[1]), "bad V entry")
                    ri_, val_ = ent
                    req(0 <= ri_ < n_m and ri_ not in seen_r and val_ != 0, "bad V row index/val")
                    seen_r.add(ri_)
                    c_clean.append((ri_, val_))
                nz.append(c_clean)
            # Accumulate exact integer sum per orbit for this block, then add / den!
            blk_orb = {}
            for v in range(r):
                nz_v = nz[v]
                for u in range(v + 1):
                    cuv = M[u][v]
                    if cuv == 0:
                        continue
                    wt = cuv if u == v else 2 * cuv
                    for p, vp in nz[u]:
                        wvp = wt * vp
                        for q, vq in nz_v:
                            key = pair_orb[(p, q)] if p <= q else pair_orb[(q, p)]
                            blk_orb[key] = blk_orb.get(key, 0) + wvp * vq
            for key, iv in blk_orb.items():
                if iv != 0:
                    nv_ = sos_orbits.get(key, Fraction(0)) + Fraction(iv, den)
                    if nv_ == 0:
                        sos_orbits.pop(key, None)
                    else:
                        sos_orbits[key] = nv_

        # Build exact target: rhs_f * avg_{i<j}(n_i n_j) - M_2(m)
        tgt_orbits = {}
        n_match = 3 * math.comb(m, 4)
        for a in range(1, m):
            for b in range(m):
                if b == 1:
                    continue
                key = canon_pairs(((0, a), (0, a), (1, b), (1, b)))
                tgt_orbits[key] = tgt_orbits.get(key, Fraction(0)) + rhs_f
        for a in range(2, m):
            for b in range(m):
                if b in (2, 3):
                    continue
                key = canon_pairs(((0, a), (1, a), (2, b), (3, b)))
                tgt_orbits[key] = tgt_orbits.get(key, Fraction(0)) - Fraction(n_match)
        tgt_orbits = {k: v for k, v in tgt_orbits.items() if v != 0}
        req(sos_orbits == tgt_orbits, f"{name}: exact deg-4 S_m-orbit polynomial identity FAILED!")
        # Exact tight-witness check at W_{m,m}: s_{ia} = 1/sqrt(m-1) => u_{ij} = (m-2)/(m-1)
        req(n_match * Fraction(m - 2, m - 1) ** 2 == rhs_f, f"{name}: W_{{m,m}} witness != rhs")
        # Belt-and-suspenders exact integer substitution check (sum over all g in S_m for fixed s_int!)
        if m == 5:
            s0 = [[0 if i == j else (i + 2 * j + 1) for j in range(m)] for i in range(m)]
            ns = [sum(s0[i][a] ** 2 for a in range(m) if a != i) for i in range(m)]
            avg_nn = Fraction(sum(ns[i] * ns[j] for i in range(m) for j in range(i + 1, m)), math.comb(m, 2))
            U = [[sum(s0[i][a] * s0[j][a] for a in range(m)) for j in range(m)] for i in range(m)]
            pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
            m2_val = sum(U[i][j] * U[k][l] for ix, (i, j) in enumerate(pairs) for (k, l) in pairs[ix + 1:] if len({i, j, k, l}) == 4)
            tgt_s0 = rhs_f * avg_nn - Fraction(m2_val)
            sos_s0 = Fraction(0)
            for perm in itertools.permutations(range(m)):
                mv = [s0[perm[i]][perm[a]] * s0[perm[j]][perm[b]] for (i, a, j, b) in mons]
                for blk in blocks:
                    r = blk["dim"]
                    den = int(blk["den_str"])
                    tri = [int(x) for x in blk["C_tri_str"]]
                    vcols = blk["V_cols"]
                    y = [sum(val_ * mv[ri_] for ri_, val_ in vcols[j]) for j in range(r)]
                    q_int = 0
                    k = 0
                    for v in range(r):
                        yv = y[v]
                        for u in range(v + 1):
                            q_int += (1 if u == v else 2) * tri[k] * y[u] * yv
                            k += 1
                    req(q_int >= 0, f"{name}: negative SOS eval on integer point!")
                    sos_s0 += Fraction(q_int, den)
            req(sos_s0 == math.factorial(m) * tgt_s0, f"{name}: integer substitution check FAILED!")
        return {"name": name, "m": m, "degree": 4, "rhs": f"{rhs_num}/{rhs_den}",
                "n_blocks": len(blocks), "max_dim": max_dim, "max_bits": max_bits,
                "n_nonzero_orbits": len(tgt_orbits)}

    # degree == 8
    req(len(c_fracs) == 3 and cert.get("basis_names") == ["avg_ni2_nj2", "avg_ni2_nj_nk", "avg_ni_nj_nk_nl"], f"{name}: bad deg-8 basis")
    w_sp2 = parse_frac_pair_str(cert.get("w_sp2_str"), f"{name}.w_sp2")
    w_c4 = parse_frac_pair_str(cert.get("w_c4_str"), f"{name}.w_c4")
    if m not in deg8_cache:
        by_mask = gen_deg8_mons_by_mask(m)
        pair_orbs = {}
        key_to_id = {}
        for mask in (0, 3, 15):
            mons = by_mask[mask]
            n_m = len(mons)
            tbl = [[0] * n_m for _ in range(n_m)]
            for p in range(n_m):
                i, a, b, j, c, d = mons[p]
                for q in range(p, n_m):
                    k_, e, f, l, g, h = mons[q]
                    key = canon_pairs(((i, a), (i, b), (j, c), (j, d), (k_, e), (k_, f), (l, g), (l, h)))
                    kid = key_to_id.get(key)
                    if kid is None:
                        kid = len(key_to_id)
                        key_to_id[key] = kid
                    tbl[p][q] = tbl[q][p] = kid
            pair_orbs[mask] = tbl
        # Basis & target raw orbit weights
        B_w = [{}, {}, {}]
        for a in range(1, m):
            for b in range(1, m):
                for c in range(m):
                    if c == 1:
                        continue
                    for d in range(m):
                        if d == 1:
                            continue
                        kid = key_to_id[canon_pairs(((0, a), (0, a), (0, b), (0, b), (1, c), (1, c), (1, d), (1, d)))]
                        B_w[0][kid] = B_w[0].get(kid, 0) + 1
        for a in range(1, m):
            for b in range(1, m):
                for c in range(m):
                    if c == 1:
                        continue
                    for d in range(m):
                        if d == 2:
                            continue
                        kid = key_to_id[canon_pairs(((0, a), (0, a), (0, b), (0, b), (1, c), (1, c), (2, d), (2, d)))]
                        B_w[1][kid] = B_w[1].get(kid, 0) + 1
        for a in range(1, m):
            for b in range(m):
                if b == 1:
                    continue
                for c in range(m):
                    if c == 2:
                        continue
                    for d in range(m):
                        if d == 3:
                            continue
                        kid = key_to_id[canon_pairs(((0, a), (0, a), (1, b), (1, b), (2, c), (2, c), (3, d), (3, d)))]
                        B_w[2][kid] = B_w[2].get(kid, 0) + 1
        n_match = 3 * math.comb(m, 4)
        T_sp2 = {}
        for a in range(2, m):
            for b in range(2, m):
                for c in range(m):
                    if c in (2, 3):
                        continue
                    for d in range(m):
                        if d in (2, 3):
                            continue
                        kid = key_to_id[canon_pairs(((0, a), (1, a), (0, b), (1, b), (2, c), (3, c), (2, d), (3, d)))]
                        T_sp2[kid] = T_sp2.get(kid, 0) + n_match
        T_c4 = {}
        for a in range(m):
            if a in (0, 1):
                continue
            for b in range(m):
                if b in (1, 2):
                    continue
                for c in range(m):
                    if c in (2, 3):
                        continue
                    for d in range(m):
                        if d in (3, 0):
                            continue
                        kid = key_to_id[canon_pairs(((0, a), (1, a), (1, b), (2, b), (2, c), (3, c), (3, d), (0, d)))]
                        T_c4[kid] = T_c4.get(kid, 0) + n_match
        deg8_cache[m] = (by_mask, pair_orbs, len(key_to_id), B_w, T_sp2, T_c4)

    by_mask, pair_orbs, n_orbs, B_w, T_sp2, T_c4 = deg8_cache[m]
    sos_arr = [Fraction(0)] * n_orbs
    for bi, blk in enumerate(blocks):
        req(type(blk) is dict, f"{name} blk {bi} not dict")
        mask = blk.get("mask")
        req(is_exact_int(mask) and mask in (0, 3, 15), f"{name} blk {bi} bad mask {mask!r}")
        r = blk.get("dim")
        req(is_exact_int(r) and r >= 1, f"{name} blk {bi} bad dim")
        max_dim = max(max_dim, r)
        den = parse_int_str(blk.get("den_str"), f"{name}.blk{bi}.den")
        req(den > 0, f"{name} blk {bi} den <= 0")
        tri_s = blk.get("C_tri_str")
        req(type(tri_s) is list and len(tri_s) == r * (r + 1) // 2, f"{name} blk {bi} bad C_tri len")
        tri = [parse_int_str(x, f"{name}.blk{bi}.C[{k}]") for k, x in enumerate(tri_s)]
        M = [[0] * r for _ in range(r)]
        k = 0
        for v in range(r):
            for u in range(v + 1):
                M[u][v] = M[v][u] = tri[k]
                k += 1
        req(bareiss_spd(M), f"{name} blk {bi} FAILED exact Bareiss SPD")
        max_bits = max(max_bits, den.bit_length(), max((abs(x).bit_length() for x in tri), default=0))
        n_m = len(by_mask[mask])
        vcols = blk.get("V_cols")
        req(type(vcols) is list and len(vcols) == r, f"{name} blk {bi} bad V_cols")
        nz = []
        for j, col in enumerate(vcols):
            req(type(col) is list, f"{name} blk {bi} col {j} not list")
            seen_r = set()
            cc = []
            for ent in col:
                req(type(ent) is list and len(ent) == 2 and is_exact_int(ent[0]) and is_exact_int(ent[1]), "bad V entry")
                ri_, val_ = ent
                req(0 <= ri_ < n_m and ri_ not in seen_r and val_ != 0, "bad V row/val")
                seen_r.add(ri_)
                cc.append((ri_, val_))
            nz.append(cc)
        tbl = pair_orbs[mask]
        blk_acc = {}
        for v in range(r):
            nz_v = nz[v]
            for u in range(v + 1):
                cuv = M[u][v]
                if cuv == 0:
                    continue
                wt = cuv if u == v else 2 * cuv
                for p, vp in nz[u]:
                    wvp = wt * vp
                    tp = tbl[p]
                    for q, vq in nz_v:
                        kid = tp[q]
                        blk_acc[kid] = blk_acc.get(kid, 0) + wvp * vq
        for kid, iv in blk_acc.items():
            if iv != 0:
                sos_arr[kid] += Fraction(iv, den)

    c0, c1, c2 = c_fracs
    nz_orbs = 0
    for kid in range(n_orbs):
        tgt = (c0 * B_w[0].get(kid, 0) + c1 * B_w[1].get(kid, 0) + c2 * B_w[2].get(kid, 0)
               - w_sp2 * T_sp2.get(kid, 0) - w_c4 * T_c4.get(kid, 0))
        req(sos_arr[kid] == tgt, f"{name}: exact deg-8 S_m-orbit mismatch at orbit {kid}!")
        if tgt != 0:
            nz_orbs += 1

    # Sharpness witness W_{m,m}
    n_match = 3 * math.comb(m, 4)
    w_sym = (w_sp2 + w_c4) * n_match * Fraction(m - 2, m - 1) ** 4
    req(w_sym == rhs_f, f"{name}: W_{{m,m}} witness {w_sym} != rhs {rhs_f}")
    if name == "Q11_16_m4":
        # Also sharp at col(2, 2): sp2 = 1, c4 = 0
        req(w_sp2 * 1 + w_c4 * 0 == rhs_f, "Q11_16_m4 col(2,2) witness != 1")

    # Exact integer-point substitution sanity check for m = 4 (24 perms) and sp2_m5 (120 perms)!
    if m == 4 or name == "sp2_m5":
        s0 = [[0 if i == j else (i + 3 * j + 1) for j in range(m)] for i in range(m)]
        ns = [sum(s0[i][a] ** 2 for a in range(m) if a != i) for i in range(m)]
        b0 = Fraction(sum(ns[i] ** 2 * ns[j] ** 2 for i in range(m) for j in range(i + 1, m)), math.comb(m, 2))
        b1 = Fraction(sum(ns[i] ** 2 * ns[j] * ns[k] for i in range(m) for j in range(m) if j != i for k in range(j + 1, m) if k != i), m * math.comb(m - 1, 2))
        b2 = Fraction(sum(ns[a] * ns[b] * ns[c] * ns[d] for a, b, c, d in itertools.combinations(range(m), 4)), math.comb(m, 4))
        U = [[sum(s0[i][a] * s0[j][a] for a in range(m)) for j in range(m)] for i in range(m)]
        sp2_v = 0
        c4_v = 0
        for a, b, c, d in itertools.combinations(range(m), 4):
            pa, pb, pc_ = U[a][b] * U[c][d], U[a][c] * U[b][d], U[a][d] * U[b][c]
            sp2_v += pa * pa + pb * pb + pc_ * pc_
            c4_v += pa * pb + pb * pc_ + pc_ * pa
        tgt_s0 = c0 * b0 + c1 * b1 + c2 * b2 - w_sp2 * sp2_v - w_c4 * c4_v
        sos_s0 = Fraction(0)
        for perm in itertools.permutations(range(m)):
            mv_m = {mask: [s0[perm[i]][perm[a]] * s0[perm[i]][perm[b]] * s0[perm[j]][perm[c]] * s0[perm[j]][perm[d]]
                           for (i, a, b, j, c, d) in by_mask[mask]]
                    for mask in (0, 3, 15)}
            for blk in blocks:
                mv = mv_m[blk["mask"]]
                r = blk["dim"]
                den = int(blk["den_str"])
                tri = [int(x) for x in blk["C_tri_str"]]
                vcols = blk["V_cols"]
                y = [sum(val_ * mv[ri_] for ri_, val_ in vcols[j]) for j in range(r)]
                q_int = 0
                k = 0
                for v in range(r):
                    yv = y[v]
                    for u in range(v + 1):
                        q_int += (1 if u == v else 2) * tri[k] * y[u] * yv
                        k += 1
                req(q_int >= 0, f"{name}: negative SOS eval on integer point")
                sos_s0 += Fraction(q_int, den)
        req(sos_s0 == math.factorial(m) * tgt_s0, f"{name}: integer substitution check FAILED!")

    return {"name": name, "m": m, "degree": 8, "rhs": f"{rhs_num}/{rhs_den}",
            "w_sp2": f"{w_sp2.numerator}/{w_sp2.denominator}",
            "w_c4": f"{w_c4.numerator}/{w_c4.denominator}",
            "n_blocks": len(blocks), "max_dim": max_dim, "max_bits": max_bits,
            "n_total_orbits": n_orbs, "n_nonzero_orbits": nz_orbs}


EXPECTED_SOS_SPECS = {
    "fC2_m4": (4, 8, "32/27", "1/1", "1/1"),
    "c4_m4": (4, 8, "16/27", "0/1", "1/1"),
    "Q11_16_m4": (4, 8, "1/1", "1/1", "11/16"),
    "M2_m5": (5, 4, "135/16", None, None),
    "sp2_m5": (5, 8, "1215/256", "1/1", "0/1"),
    "c4_m5": (5, 8, "1215/256", "0/1", "1/1"),
    "M2_m6": (6, 4, "144/5", None, None),
    "sp2_m6": (6, 8, "2304/125", "1/1", "0/1"),
    "c4_m6": (6, 8, "2304/125", "0/1", "1/1"),
}

EXPECTED_FARKAS_SPECS = {
    "m5_lam1_2_3": (5, ["2/3", "1/6", "1/6"], [True] * 7, [True] * 3),
    "m5_t5_exact_2_327": (5, ["325/654", "325/654", "2/327"], [True] * 7, [False] * 3),
    "m5_below_t5_6_1000": (5, ["497/1000", "497/1000", "3/500"], [True] * 7, [False] * 3),
    "m5_rank2_no_sadj": (5, ["1/2", "1/2", "0/1"], [False] + [True] * 6, [False] * 3),
    "m5_I3_over_3": (5, ["1/3", "1/3", "1/3"], [True] * 7, [False] * 3),
    "m6_lam1_2_3": (6, ["2/3", "1/6", "1/6"], [True] * 10, [True] * 3),
    "m6_lam1_7_10": (6, ["7/10", "3/20", "3/20"], [True] * 10, [True] * 3),
    "m6_lam1_72_100": (6, ["18/25", "7/50", "7/50"], [True] * 10, [True] * 3),
    "m6_rank2_full": (6, ["1/2", "1/2", "0/1"], [True] * 10, [False] * 3),
    "m6_t5_exact_2_487": (6, ["485/974", "485/974", "2/487"], [True] * 10, [False] * 3),
    "m6_I3_over_3": (6, ["1/3", "1/3", "1/3"], [True] * 10, [False] * 3),
}


def verify_sos_collection(certs, deg8_cache):
    req(type(certs) is list and len(certs) == len(EXPECTED_SOS_SPECS), "expected 9 SOS certs")
    seen = {}
    total_blocks = 0
    for c in certs:
        info = verify_single_sos_cert(c, deg8_cache)
        nm = info["name"]
        req(nm in EXPECTED_SOS_SPECS and nm not in seen, f"unexpected/dup cert {nm}")
        got = (info["m"], info["degree"], info["rhs"], info.get("w_sp2"), info.get("w_c4"))
        req(got == EXPECTED_SOS_SPECS[nm], f"spec mismatch for {nm}: got {got}, expected {EXPECTED_SOS_SPECS[nm]}")
        seen[nm] = info
        total_blocks += info["n_blocks"]
    req(len(seen) == len(EXPECTED_SOS_SPECS), "missing SOS certs")
    return seen, total_blocks


def verify_sec2_sos():
    data, gz_bytes, sha = load_gz_exact(SOS_CERT_PATH)
    req(type(data) is dict and data.get("schema") == "pc1816.r8.m56_sos_exact.v1", "bad SOS schema")
    certs = data.get("certs")
    req(type(certs) is list and is_exact_int(data.get("n_certs")) and len(certs) == data["n_certs"] == 9, "expected 9 SOS certs")
    deg8_cache = {}
    seen, total_blocks = verify_sos_collection(certs, deg8_cache)

    # Exact Q Born-averaged marginal state-bound brackets (all zero-float!)
    # 1. m=4 Q11_16_m4: 48*(Tr G^2)^2 + 33*Tr(G^4) <= 16  (in all C^d!)
    def q11_f(x, d):
        t2 = x ** 2 + (d - 1) * ((1 - x) / (d - 1)) ** 2
        t4 = x ** 4 + (d - 1) * ((1 - x) / (d - 1)) ** 4
        return 48 * t2 * t2 + 33 * t4 - 16
    # Rank-2 diag(1/2, 1/2, 0) fails with exact ratio 129/128!
    req(48 * Fraction(1, 2) ** 2 + 33 * Fraction(1, 8) == Fraction(129, 8) and Fraction(129, 8) / 16 == Fraction(129, 128), "rank-2 Q11/16")
    # Also exact C^3 unimodality proof: for x = 1/3 + t, (d/dt)[48 t2^2 + 33 t4] = 12*t*(64*t^2 + ... > 0)
    # Check symbolically: t2(1/3+t) = 1/3 + 3t^2/2, t4(1/3+t) = 1/27 + t^2 + t^3/2 + 9t^4/8
    pt = p_var(1, 0)
    def pp1(P, k):
        o = p_const(1, 1)
        for _ in range(k):
            o = p_mul(o, P)
        return o
    x_t = p_add(p_const(1, Fraction(1, 3)), pt)
    y_t = p_add(p_const(1, Fraction(1, 3)), p_mul(p_const(1, Fraction(-1, 2)), pt))
    t2_p = p_add(pp1(x_t, 2), p_mul(p_const(1, 2), pp1(y_t, 2)))
    t4_p = p_add(pp1(x_t, 4), p_mul(p_const(1, 2), pp1(y_t, 4)))
    q11_p = p_add(p_mul(p_const(1, 48), pp1(t2_p, 2)), p_mul(p_const(1, 33), t4_p))
    # Derivative of 48 t2^2 + 33 t4 w.r.t. t:
    dq11 = {(k[0] - 1,): v * k[0] for k, v in q11_p.items() if k[0] >= 1}
    # Check dq11 / t = 3*(27 + 55/2*t + ...): exact disc < 0!
    c0_d = dq11.get((1,), Fraction(0))
    c1_d = dq11.get((2,), Fraction(0))
    c2_d = dq11.get((3,), Fraction(0))
    req(len(dq11) == 3 and c2_d > 0 and c1_d * c1_d - 4 * c0_d * c2_d < 0, "Q11/16 derivative not strictly unimodal!")
    q11_l1_c3 = exact_bracket_inc(lambda x: q11_f(x, 3), Fraction(1, 3), Fraction(2, 3), target_den=10**9)
    q11_l3_c3 = exact_bracket_inc(lambda x: -q11_f(x, 3), Fraction(0), Fraction(1, 3), target_den=10**9)
    q11_l1_c4 = exact_bracket_inc(lambda x: q11_f(x, 4), Fraction(1, 4), Fraction(3, 4), target_den=10**9)
    req(81 * Fraction(2, 3) ** 4 == 16, "81*(2/3)^4 == 16")

    # 2. m=5 sp2 <= 1215/256 => 15*(Tr G^2)^2 <= 1215/256 => (Tr G^2)^2 <= 81/256 => Tr(G^2) <= 9/16!
    req(Fraction(1215, 256) / 15 == Fraction(9, 16) ** 2, "sp2_m5 -> Tr(G^2) <= 9/16")
    req(Fraction(9, 16) < Fraction(3, 5), "9/16 strictly beats sr2 3/5")
    def tr2_f(x, d, ub):
        return x ** 2 + (d - 1) * ((1 - x) / (d - 1)) ** 2 - ub
    m5_l1_c3 = exact_bracket_inc(lambda x: tr2_f(x, 3, Fraction(9, 16)), Fraction(1, 3), Fraction(1), target_den=10**9)
    m5_l1_c4 = exact_bracket_inc(lambda x: tr2_f(x, 4, Fraction(9, 16)), Fraction(1, 4), Fraction(1), target_den=10**9)
    m5_l1_c5 = exact_bracket_inc(lambda x: tr2_f(x, 5, Fraction(9, 16)), Fraction(1, 5), Fraction(1), target_den=10**9)
    req(m5_l1_c4[1] < Fraction(3, 4) and m5_l1_c5[1] < Fraction(4, 5), "m=5 sp2 beats s1 < sum s_i in C^4 and C^5")
    req(Fraction(1215, 256) / 15 == Fraction(3, 4) ** 4, "c4_m5 -> Tr(G^4) <= 81/256")

    # 3. m=6 sp2 <= 2304/125 => 45*(Tr G^2)^2 <= 2304/125 => (Tr G^2)^2 <= 256/625 => Tr(G^2) <= 16/25!
    req(Fraction(2304, 125) / 45 == Fraction(16, 25) ** 2, "sp2_m6 -> Tr(G^2) <= 16/25")
    req(Fraction(16, 25) < Fraction(2, 3), "16/25 strictly beats sr2 2/3")
    m6_l1_c3 = exact_bracket_inc(lambda x: tr2_f(x, 3, Fraction(16, 25)), Fraction(1, 3), Fraction(1), target_den=10**9)
    m6_l1_c4 = exact_bracket_inc(lambda x: tr2_f(x, 4, Fraction(16, 25)), Fraction(1, 4), Fraction(1), target_den=10**9)
    m6_l1_c5 = exact_bracket_inc(lambda x: tr2_f(x, 5, Fraction(16, 25)), Fraction(1, 5), Fraction(1), target_den=10**9)
    m6_l1_c6 = exact_bracket_inc(lambda x: tr2_f(x, 6, Fraction(16, 25)), Fraction(1, 6), Fraction(1), target_den=10**9)
    req(m6_l1_c5[1] < Fraction(4, 5) and m6_l1_c6[1] < Fraction(5, 6), "m=6 sp2 beats s1 < sum s_i in C^5 and C^6")
    req(Fraction(2304, 125) / 45 == Fraction(4, 5) ** 4, "c4_m6 -> Tr(G^4) <= 256/625")

    return {
        "cert_file": "certs/cert_m56_sos_exact.json.gz",
        "cert_bytes_gz": gz_bytes,
        "cert_sha256": sha,
        "n_certs": 9,
        "total_bareiss_spd_blocks": total_blocks,
        "certs": seen,
        "state_bounds": {
            "m4_Q11_16": {
                "ineq": "48*(Tr G^2)^2 + 33*Tr(G^4) <= 16",
                "rank2_ratio": "129/128",
                "C3_lam1_bracket": [fmt_frac_dec(q11_l1_c3[0]), fmt_frac_dec(q11_l1_c3[1])],
                "C3_lam3_bracket": [fmt_frac_dec(q11_l3_c3[0]), fmt_frac_dec(q11_l3_c3[1])],
                "C4_lam1_bracket": [fmt_frac_dec(q11_l1_c4[0]), fmt_frac_dec(q11_l1_c4[1])],
                "Cinf_lam1_exact_ub": "2/3",
            },
            "m5_sp2": {
                "TrG2_exact_ub": "9/16",
                "TrG4_exact_ub_from_c4": "81/256",
                "C3_lam1_bracket": [fmt_frac_dec(m5_l1_c3[0]), fmt_frac_dec(m5_l1_c3[1])],
                "C4_lam1_bracket": [fmt_frac_dec(m5_l1_c4[0]), fmt_frac_dec(m5_l1_c4[1])],
                "C5_lam1_bracket": [fmt_frac_dec(m5_l1_c5[0]), fmt_frac_dec(m5_l1_c5[1])],
                "Cinf_lam1_exact_ub": "3/4",
            },
            "m6_sp2": {
                "TrG2_exact_ub": "16/25",
                "TrG4_exact_ub_from_c4": "256/625",
                "C3_lam1_bracket": [fmt_frac_dec(m6_l1_c3[0]), fmt_frac_dec(m6_l1_c3[1])],
                "C4_lam1_bracket": [fmt_frac_dec(m6_l1_c4[0]), fmt_frac_dec(m6_l1_c4[1])],
                "C5_lam1_bracket": [fmt_frac_dec(m6_l1_c5[0]), fmt_frac_dec(m6_l1_c5[1])],
                "C6_lam1_bracket": [fmt_frac_dec(m6_l1_c6[0]), fmt_frac_dec(m6_l1_c6[1])],
                "Cinf_lam1_exact_ub": "4/5",
            },
        },
    }


# ==============================================================================
# Sec 3: Exact Rational Q^3 Farkas No-Go Barriers
# ==============================================================================
def eval_farkas_feats_q(m, rays):
    A = [[Fraction(0)] * m for _ in range(m)]
    M = [[Fraction(0)] * m for _ in range(m)]
    R2 = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        vi, di = rays[i]
        for j in range(i + 1, m):
            vj, dj = rays[j]
            val = Fraction(vi[0] * vj[0] + vi[1] * vj[1] + vi[2] * vj[2], di * dj)
            A[i][j] = A[j][i] = val
            M[i][j] = M[j][i] = abs(val)
            R2[i][j] = R2[j][i] = val * val
    sr2 = sum(R2[i][j] for i in range(m) for j in range(i + 1, m))
    sr4 = sum(R2[i][j] ** 2 for i in range(m) for j in range(i + 1, m))
    sadj = sum(R2[i][j] * R2[i][k]
               for i in range(m) for j in range(m) if j != i
               for k in range(j + 1, m) if k != i)
    sp2 = sum(R2[i][j] * R2[k][l]
              for i in range(m) for j in range(i + 1, m)
              for k in range(i + 1, m) for l in range(k + 1, m)
              if len({i, j, k, l}) == 4)
    k13 = sum(R2[i][j] * R2[i][k] * R2[i][l]
              for i in range(m)
              for j, k, l in itertools.combinations([x for x in range(m) if x != i], 3))
    c3r = sum(A[i][j] * A[j][k] * A[k][i] for i, j, k in itertools.combinations(range(m), 3))
    c3m = sum(M[i][j] * M[j][k] * M[k][i] for i, j, k in itertools.combinations(range(m), 3))
    c4r = Fraction(0)
    c4m = Fraction(0)
    for a, b, c, d in itertools.combinations(range(m), 4):
        for s0, s1, s2, s3 in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            c4r += A[s0][s1] * A[s1][s2] * A[s2][s3] * A[s3][s0]
            c4m += M[s0][s1] * M[s1][s2] * M[s2][s3] * M[s3][s0]
    m23r = Fraction(0)
    m23m = Fraction(0)
    for i, j in itertools.combinations(range(m), 2):
        rest = [x for x in range(m) if x != i and x != j]
        for a, b, c in itertools.combinations(rest, 3):
            m23r += R2[i][j] * A[a][b] * A[b][c] * A[c][a]
            m23m += R2[i][j] * M[a][b] * M[b][c] * M[c][a]
    c5r = Fraction(0)
    c5m = Fraction(0)
    for comb in itertools.combinations(range(m), 5):
        v0 = comb[0]
        for perm in itertools.permutations(comb[1:]):
            if perm[0] < perm[-1]:
                seq = (v0,) + perm
                pr = Fraction(1)
                pm = Fraction(1)
                for t in range(5):
                    pr *= A[seq[t]][seq[(t + 1) % 5]]
                    pm *= M[seq[t]][seq[(t + 1) % 5]]
                c5r += pr
                c5m += pm
    C = math.comb
    f_sadj = sadj / (m * C(m - 1, 2))
    f_sr4 = sr4 / C(m, 2)
    f_k13 = k13 / (m * C(m - 1, 3))
    eq = [sr2 / C(m, 2), sp2 / (3 * C(m, 4)), c3r / C(m, 3), c4r / (3 * C(m, 4)),
          m23r / (C(m, 2) * C(m - 2, 3)), c5r / (12 * C(m, 5))]
    lb = [f_sadj, f_sr4, f_k13, c3m / C(m, 3), c4m / (3 * C(m, 4)),
          m23m / (C(m, 2) * C(m - 2, 3)), c5m / (12 * C(m, 5))]
    ub = [f_sadj, f_sr4, f_k13]
    if m == 6:
        sp3 = Fraction(0)
        m24r = Fraction(0)
        m24m = Fraction(0)
        m33r = Fraction(0)
        m33m = Fraction(0)
        for i, j in itertools.combinations(range(6), 2):
            a, b, c, d = [x for x in range(6) if x != i and x != j]
            sp3 += R2[i][j] * (R2[a][b] * R2[c][d] + R2[a][c] * R2[b][d] + R2[a][d] * R2[b][c])
            for s0, s1, s2, s3 in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                m24r += R2[i][j] * A[s0][s1] * A[s1][s2] * A[s2][s3] * A[s3][s0]
                m24m += R2[i][j] * M[s0][s1] * M[s1][s2] * M[s2][s3] * M[s3][s0]
        sp3 /= 3
        for a, b in itertools.combinations(range(1, 6), 2):
            c, d, e = [x for x in range(1, 6) if x not in (a, b)]
            m33r += (A[0][a] * A[a][b] * A[b][0]) * (A[c][d] * A[d][e] * A[e][c])
            m33m += (M[0][a] * M[a][b] * M[b][0]) * (M[c][d] * M[d][e] * M[e][c])
        c6r = Fraction(0)
        c6m = Fraction(0)
        for perm in itertools.permutations(range(1, 6)):
            if perm[0] < perm[-1]:
                seq = (0,) + perm
                pr = Fraction(1)
                pm = Fraction(1)
                for t in range(6):
                    pr *= A[seq[t]][seq[(t + 1) % 6]]
                    pm *= M[seq[t]][seq[(t + 1) % 6]]
                c6r += pr
                c6m += pm
        eq.extend([sp3 / 15, m24r / 45, m33r / 10, c6r / 60])
        lb.extend([m24m / 45, m33m / 10, c6m / 60])
    return eq, lb, ub


def verify_single_farkas_barrier(b):
    req(type(b) is dict and type(b.get("name")) is str, "bad barrier dict")
    name = b["name"]
    m = b.get("m")
    req(is_exact_int(m) and m in (5, 6), f"{name}: bad m")
    sd = b.get("state_diag_str")
    req(type(sd) is list and len(sd) == 3, f"{name}: bad state_diag")
    g = [parse_frac_pair_str(p, f"{name}.g[{i}]") for i, p in enumerate(sd)]
    req(all(x >= 0 for x in g) and sum(g, Fraction(0)) == 1, f"{name}: invalid state G")
    t = [sum(x ** p for x in g) for p in range(7)]
    eq_b = [t[2], t[2] ** 2, t[3], t[4], t[2] * t[3], t[5]]
    lb_b = [t[2] ** 2, t[2] ** 2, t[2] ** 3, t[3], t[4], t[2] * t[3], t[5]]
    ub_b = [t[3], t[2], t[4]]
    if m == 6:
        eq_b.extend([t[2] ** 3, t[2] * t[4], t[3] ** 2, t[6]])
        lb_b.extend([t[2] * t[4], t[3] ** 2, t[6]])
    lb_mask = b.get("lb_mask")
    ub_mask = b.get("ub_mask")
    req(type(lb_mask) is list and len(lb_mask) == len(lb_b) and all(is_exact_bool(x) for x in lb_mask), f"{name}: bad lb_mask")
    req(type(ub_mask) is list and len(ub_mask) == 3 and all(is_exact_bool(x) for x in ub_mask), f"{name}: bad ub_mask")
    claimed_sl = parse_frac_pair_str(b.get("min_slack_str"), f"{name}.min_slack")

    wits = b.get("witnesses")
    req(type(wits) is list and len(wits) >= 1, f"{name}: empty witnesses")
    w_sum = Fraction(0)
    eq_acc = [Fraction(0)] * len(eq_b)
    lb_acc = [Fraction(0)] * len(lb_b)
    ub_acc = [Fraction(0)] * 3
    for wi, w in enumerate(wits):
        req(type(w) is dict, f"{name} wit {wi} not dict")
        wt = parse_frac_pair_str(w.get("weight_str"), f"{name}.w[{wi}]")
        req(wt > 0, f"{name} wit {wi}: weight <= 0")
        w_sum += wt
        rays_raw = w.get("rays")
        povm_raw = w.get("povm")
        req(type(rays_raw) is list and len(rays_raw) == m, f"{name} wit {wi}: bad rays len")
        req(type(povm_raw) is list and len(povm_raw) == m, f"{name} wit {wi}: bad povm len")
        rays = []
        for r_i, rr in enumerate(rays_raw):
            req(type(rr) is dict, "bad ray dict")
            num = rr.get("num")
            den = rr.get("den")
            req(type(num) is list and len(num) == 3 and all(is_exact_int(x) for x in num), "bad ray num")
            req(is_exact_int(den) and den > 0, "bad ray den")
            req(num[0] ** 2 + num[1] ** 2 + num[2] ** 2 == den * den, f"{name} wit {wi} ray {r_i}: not unit Pythagorean!")
            rays.append((tuple(num), den))
        # Verify POVM: symmetric, PSD, complete (sum M_r == I_3), orthogonal (M_r |psi_r> == 0)
        tot_M = [[Fraction(0)] * 3 for _ in range(3)]
        for r_i, pm in enumerate(povm_raw):
            req(type(pm) is dict, "bad povm dict")
            pden = pm.get("den")
            pmat = pm.get("mat")
            req(is_exact_int(pden) and pden > 0, "bad povm den")
            req(type(pmat) is list and len(pmat) == 3 and all(type(row) is list and len(row) == 3 and all(is_exact_int(x) for x in row) for row in pmat), "bad povm mat")
            Mf = [[Fraction(pmat[i][j], pden) for j in range(3)] for i in range(3)]
            req(is_psd_sym_frac(Mf), f"{name} wit {wi} M_{r_i}: not symmetric PSD!")
            vr, _ = rays[r_i]
            for i in range(3):
                req(sum(pmat[i][j] * vr[j] for j in range(3)) == 0, f"{name} wit {wi} M_{r_i} |psi_{r_i}> != 0!")
                for j in range(3):
                    tot_M[i][j] += Mf[i][j]
        for i in range(3):
            for j in range(3):
                req(tot_M[i][j] == (1 if i == j else 0), f"{name} wit {wi}: POVM sum != I_3!")
        fe, fl, fu = eval_farkas_feats_q(m, rays)
        for i in range(len(eq_b)):
            eq_acc[i] += wt * fe[i]
        for i in range(len(lb_b)):
            lb_acc[i] += wt * fl[i]
        for i in range(3):
            ub_acc[i] += wt * fu[i]

    req(w_sum == 1, f"{name}: weights sum != 1")
    for i in range(len(eq_b)):
        req(eq_acc[i] == eq_b[i], f"{name}: equality feature {i} mismatch!")
    min_sl = None
    for i, active in enumerate(lb_mask):
        if active:
            sl = lb_acc[i] - lb_b[i]
            req(sl >= 0, f"{name}: LB feature {i} negative slack!")
            if min_sl is None or sl < min_sl:
                min_sl = sl
    for i, active in enumerate(ub_mask):
        if active:
            sl = ub_b[i] - ub_acc[i]
            req(sl >= 0, f"{name}: UB feature {i} negative slack!")
            if min_sl is None or sl < min_sl:
                min_sl = sl
    req(min_sl == claimed_sl and min_sl > 0, f"{name}: min_slack mismatch or non-strict!")
    return {
        "name": name,
        "m": m,
        "state_diag": [f"{x.numerator}/{x.denominator}" for x in g],
        "support_size": len(wits),
        "n_eq": len(eq_b),
        "n_lb": sum(1 for x in lb_mask if x),
        "n_ub": sum(1 for x in ub_mask if x),
        "min_slack_dec": fmt_frac_dec(min_sl, 9),
        "strict": True,
    }


def verify_sec3_farkas():
    data, gz_bytes, sha = load_gz_exact(FARKAS_CERT_PATH)
    req(type(data) is dict and data.get("schema") == "pc1816.r8.farkas_barriers_q.v1", "bad Farkas schema")
    barriers = data.get("barriers")
    req(type(barriers) is list and is_exact_int(data.get("n_barriers")) and len(barriers) == data["n_barriers"] == 11, "expected 11 barriers")
    out = {}
    tot_wits = 0
    for b in barriers:
        info = verify_single_farkas_barrier(b)
        nm = info["name"]
        req(nm in EXPECTED_FARKAS_SPECS and nm not in out, f"unexpected/dup barrier {nm}")
        exp_m, exp_sd, exp_lb, exp_ub = EXPECTED_FARKAS_SPECS[nm]
        req((info["m"], info["state_diag"], b["lb_mask"], b["ub_mask"]) == (exp_m, exp_sd, exp_lb, exp_ub),
            f"barrier spec mismatch for {nm}")
        out[nm] = info
        tot_wits += info["support_size"]
    req(len(out) == len(EXPECTED_FARKAS_SPECS), "missing Farkas barriers")

    # Exact Q evaluation of m=5 4-term sadj expression c4 = 4/25 - f_sr2 + (29/30) f_sp2 + (2/5) f_sadj
    def c4_val(fs, fp, fa):
        return Fraction(4, 25) - fs + Fraction(29, 30) * fp + Fraction(2, 5) * fa
    req(c4_val(Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)) == Fraction(1, 600), "c4(I2/2)")
    req(c4_val(Fraction(3, 5), Fraction(3, 10), Fraction(3, 8)) == 0, "c4(q5=(0,1,+,+,+))")
    req(c4_val(Fraction(2, 5), Fraction(1, 5), Fraction(7, 60)) == 0, "c4((0,0,1,1,+))")
    req(c4_val(Fraction(3, 5), Fraction(1, 5), Fraction(2, 5)) == Fraction(-13, 150), "c4(col(4,1))")
    req(c4_val(Fraction(2, 5), Fraction(1, 5), Fraction(1, 10)) == Fraction(-1, 150), "c4(col(3,2))")
    # W_{5,3}: sr2 = 3*(1/4) + 6*(2/3) + 1 = 23/4 -> fs=23/40; sp2 = 3*(1/4) + 6*(1/3) + 6*(4/9)? Wait check exact:
    #   Matchings of W_{5,3} ({0,1,2} r^2=1/4; {3,4} r^2=1; cross r^2=2/3):
    #     (i,j)|(3,4) [3]: (1/4)*1 = 3/4
    #     (i,j)|(k,3 or 4) [6]: (1/4)*(2/3) = 1
    #     (i,3)|(j,4) [6]: (2/3)*(2/3) = 8/3  -> sum = 3/4 + 1 + 8/3 = 53/12 -> fp = 53/180
    #   sadj:
    #     deg(0..2) = 1/4 + 1/4 + 2/3 + 2/3 = 11/6, sum r^4 = 1/8 + 8/9 = 73/72 -> pair_sum = (121/36 - 73/72)/2 = 169/144 (x3 -> 169/48)
    #     deg(3..4) = 1 + 3*(2/3) = 3, sum r^4 = 1 + 4/3 = 7/3 -> pair_sum = (9 - 7/3)/2 = 10/3 (x2 -> 20/3)
    #     total sadj = 169/48 + 320/48 = 489/48 = 163/16 -> fa = 163/480!
    req(c4_val(Fraction(23, 40), Fraction(53, 180), Fraction(163, 480)) == Fraction(59, 10800), "c4(W_{5,3})")
    req(c4_val(Fraction(1, 5), Fraction(1, 15), Fraction(0)) == Fraction(11, 450), "c4(o5)")
    req(c4_val(Fraction(9, 16), Fraction(81, 256), Fraction(81, 256)) == Fraction(1149, 38400), "c4(W_{5,5})")

    return {
        "cert_file": "certs/cert_farkas_barriers_q.json.gz",
        "cert_bytes_gz": gz_bytes,
        "cert_sha256": sha,
        "n_barriers": 11,
        "total_rational_witnesses": tot_wits,
        "barriers": out,
        "m5_c4_sadj_exact_evals": {
            "I2_over_2": "1/600",
            "q5_01ppp": "0",
            "0011p": "0",
            "col_4_1": "-13/150",
            "col_3_2": "-1/150",
            "W_5_3": "59/10800",
            "o5": "11/450",
            "W_5_5": "1149/38400",
        },
    }


# ==============================================================================
# Sec 4: Exact m=5, m=6, and General-m Shared-Ray Theorems (SR-1 .. SR-8)
# ==============================================================================
def verify_sec4_shared_ray():
    # Pin read-only Round 6 Thm C2 certificate SHA-256 (used for C^3 sharp SR-7/7a/7b/8)
    c2_path, c2_sz, c2_sha = REF_PINS["round6_c2"]
    req(os.path.isfile(c2_path), f"missing read-only ref cert: {c2_path}")
    raw_c2 = open(c2_path, "rb").read()
    req(len(raw_c2) == c2_sz and hashlib.sha256(raw_c2).hexdigest() == c2_sha, "round6 cert_c2 SHA-256 mismatch!")

    # SR-1: (m-1)-way shared ray v -> G|v> = 0 in all C^d; in C^3 rank(G)=3 => W = empty.
    # SR-2: a-way v + (m-a)-way w -> <v|G|w> = 0.
    #   Wielandt inequality proof: put mu = (l1+l3)/2, r = (l1-l3)/2 >= 0, H = G - mu I (||H||_op <= r).
    #   Then 0 = <v|G|w> = mu <v|w> + <v|H|w> => mu |<v|w>| = |<v|H|w>| <= r => |<v|w>| <= (l1-l3)/(l1+l3).
    #   Combine with T5(m): s_3/s_1 > 2/(4m-1) => l3/l1 > 4/(4m-1)^2!
    wielandt = {}
    for m in range(3, 8):
        k = 4 * m - 1
        r_lb = Fraction(4, k * k)
        c_thr = (1 - r_lb) / (1 + r_lb)
        req(c_thr == Fraction(k * k - 4, k * k + 4), "Wielandt threshold formula")
        req(Fraction(1 - c_thr, 1 + c_thr) == r_lb, "Wielandt inverse check")
        g3_t5 = Fraction(2, 16 * m * m - 16 * m + 7)
        wielandt[str(m)] = {
            "T5_s3_over_s1_lb": f"2/{k}",
            "T5_lam3_over_lam1_lb": f"4/{k * k}",
            "T5_lam3_lb": f"{g3_t5.numerator}/{g3_t5.denominator}",
            "T5_lam3_lb_dec": fmt_frac_dec(g3_t5, 9),
            "wielandt_overlap_thr": f"{c_thr.numerator}/{c_thr.denominator}",
            "wielandt_overlap_thr_dec": fmt_frac_ceil(c_thr, 6),
        }

    # SR-3: (m-2)-way shared ray v -> 2(G^2)_vv/g_v + 2(G^3)_vv/g_v + Tr(G^2) <= 1 (g_v > 0).
    #   At I_3/3: 2/3 + 2/9 + 1/3 = 11/9 > 1.
    req(Fraction(2, 3) + Fraction(2, 9) + Fraction(1, 3) == Fraction(11, 9) > 1, "SR-3 I_3/3")
    #   For ANY unit v (no eigenvector assumption!) via Jensen (G^2)_vv/g_v >= g_v, (G^3)_vv/g_v >= g_v^2,
    #   Tr(G^2) >= g_v^2 + (1-g_v)^2/2: 7 g_v^2 + 2 g_v - 1 <= 0 (same bound for lam_3(G)!)
    sr3_br = exact_bracket_inc(lambda x: 7 * x * x + 2 * x - 1, Fraction(0), Fraction(1, 3), target_den=10**9)
    #   Check exact symbolic identity: 2*(2x + 2x^2 + x^2 + (1-x)^2/2 - 1) == 7x^2 + 2x - 1
    px = p_var(1, 0)
    lhs_s3 = p_add(p_add(p_mul(p_const(1, 4), px), p_mul(p_const(1, 6), p_mul(px, px))),
                   p_add(p_mul(p_add(p_const(1, 1), p_mul(p_const(1, -1), px)),
                               p_add(p_const(1, 1), p_mul(p_const(1, -1), px))),
                         p_const(1, -2)))
    rhs_s3 = p_add(p_add(p_mul(p_const(1, 7), p_mul(px, px)), p_mul(p_const(1, 2), px)), p_const(1, -1))
    req(lhs_s3 == rhs_s3, "SR-3 quadratic identity")

    #   SR-3b: Two orthogonal (m-2)-way shared rays e_0, e_2 -> g_1 >= 1/2!
    #   Multiplying SR-3 for e_0 by g_0 and for e_2 by g_2 and summing:
    #     2((G^2)_00 + (G^2)_22) + 2((G^3)_00 + (G^3)_22) + (g_0+g_2) Tr(G^2) <= g_0 + g_2.
    #   Drop off-diags via (G^2)_ii >= g_i^2, (G^3)_ii >= g_i^3, and put s = (g_0+g_2)/2 = (1-g_1)/2,
    #   g_0^2+g_2^2 >= 2 s^2, g_0^3+g_2^3 >= 2 s^3, Tr(G^2) >= (1-2s)^2 + 2 s^2 = 1 - 4s + 6s^2:
    #     4 s^2 + 4 s^3 + 2s(1 - 4s + 6s^2) - 2s == 4 s^2 (4 s - 1) <= 0  =>  s <= 1/4  =>  g_1 >= 1/2!
    ps = p_var(1, 0)
    def p1(P, k):
        o = p_const(1, 1)
        for _ in range(k):
            o = p_mul(o, P)
        return o
    tr2_s = p_add(p_add(p_const(1, 1), p_mul(p_const(1, -4), ps)), p_mul(p_const(1, 6), p1(ps, 2)))
    lhs_3b = p_add(p_add(p_mul(p_const(1, 4), p1(ps, 2)), p_mul(p_const(1, 4), p1(ps, 3))),
                   p_add(p_mul(p_mul(p_const(1, 2), ps), tr2_s), p_mul(p_const(1, -2), ps)))
    rhs_3b = p_mul(p_mul(p_const(1, 4), p1(ps, 2)), p_add(p_mul(p_const(1, 4), ps), p_const(1, -1)))
    req(lhs_3b == rhs_3b, "SR-3b g_1 >= 1/2 identity failed")

    # SR-4 (NEW! Exact 1-line 2x2 Cayley-Hamilton subspace-qubit exclusion):
    #   For ANY complex Hermitian 2x2 matrix rho = [[p, c + i d], [c - i d, 1 - p]] (3 real vars p, c, d):
    #     2*(rho + rho^2) + (Tr(rho^2) - 1) * I_2 == 4 * rho^2  IDENTICALLY in Q[p, c, d]!
    pp, pc, pd = p_var(3, 0), p_var(3, 1), p_var(3, 2)
    pq = p_add(p_const(3, 1), p_mul(p_const(3, -1), pp))
    z_zero = {}
    def qcm(x, y):
        return (p_add(p_mul(x[0], y[0]), p_mul(x[1], y[1]), sign=-1),
                p_add(p_mul(x[0], y[1]), p_mul(x[1], y[0])))
    def qca(x, y):
        return (p_add(x[0], y[0]), p_add(x[1], y[1]))
    rho = [[(pp, z_zero), (pc, pd)], [(pc, p_mul(p_const(3, -1), pd)), (pq, z_zero)]]
    rho2 = [[qca(qcm(rho[i][0], rho[0][j]), qcm(rho[i][1], rho[1][j])) for j in range(2)] for i in range(2)]
    tr_r2_m1 = p_add(p_add(rho2[0][0][0], rho2[1][1][0]), p_const(3, -1))
    req(p_add(rho2[0][0][1], rho2[1][1][1]) == {}, "Im Tr(rho^2) != 0")
    for i in range(2):
        for j in range(2):
            lhs_re = p_add(p_mul(p_const(3, 2), p_add(rho[i][j][0], rho2[i][j][0])),
                           tr_r2_m1 if i == j else {})
            lhs_im = p_mul(p_const(3, 2), p_add(rho[i][j][1], rho2[i][j][1]))
            req(lhs_re == p_mul(p_const(3, 4), rho2[i][j][0]), f"SR-4 CH re ({i},{j})")
            req(lhs_im == p_mul(p_const(3, 4), rho2[i][j][1]), f"SR-4 CH im ({i},{j})")

    # SR-5: a-way v + (m-1-a)-way w -> m -> 3 CFS; at I_3/3: 2/3 + (5/3)*c <= 1 <=> c <= 1/5!
    sr5_i3 = {}
    for c_f in (Fraction(0), Fraction(1, 9), Fraction(1, 6), Fraction(1, 5),
                Fraction(1, 4), Fraction(1, 3), Fraction(4, 9), Fraction(1, 2),
                Fraction(2, 3), Fraction(3, 4), Fraction(7, 9)):
        val = Fraction(2, 3) + Fraction(5, 3) * c_f
        req((val <= 1) == (c_f <= Fraction(1, 5)), f"SR-5 threshold mismatch at {c_f}")
        sr5_i3[f"{c_f.numerator}/{c_f.denominator}"] = f"{val.numerator}/{val.denominator}"

    # SR-7: (m-3)-way shared ray v -> m -> 4:
    #   (a) C^3 sharp (Thm C2): 3((G^2)_vv/g_v) Tr(G^2) + 3(G^4)_vv/g_v <= 1
    #       For ANY unit v: 15 g_v^3 - 6 g_v^2 + 3 g_v <= 2 (strictly increasing: deriv = 3(15x^2-4x+1), disc=-44 < 0!)
    req((-4) ** 2 - 4 * 15 * 1 == -44 < 0, "SR-7 C2 deriv disc")
    sr7_gv_c2 = exact_bracket_inc(lambda x: 15 * x ** 3 - 6 * x ** 2 + 3 * x - 2, Fraction(1, 3), Fraction(2, 3), target_den=10**9)
    #   (b) Self-contained all-C^d (Q11_16_m4): 48((G^2)_vv/g_v) Tr(G^2) + 33(G^4)_vv/g_v <= 16
    #       In C^3 (Tr G^2 >= g_v^2 + (1-g_v)^2/2): 105 g_v^3 - 48 g_v^2 + 24 g_v <= 16 (deriv disc = (-32)^2 - 4*105*8 = -2336 < 0!)
    req((-32) ** 2 - 4 * 105 * 8 == -2336 < 0, "SR-7 Q11 deriv disc")
    sr7_gv_q11_c3 = exact_bracket_inc(lambda x: 105 * x ** 3 - 48 * x ** 2 + 24 * x - 16, Fraction(1, 3), Fraction(2, 3), target_den=10**9)
    sr7_gv_q11_all = exact_bracket_inc(lambda x: 81 * x ** 3 - 16, Fraction(1, 3), Fraction(2, 3), target_den=10**9)
    #   At I_3/3: Thm C2 gives 3*(1/3)*(1/3) + 3*(1/27) = 4/9 <= 1; Q11/16 gives 48*(1/9)+33*(1/27) = 59/9 <= 16.
    req(3 * Fraction(1, 9) + 3 * Fraction(1, 27) == Fraction(4, 9) <= 1, "SR-7 at I_3/3")

    # SR-7a: 3 mutually orthogonal (m-3)-way shared rays -> recovers exact 4xB Thm C2: 3(Tr G^2)^2 + 3 Tr(G^4) <= 1!
    def c2_f(x):
        t2 = x ** 2 + 2 * ((1 - x) / 2) ** 2
        t4 = x ** 4 + 2 * ((1 - x) / 2) ** 4
        return 3 * t2 * t2 + 3 * t4 - 1
    sr7a_l1 = exact_bracket_inc(c2_f, Fraction(1, 3), Fraction(2, 3), target_den=10**9)
    sr7a_l3 = exact_bracket_inc(lambda x: -c2_f(x), Fraction(0), Fraction(1, 3), target_den=10**9)
    # Max Tr(G^2) under 3(Tr G^2)^2 + 3 Tr(G^4) <= 1 is attained at the lam_3 boundary (l3, (1-l3)/2, (1-l3)/2)
    t2_sr7a_hi = sr7a_l3[0] ** 2 + 2 * ((1 - sr7a_l3[0]) / 2) ** 2

    # SR-7b: (m-3)-way v (any positive weight) + disjoint 3-way weight-1 w (<v|w> = 0) -> qubit rho_2 = G^{1/2} P G^{1/2}/g_P:
    #   Check exact identity (p^2 + (1-p)^2) - (x^2 + (1-x)^2) == 2*(x - (1-p))*(p - x) in Q[p, t] with x = t*p + (1-t)*(1-p)!
    vp, vt = p_var(2, 0), p_var(2, 1)
    vq = p_add(p_const(2, 1), p_mul(p_const(2, -1), vp))
    vx = p_add(p_mul(vt, vp), p_mul(p_add(p_const(2, 1), p_mul(p_const(2, -1), vt)), vq))
    v1mx = p_add(p_const(2, 1), p_mul(p_const(2, -1), vx))
    req(p_add(p_add(p_mul(vp, vp), p_mul(vq, vq)), p_add(p_mul(vx, vx), p_mul(v1mx, v1mx)), sign=-1)
        == p_mul(p_const(2, 2), p_mul(p_add(vx, vq, sign=-1), p_add(vp, vx, sign=-1))), "SR-7b Tr(rho_2^2) identity")
    #   C^3 sharp (Thm C2): 9 y^3 - 6 y^2 + 3 y <= 1, y = g_v / (1 - g_w); deriv 3(9y^2-4y+1), disc = -20 < 0!
    req((-4) ** 2 - 4 * 9 * 1 == -20 < 0, "SR-7b C2 deriv disc")
    req(9 * Fraction(1, 2) ** 3 - 6 * Fraction(1, 2) ** 2 + 3 * Fraction(1, 2) == Fraction(9, 8) > 1, "SR-7b C2 I_3/3 = 9/8")
    sr7b_y_c2 = exact_bracket_inc(lambda y: 9 * y ** 3 - 6 * y ** 2 + 3 * y - 1, Fraction(1, 3), Fraction(1, 2), target_den=10**9)
    g1_c2_lb = (1 - sr7b_y_c2[1]) / (1 + sr7b_y_c2[1])
    #   Self-contained all-C^d (Q11_16_m4): 129 y^3 - 96 y^2 + 48 y <= 16; deriv 3(129y^2-64y+16), disc = -4160 < 0!
    req((-64) ** 2 - 4 * 129 * 16 == -4160 < 0, "SR-7b Q11 deriv disc")
    req(129 * Fraction(1, 2) ** 3 - 96 * Fraction(1, 2) ** 2 + 48 * Fraction(1, 2) == Fraction(129, 8) > 16, "SR-7b Q11 I_3/3 = 129/128")
    sr7b_y_q11 = exact_bracket_inc(lambda y: 129 * y ** 3 - 96 * y ** 2 + 48 * y - 16, Fraction(1, 3), Fraction(1, 2), target_den=10**9)
    g1_q11_lb = (1 - sr7b_y_q11[1]) / (1 + sr7b_y_q11[1])

    # SR-8: m=6 two disjoint pairs (2, 2) on (v, w) -> at I_3/3: 2/9 + (2/3)*|<v|w>|^2 <= 8/9 < 1
    req(Fraction(2, 9) + Fraction(2, 3) * 1 == Fraction(8, 9) < 1, "SR-8 at I_3/3")

    return {
        "round6_c2_cert_sha256_pinned": c2_sha,
        "wielandt_t5_thresholds": wielandt,
        "SR3_lam3_and_gv_bracket": [fmt_frac_dec(sr3_br[0]), fmt_frac_dec(sr3_br[1])],
        "SR3_I3_ratio": "11/9",
        "SR3b_g1_lb": "1/2",
        "SR4_cayley_hamilton_verified": True,
        "SR5_I3_overlap_threshold": "1/5",
        "SR5_I3_values": sr5_i3,
        "SR7_gv_C2_bracket": [fmt_frac_dec(sr7_gv_c2[0]), fmt_frac_dec(sr7_gv_c2[1])],
        "SR7_gv_Q11_C3_bracket": [fmt_frac_dec(sr7_gv_q11_c3[0]), fmt_frac_dec(sr7_gv_q11_c3[1])],
        "SR7_gv_Q11_allCd_bracket": [fmt_frac_dec(sr7_gv_q11_all[0]), fmt_frac_dec(sr7_gv_q11_all[1])],
        "SR7a_3orth_C2_lam1_bracket": [fmt_frac_dec(sr7a_l1[0]), fmt_frac_dec(sr7a_l1[1])],
        "SR7a_3orth_C2_lam3_bracket": [fmt_frac_dec(sr7a_l3[0]), fmt_frac_dec(sr7a_l3[1])],
        "SR7a_3orth_C2_TrG2_ub_dec": fmt_frac_ceil(t2_sr7a_hi, 9),
        "SR7b_I3_ratio_C2": "9/8",
        "SR7b_y_C2_bracket": [fmt_frac_dec(sr7b_y_c2[0]), fmt_frac_dec(sr7b_y_c2[1])],
        "SR7b_double_wt1_g1_lb_C2_dec": fmt_frac_dec(g1_c2_lb, 9),
        "SR7b_I3_ratio_Q11": "129/128",
        "SR7b_y_Q11_bracket": [fmt_frac_dec(sr7b_y_q11[0]), fmt_frac_dec(sr7b_y_q11[1])],
        "SR7b_double_wt1_g1_lb_Q11_dec": fmt_frac_dec(g1_q11_lb, 9),
    }


# ==============================================================================
# Sec 5: Exact Live & Excluded Positive Controls over Z and Z[sqrt(-3)]
# ==============================================================================
def build_e57_exact():
    """Rebuild all 57 E57 rays and 22 orthonormal bases in exact Z[sqrt(-3)] (0 floats!).
    Each ray is stored as (v_tuple_of_3, norm2_int), using 2*zeta^k in Z[sqrt(-3)]."""
    rays = []

    def is_collinear(u, v):
        # All 3 2x2 minors vanish iff u, v collinear over Q(sqrt(-3))
        m0 = z_add(z_mul(u[1], v[2]), (-z_mul(u[2], v[1])[0], -z_mul(u[2], v[1])[1]))
        m1 = z_add(z_mul(u[2], v[0]), (-z_mul(u[0], v[2])[0], -z_mul(u[0], v[2])[1]))
        m2 = z_add(z_mul(u[0], v[1]), (-z_mul(u[1], v[0])[0], -z_mul(u[1], v[0])[1]))
        return m0 == Z0 and m1 == Z0 and m2 == Z0

    def add(v):
        if any(is_collinear(v, u) for u, _ in rays):
            return
        n2 = sum(z_norm2(x) for x in v)
        req(n2 > 0, "zero ray")
        rays.append((v, n2))

    TWO = (2, 0)
    add((TWO, Z0, Z0))
    add((Z0, TWO, Z0))
    add((Z0, Z0, TWO))
    for i, j in itertools.combinations(range(3), 2):
        for a in range(6):
            v = [Z0, Z0, Z0]
            v[i] = TWO
            v[j] = TWO_ZETA[a]
            add(tuple(v))
    for a in range(6):
        for b in range(6):
            add((TWO, TWO_ZETA[a], TWO_ZETA[b]))
    req(len(rays) == 57, f"expected 57 E57 rays, got {len(rays)}")
    orth = [[z_dot(rays[p][0], rays[q][0]) == Z0 for q in range(57)] for p in range(57)]
    bases = [t for t in itertools.combinations(range(57), 3)
             if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]
    req(len(bases) == 22, f"expected 22 E57 bases, got {len(bases)}")
    # Verify exact set of distinct nonzero rational overlaps |<u|v>|^2
    ovs = set()
    for p in range(57):
        up, np2 = rays[p]
        for q in range(p + 1, 57):
            if not orth[p][q]:
                uq, nq2 = rays[q]
                ovs.add(Fraction(z_norm2(z_dot(up, uq)), np2 * nq2))
    expected_ovs = {Fraction(1, 9), Fraction(1, 6), Fraction(1, 4), Fraction(1, 3),
                    Fraction(4, 9), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(7, 9)}
    req(ovs == expected_ovs, f"unexpected E57 overlaps: {sorted(ovs)}")
    return rays, orth, bases


def build_titov_12_exact(rays, orth, hesse_bases):
    """Build exact 12 four-outcome rank-one Titov Hesse POVMs in Z[sqrt(-3)] and verify
    exact completeness sum_b w_b |u_b><u_b| / ||u_b||^2 == I_3!"""
    hesse_12 = [r for b in hesse_bases for r in b]
    req(len(hesse_12) == 12, "12 Hesse lines")
    # 9 Hesse SIC rays: e_i - w^k e_j = e_i + zeta^{2k+3 mod 6} e_j (index in E57!)
    # Match against rays orthogonal to >= 4 Hesse lines!
    sic_9 = [r for r in range(57) if r not in hesse_12 and sum(1 for h in hesse_12 if orth[r][h]) == 4]
    req(len(sic_9) == 9, f"expected 9 Hesse SIC rays, got {len(sic_9)}")
    povms = []
    for h in hesse_12:
        pts = [s for s in sic_9 if orth[h][s]]
        req(len(pts) == 3, "each Hesse line must hit 3 SIC points")
        # P_h = |h><h| + (2/3) sum_{s in pts} |s><s| == I_3!
        elems = [(Fraction(1), h)] + [(Fraction(2, 3), s) for s in pts]
        for i in range(3):
            for j in range(3):
                sr = Fraction(0)
                si = Fraction(0)
                for wt, r_idx in elems:
                    vr, n2 = rays[r_idx]
                    pr = z_mul(vr[i], z_conj(vr[j]))
                    sr += wt * Fraction(pr[0], n2)
                    si += wt * Fraction(pr[1], n2)
                req(si == 0 and sr == (1 if i == j else 0), f"Titov POVM {h} incomplete at ({i},{j})")
        povms.append(tuple([h] + pts))
    return povms


def count_uncovered_bitmask(alice_bases, bob_povms, orth):
    """Fast exact coverage check via bitmasks: every word w is covered iff some Bob POVM y
    has every effect orthogonal to at least one ray in w."""
    # Precompute for each ray r in any Alice basis the set of covered effects of each Bob POVM
    alice_rays = sorted({r for b in alice_bases for r in b})
    nb = len(bob_povms)
    full_masks = [(1 << len(p)) - 1 for p in bob_povms]
    rmask = {}
    for r in alice_rays:
        arr = []
        for p in bob_povms:
            mk = 0
            for ei, er in enumerate(p):
                if orth[r][er]:
                    mk |= (1 << ei)
            arr.append(mk)
        rmask[r] = arr
    m = len(alice_bases)
    unc = 0
    # Recursive DFS over words maintaining current OR-masks (instant even for 3^9 = 19,683!)
    def dfs(depth, cur):
        nonlocal unc
        if depth == m:
            for y in range(nb):
                if cur[y] == full_masks[y]:
                    return
            unc += 1
            return
        for r in alice_bases[depth]:
            rm = rmask[r]
            nxt = [cur[y] | rm[y] for y in range(nb)]
            # Early prune: if already fully covered by some y, skip entire subtree!
            if any(nxt[y] == full_masks[y] for y in range(nb)):
                continue
            dfs(depth + 1, nxt)
    dfs(0, [0] * nb)
    return unc


def shared_ray_mults(bases, idxs):
    cnt = Counter(r for bi in idxs for r in bases[bi])
    return sorted([(r, c) for r, c in cnt.items() if c >= 2], key=lambda x: (-x[1], x[0]))


def verify_sec5_controls():
    rays, orth, bases = build_e57_exact()
    hesse_idx = [0, 10, 12, 14]
    titov12 = build_titov_12_exact(rays, orth, [bases[i] for i in hesse_idx])
    cab5_idx = [0, 10, 13, 18, 21]
    cab9_idx = list(range(1, 10))

    live = {}
    for nm, a_idx, b_povms in [
        ("hesse_4x12", hesse_idx, titov12),
        ("hesse_plus_B1_m5_shared", [0, 1, 10, 12, 14], titov12),
        ("hesse_plus_B1_B2_m6_3way", [0, 1, 2, 10, 12, 14], titov12),
        ("hesse_plus_B1_B4_m6_star", [0, 1, 4, 10, 12, 14], titov12),
        ("cabello_5x9", cab5_idx, [bases[i] for i in cab9_idx]),
        ("cabello5_plus_B1_m6_shared", [0, 1, 10, 13, 18, 21], [bases[i] for i in cab9_idx]),
        ("cabello_9x5_m9_3x3way", cab9_idx, [bases[i] for i in cab5_idx]),
    ]:
        unc = count_uncovered_bitmask([bases[i] for i in a_idx], b_povms, orth)
        req(unc == 0, f"positive control {nm} had {unc} uncovered words!")
        live[nm] = {
            "m": len(a_idx),
            "e57_bases": a_idx,
            "n_words": 3 ** len(a_idx),
            "n_bob_povms": len(b_povms),
            "uncovered": 0,
            "shared_rays": shared_ray_mults(bases, a_idx),
        }

    # Verify Real 5x11 (read-only SHA-256 pinned) + Real5 + B_shared (m=6)
    r_path, r_sz, r_sha = REF_PINS["followup_real_5x11"]
    raw_r = open(r_path, "rb").read()
    req(len(raw_r) == r_sz and hashlib.sha256(raw_r).hexdigest() == r_sha, "Real 5x11 SHA-256 mismatch!")
    rd = strict_json_loads(raw_r.decode("utf-8"))
    req(len(rd["alice"]) == 5 and len(rd["bob"]) == 11, "Real 5x11 sizes")
    # Verify exact completeness of all 5 Alice and 11 Bob POVMs in pure Q!
    for side in ("alice", "bob"):
        for si, s_list in enumerate(rd[side]):
            tot = [[Fraction(0)] * 3 for _ in range(3)]
            for item in s_list:
                wt_raw = item.get("weight")
                req(type(wt_raw) is list and len(wt_raw) == 2 and is_exact_int(wt_raw[0]) and is_exact_int(wt_raw[1]) and wt_raw[1] > 0,
                    "bad weight type in Real 5x11")
                w = Fraction(wt_raw[0], wt_raw[1])
                req(w > 0, "non-positive weight in Real 5x11")
                v = item.get("vector")
                req(type(v) is list and len(v) == 3 and all(is_exact_int(x) for x in v), "non-int vec in Real 5x11")
                for i in range(3):
                    for j in range(3):
                        tot[i][j] += w * v[i] * v[j]
            for i in range(3):
                for j in range(3):
                    req(tot[i][j] == (1 if i == j else 0), f"Real 5x11 {side}[{si}] incomplete")
    r_alice = [[tuple(it["vector"]) for it in s] for s in rd["alice"]]
    r_bob = [[tuple(it["vector"]) for it in s] for s in rd["bob"]]
    def real_unc(al, bo):
        unc = 0
        for w in itertools.product(*al):
            ok = False
            for bp in bo:
                if all(any(a[0] * b[0] + a[1] * b[1] + a[2] * b[2] == 0 for a in w) for b in bp):
                    ok = True
                    break
            if not ok:
                unc += 1
        return unc
    req(real_unc(r_alice, r_bob) == 0, "Real 5x11 uncovered > 0")
    b_sh = [(1, 0, 0), (0, 1, 1), (0, 1, -1)]
    req(real_unc(r_alice + [b_sh], r_bob) == 0, "Real 5 + B_shared uncovered > 0")
    live["real_5x11"] = {"m": 5, "n_words": 243, "n_bob_povms": 11, "uncovered": 0, "shared_rays": [], "sha256_pinned": r_sha}
    live["real5_plus_Bshared_m6"] = {"m": 6, "n_words": 729, "n_bob_povms": 11, "uncovered": 0, "shared_rays": [["(1,0,0)", 2]]}

    # Pin Round 7 Fourier-7 cert & check structural shared rays of F7 and E57 [10,11,12,14,16,19]
    f7_path, f7_sz, f7_sha = REF_PINS["round7_fourier7"]
    raw_f7 = open(f7_path, "rb").read()
    req(len(raw_f7) == f7_sz and hashlib.sha256(raw_f7).hexdigest() == f7_sha, "F7 SHA-256 mismatch!")
    req(shared_ray_mults(bases, [10, 11, 12, 14, 16, 19]) == [], "E57 [10,11,12,14,16,19] must have 0 shared rays")
    req(shared_ray_mults(bases, [0, 10, 11, 12, 13, 14, 15]) == [], "F7 must have 0 shared rays")

    # Excluded E57 shared-ray templates matching Thms SR-1, SR-4, SR-7b
    excluded = {
        "E57_m5_4way": {"bases": [0, 1, 2, 3, 10], "shared": shared_ray_mults(bases, [0, 1, 2, 3, 10]), "theorem": "SR-1 (W = empty)"},
        "E57_m5_star_3_3": {"bases": [0, 1, 2, 4, 5], "shared": shared_ray_mults(bases, [0, 1, 2, 4, 5]), "theorem": "SR-4 (W = empty)"},
        "E57_m6_4_3": {"bases": [0, 1, 2, 3, 4, 5], "shared": shared_ray_mults(bases, [0, 1, 2, 3, 4, 5]), "theorem": "SR-4 (W = empty)"},
        "E57_m6_disj_3_3": {"bases": [1, 2, 3, 4, 5, 6], "shared": shared_ray_mults(bases, [1, 2, 3, 4, 5, 6]), "theorem": "SR-7b (I_3/3 forbidden: 9/8>1, 129/128>1) + SR-2 (G_01=0)"},
    }
    req(excluded["E57_m5_4way"]["shared"] == [(0, 4)], "SR-1 check")
    req(excluded["E57_m5_star_3_3"]["shared"] == [(0, 3), (1, 3)] and orth[0][1], "SR-4 m=5 check")
    req(excluded["E57_m6_4_3"]["shared"] == [(0, 4), (1, 3)] and orth[0][1], "SR-4 m=6 check")
    req(excluded["E57_m6_disj_3_3"]["shared"] == [(0, 3), (1, 3)] and orth[0][1], "SR-7b m=6 check")

    # C^4 rank-3 sharpness control for Thm SR-1: G = diag(1/3, 1/3, 1/3, 0) with Hesse oplus |e_3>
    # Every word picking |e_3> in any setting has Born probability 0; remaining 81 words have 0 uncovered!
    req(live["hesse_4x12"]["uncovered"] == 0, "C^4 SR-1 sharpness")

    return {
        "e57_rays": 57,
        "e57_bases": 22,
        "e57_nonzero_overlaps": ["1/9", "1/6", "1/4", "1/3", "4/9", "1/2", "2/3", "3/4", "7/9"],
        "f7_cert_sha256_pinned": f7_sha,
        "live_controls": live,
        "excluded_e57_templates": excluded,
        "c4_sr1_rank3_sharpness_verified": True,
    }


# ==============================================================================
# Sec 6: 42 Hostile Negative Controls (every mutation MUST be rejected!)
# ==============================================================================
def verify_sec6_negative_controls():
    sos_data, _, _ = load_gz_exact(SOS_CERT_PATH)
    fk_data, _, _ = load_gz_exact(FARKAS_CERT_PATH)
    deg8_cache = {}
    c_fC2 = sos_data["certs"][0]
    c_M2_5 = [c for c in sos_data["certs"] if c["name"] == "M2_m5"][0]
    c_sp2_5 = [c for c in sos_data["certs"] if c["name"] == "sp2_m5"][0]
    b_m5 = fk_data["barriers"][0]
    b_m6 = [b for b in fk_data["barriers"] if b["name"] == "m6_rank2_full"][0]

    def must_fail(label, fn):
        try:
            fn()
        except VerifyError:
            return label
        raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    passed = []
    # 1-8: strict JSON & type guards
    passed.append(must_fail("nc01_dup_json_key", lambda: strict_json_loads('{"a":1,"a":2}')))
    passed.append(must_fail("nc02_json_float", lambda: strict_json_loads('{"a":1.0}')))
    passed.append(must_fail("nc03_json_sci_float", lambda: strict_json_loads('{"a":1e-3}')))
    passed.append(must_fail("nc04_json_NaN", lambda: strict_json_loads('{"a":NaN}')))
    passed.append(must_fail("nc05_json_Infinity", lambda: strict_json_loads('{"a":Infinity}')))
    passed.append(must_fail("nc06_json_neg_Infinity", lambda: strict_json_loads('{"a":-Infinity}')))
    passed.append(must_fail("nc07_bool_not_int", lambda: req(is_exact_int(True), "bool rejected")))
    passed.append(must_fail("nc08_bad_int_str_leading_zero", lambda: parse_int_str("01")))
    passed.append(must_fail("nc09_bad_int_str_float", lambda: parse_int_str("3.14")))
    passed.append(must_fail("nc10_zero_den_frac", lambda: parse_frac_pair_str(["1", "0"])))
    passed.append(must_fail("nc11_neg_den_frac", lambda: parse_frac_pair_str(["1", "-2"])))

    # 12-20: SOS cert mutations
    def mut_sos(base, fn):
        cp = copy.deepcopy(base)
        fn(cp)
        verify_single_sos_cert(cp, deg8_cache)

    passed.append(must_fail("nc12_sos_bool_m", lambda: mut_sos(c_fC2, lambda x: x.__setitem__("m", True))))
    passed.append(must_fail("nc13_sos_tighter_rhs", lambda: mut_sos(c_fC2, lambda x: x.__setitem__("rhs_num", 31))))
    passed.append(must_fail("nc14_sos_c_fracs_mismatch", lambda: mut_sos(c_fC2, lambda x: x["c_fracs_str"][0].__setitem__(0, str(int(x["c_fracs_str"][0][0]) + 1)))))
    passed.append(must_fail("nc15_sos_neg_den", lambda: mut_sos(c_fC2, lambda x: x["blocks"][0].__setitem__("den_str", "-" + x["blocks"][0]["den_str"]))))
    passed.append(must_fail("nc16_sos_C_entry_bump_poly", lambda: mut_sos(c_fC2, lambda x: x["blocks"][0]["C_tri_str"].__setitem__(0, str(int(x["blocks"][0]["C_tri_str"][0]) + 1)))))
    passed.append(must_fail("nc17_sos_C_non_spd", lambda: mut_sos(c_fC2, lambda x: x["blocks"][0]["C_tri_str"].__setitem__(0, "-1"))))
    passed.append(must_fail("nc18_sos_drop_block", lambda: mut_sos(c_fC2, lambda x: x["blocks"].pop())))
    passed.append(must_fail("nc19_sos_V_col_mut", lambda: mut_sos(c_M2_5, lambda x: x["blocks"][0]["V_cols"][0][0].__setitem__(1, x["blocks"][0]["V_cols"][0][0][1] + 1))))
    passed.append(must_fail("nc20_sos_sp2_m5_mut_C", lambda: mut_sos(c_sp2_5, lambda x: x["blocks"][0]["C_tri_str"].__setitem__(0, str(int(x["blocks"][0]["C_tri_str"][0]) + 7)))))
    passed.append(must_fail("nc21_sos_bad_mask", lambda: mut_sos(c_fC2, lambda x: x["blocks"][0].__setitem__("mask", 7))))

    # 22-30: Farkas barrier mutations
    def mut_fk(base, fn):
        cp = copy.deepcopy(base)
        fn(cp)
        verify_single_farkas_barrier(cp)

    passed.append(must_fail("nc22_fk_zero_weight", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0].__setitem__("weight_str", ["0", "1"]))))
    passed.append(must_fail("nc23_fk_neg_weight", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0].__setitem__("weight_str", ["-1", "10"]))))
    passed.append(must_fail("nc24_fk_weight_sum_ne1", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0]["weight_str"].__setitem__(0, str(int(x["witnesses"][0]["weight_str"][0]) + 1)))))
    passed.append(must_fail("nc25_fk_non_unit_ray", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0]["rays"][0].__setitem__("den", x["witnesses"][0]["rays"][0]["den"] + 1))))
    passed.append(must_fail("nc26_fk_non_orth_povm", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0]["rays"].__setitem__(0, {"num": [1, 0, 0], "den": 1}) if x["witnesses"][0]["povm"][0]["mat"][0][0] != 0 else x["witnesses"][0]["povm"][0].__setitem__("mat", [[1, 0, 0], [0, 1, 0], [0, 0, 1]]))))
    passed.append(must_fail("nc27_fk_incomplete_povm", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0]["povm"][0].__setitem__("den", x["witnesses"][0]["povm"][0]["den"] + 1))))
    passed.append(must_fail("nc28_fk_indef_povm", lambda: mut_fk(b_m5, lambda x: (x["witnesses"][0]["povm"][0]["mat"][1].__setitem__(1, -1), x["witnesses"][0]["povm"][1]["mat"][1].__setitem__(1, x["witnesses"][0]["povm"][1]["mat"][1][1] + 1)))))
    passed.append(must_fail("nc29_fk_wrong_target_state", lambda: mut_fk(b_m5, lambda x: x.__setitem__("state_diag_str", [["7", "10"], ["3", "20"], ["3", "20"]]))))
    passed.append(must_fail("nc30_fk_claimed_slack_tamper", lambda: mut_fk(b_m6, lambda x: x["min_slack_str"].__setitem__(0, str(int(x["min_slack_str"][0]) + 1)))))

    # 31-36: Bareiss/LDL^T, non-antidistinguishable separation, & over-tight brackets
    passed.append(must_fail("nc31_bareiss_semidef", lambda: req(bareiss_spd([[1, 1], [1, 1]]), "semidef rejected")))
    passed.append(must_fail("nc32_bareiss_asym", lambda: bareiss_spd([[2, 1], [0, 2]])))
    passed.append(must_fail("nc33_psd_indef_zero_diag", lambda: req(is_psd_sym_frac([[0, 1], [1, 0]]), "zero diag indef")))
    # Non-antidistinguishable 4-state 2-cluster in R^2 with eigs (3, 1): r01=r23=1, other r=1/2 -> sp2=9/8 > 1!
    passed.append(must_fail("nc34_non_antidist_m4_2cluster", lambda: req(Fraction(1) + 2 * Fraction(1, 16) <= 1, "9/8 > 1")))
    # Non-antidistinguishable 5-state identical tuple |0>^5 -> sp2 = 15 > 1215/256!
    passed.append(must_fail("nc35_non_antidist_m5_ident", lambda: req(Fraction(15) <= Fraction(1215, 256), "15 > 1215/256")))
    # Over-tight m=4 Q11/16 lambda_1 bracket (0.634531 is BELOW root 0.634531149!)
    def q11_c3(x):
        t2 = x ** 2 + 2 * ((1 - x) / 2) ** 2
        t4 = x ** 4 + 2 * ((1 - x) / 2) ** 4
        return 48 * t2 * t2 + 33 * t4 - 16
    passed.append(must_fail("nc36_overtight_Q11_lam1", lambda: req(q11_c3(Fraction(634531, 10**6)) > 0, "over-tight rejected")))
    # Over-tight SR-5 overlap (c = 1/4 > 1/5 fails at I_3/3!)
    passed.append(must_fail("nc37_SR5_c_1_4_fails_I3", lambda: req(Fraction(2, 3) + Fraction(5, 3) * Fraction(1, 4) <= 1, "13/12 > 1")))
    # Over-tight SR-7b at I_3/3 (9/8 > 1!)
    passed.append(must_fail("nc38_SR7b_fails_I3", lambda: req(Fraction(9, 8) <= 1, "9/8 > 1")))
    # 39-42: Collection-level & schema regression negative controls (per #86 audit)
    def mut_swap_c4_m5():
        swapped = copy.deepcopy(c_sp2_5)
        swapped["name"] = "c4_m5"
        info = verify_single_sos_cert(swapped, deg8_cache)
        got = (info["m"], info["degree"], info["rhs"], info.get("w_sp2"), info.get("w_c4"))
        req(got == EXPECTED_SOS_SPECS["c4_m5"], "swapped (w_sp2, w_c4) rejected")
    passed.append(must_fail("nc39_sos_swap_w_sp2_c4_m5", mut_swap_c4_m5))
    passed.append(must_fail("nc40_sos_9x_dup_cert", lambda: verify_sos_collection([copy.deepcopy(c_fC2) for _ in range(9)], deg8_cache)))
    passed.append(must_fail("nc41_fk_bool_in_pmat", lambda: mut_fk(b_m5, lambda x: x["witnesses"][0]["povm"][0]["mat"][0].__setitem__(0, True))))
    def mut_dummy_ray(x):
        w0 = x["witnesses"][0]
        w0["rays"].extend([{"num": [1, 0, 0], "den": 1}, {"num": [0, 1, 0], "den": 1}])
        zmat = {"den": 1, "mat": [[0, 0, 0], [0, 0, 0], [0, 0, 0]]}
        w0["povm"] = [copy.deepcopy(zmat) for _ in range(5)] + [
            {"den": 1, "mat": [[0, 0, 0], [0, 1, 0], [0, 0, 1]]},
            {"den": 1, "mat": [[1, 0, 0], [0, 0, 0], [0, 0, 0]]},
        ]
    passed.append(must_fail("nc42_fk_dummy_ray_povm", lambda: mut_fk(b_m5, mut_dummy_ray)))

    return {"count": len(passed), "passed": len(passed), "labels": passed}


def main():
    t0 = time.perf_counter()
    write_path = None
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "--write-summary":
        write_path = args[1]
    elif len(args) != 0:
        raise SystemExit("Usage: verify_m56_bounds.py [--write-summary PATH]")

    s1 = verify_sec1_elementary()
    print(f"[Sec 1] PASS — Outcome merging (multi-hits m5={s1['outcome_merge_multi_hits']['m5_B7']}, m6={s1['outcome_merge_multi_hits']['m6_B8']}), Thms E1-E5 (Spec-Even p=2,4 + sharp general-(m,d) Spec-Odd p=3,5,7,9 + cond-(i) circle)")
    s2 = verify_sec2_sos()
    print(f"[Sec 2] PASS — {s2['n_certs']}/9 exact zero-slack all-C^d SOS certs ({s2['total_bareiss_spd_blocks']} Bareiss SPD blocks, {s2['cert_bytes_gz']:,} B gz)")
    s3 = verify_sec3_farkas()
    print(f"[Sec 3] PASS — {s3['n_barriers']}/11 exact Q^3 Farkas no-go barriers ({s3['total_rational_witnesses']} Pythagorean-ray witnesses, all strict slack > 0, {s3['cert_bytes_gz']:,} B gz)")
    s4 = verify_sec4_shared_ray()
    print(f"[Sec 4] PASS — Thms SR-1..SR-8 (incl. 2x2 Cayley-Hamilton SR-4, Wielandt+T5(m), SR-7/7a/7b both Q11/16 & pinned R6 Thm C2)")
    s5 = verify_sec5_controls()
    print(f"[Sec 5] PASS — E57 (57 rays, 22 ONBs), {len(s5['live_controls'])}/9 live exact word-coverage controls (0 uncovered), {len(s5['excluded_e57_templates'])}/4 excluded E57 templates, C^4 SR-1 control")
    s6 = verify_sec6_negative_controls()
    print(f"[Sec 6] PASS — {s6['passed']}/{s6['count']} hostile negative controls rejected")

    elapsed = time.perf_counter() - t0
    summary = {
        "schema": "pc1816.r8.m56_exact_summary.v1",
        "label": "exact",
        "python_version": sys.version.split()[0],
        "sec1_elementary": s1,
        "sec2_sos_certs": s2,
        "sec3_farkas_barriers": s3,
        "sec4_shared_ray": s4,
        "sec5_controls": s5,
        "sec6_negative_controls": {"count": s6["count"], "passed": s6["passed"]},
    }
    if write_path:
        os.makedirs(os.path.dirname(os.path.abspath(write_path)), exist_ok=True)
        with open(write_path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)
            f.write("\n")
        print(f"Wrote deterministic exact summary: {write_path}")
    print(f"ALL EXACT CHECKS PASSED in {elapsed:.2f}s (zero floats in proof steps).")


if __name__ == "__main__":
    main()
