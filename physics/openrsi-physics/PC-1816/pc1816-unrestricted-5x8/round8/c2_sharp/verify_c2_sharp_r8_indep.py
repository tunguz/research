#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier for Round 8 Wave 2 (`round8/c2_sharp/`).

Stock macOS `/usr/bin/python3 -B` (Python 3.9.6), stdlib-only, ZERO repository imports
and ZERO code imported from `verify_c2_sharp_r8.py`.
Refuses `-O` / `-OO` (`not __debug__`) and `PYTHONOPTIMIZE` outside `("", "0")`.

Distinct verification algorithms (avoiding same-bug coupling with primary verifier):
  1. PD certification:
     - Reverse-order (n-1 -> 0) exact `Fraction` U D U^T factorization WITH explicit
       entrywise `U D U^T == M` reconstruction for all blocks with `dim <= 24`
       (all of Thm A1, all 16 partial transposes of Thm W4 R_BE, ALL 6 new D_4 deg-4
       certs, plus small blocks of W1 d4 / R6 / d5 certs).
     - Reverse-order (n-1 -> 0) exact fraction-free integer Bareiss with explicit
       `divmod` exact-divisibility checks (`rem == 0`) AND Sylvester exact minor
       reconstruction checks (`M[i,j] == sum_k L[i,k]*L[j,k]/(d_{k-1}*d_k)`) on all
       diagonal entries plus border rows for every `dim > 24` block.
  2. Polynomial-identity replay:
     - Independent frame construction + forward-scattered Z group averaging
       (`U_pi M U_pi^T` scattered onto `pi(monom)`) across ALL 18 certificates
       (12 new + 6 read-only pinned baseline = 631,969 exact Z equations).
  3. Direct exact Q(i) block-by-block Hermitian SOS evaluation:
     - Replays `cert_d4_asym_120` at w=(3,2,7,5), e^{i phi_0}=(5-12i)/13 and
       `cert_d4_asym_211` at w=(2,5,3,1), e^{i phi_1}=(8+15i)/17, e^{i phi_2}=(-7+24i)/25,
       verifying BOTH exact `LHS == RHS` in Q(i) AND every individual block >= 0.
  4. Independent FIFO-BFS (`collections.deque`) 3D water-filling branch-and-bound with
     reverse tie-break splitting and `den=16` multiplier snapping for Thm W6a/W6b/W6c/W6d,
     plus exact Bernstein checks on s in [2/3, 2], analytic twin-corner closure, all-stratum
     u_2=u_3=0 & Thm U2 / u_3=0 Hessian checks, Thm W4/W5a/W5b & C^4 17/16 witnesses,
     direct polynomial sign verification of every archived width-10^-9 bracket, exact Q
     replay of the M_3=0 integer counterexample to Wave 1's numerical w19, and 21/21
     independent hostile negative controls.
"""
import collections
import copy
import fractions
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time

Frac = fractions.Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("FATAL: run without -O / -OO and without PYTHONOPTIMIZE.\n")
    sys.exit(2)

ROOT = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(ROOT, "results")

Z0 = Frac(0)
Z1 = Frac(1)
Z2 = Frac(2)
Z3 = Frac(3)
Z4 = Frac(4)

EDGES = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
PMATCH = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
CYCS = ((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3))
TRIS = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
ALLOWED_MASKS = frozenset((0, 1, 2, 3, 4, 5, 6, 8))

# Pinned manifest: (relpath, sha256, gzip_bytes, ...)
PIN_A1 = (
    "../c2_sos/certs/cert_allcd_2sp2_sr2.json.gz",
    "cb28fadeefbd2aca85ea88b283979b6d0501a8acdd83e6a227800897cd74b645",
    422,
    12000,
)
PIN_R6 = (
    "../../round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz",
    "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8",
    63394,
    10**9,
)
PIN_W1_LIST = (
    ("../c2_sos/certs/cert_d4_111.json.gz", "c52a904e1b11c7c7fd285000574d55f83f92d95e9b51e0a64d16d3f75e8709de", 21650, "sp2_sab_sr2_le_3751_1000", 1, 1, 1, 3751, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_432.json.gz", "5ec5fffcb0422d8df068085a7686ae2535831eedcd1c0fae7940379c02e1d009", 24216, "4sp2_3sab_2sr2_le_9001_1000", 4, 3, 2, 9001, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_321.json.gz", "28a22c47e8c65790c931e7f70e8df9b661f39f0d508007ca3124eb262f470051", 23090, "3sp2_2sab_sr2_le_5251_1000", 3, 2, 1, 5251, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_221.json.gz", "27c5568f7d5e3f3adf4bc103e18077c6adb10305e9559d68efbeee0927a7b4a2", 23677, "2sp2_2sab_sr2_le_4751_1000", 2, 2, 1, 4751, 1000, 10**8, 50),
)
NEW_D4_LIST = (
    ("certs/cert_d4_asym_120.json.gz", "41d1c6ef7a6d4700dd22065fe7fcb2d620d36fd80061333fe069acc602538f14", 15782, "d4_asym_120", "c0", (0,), 1, 2, 0, 10001, 10000, 10**9, 60),
    ("certs/cert_d4_asym_211.json.gz", "97a1f986f2035451f6204739e5eef083503acb23b47f2fa16f279968430b5656", 26620, "d4_asym_211", "c12", (1, 2), 2, 1, 1, 4251, 1000, 10**8, 97),
    ("certs/cert_d4_asym_432.json.gz", "ad363f59f27d882e6b3a2e674f58aafcbbbc013acc61041b992734117387e102", 27949, "d4_asym_432", "c12", (1, 2), 4, 3, 2, 8751, 1000, 10**8, 97),
    ("certs/cert_d4_asym_522.json.gz", "6de0a9a50ef8107bcf7c63c24cc425b5627df2d98229d0fbbb4c4e0251a539d0", 27295, "d4_asym_522", "c12", (1, 2), 5, 2, 2, 9087, 1000, 10**8, 97),
    ("certs/cert_d4_asym_944.json.gz", "141e86c6b555b9b23a16f3f61ad965b18ca47f05382e2c6764716269a7ea5bc6", 28240, "d4_asym_944", "c12", (1, 2), 9, 4, 4, 438, 25, 10**8, 97),
    ("certs/cert_d4_asym_532.json.gz", "3db805992b864214b75c16911c79a93fe62f48ce859ddfcb34c155f028670def", 26899, "d4_asym_532", "c12", (1, 2), 5, 3, 2, 9271, 1000, 10**8, 97),
)
NEW_D5A_LIST = (
    ("certs/cert_d5_asym_522.json.gz", "d1c453d6393c73f338768db138d6a41c3bec01f1f7154f3d5cfa26c52f49ad87", 317962, "d5_asym_522", "c12", (1, 2), 5, 2, 2, 451, 50, 10**11, 13, 144),
)
NEW_D5S_LIST = (
    ("certs/cert_d5_522.json.gz", "a92436d97b2d1f24e7181aa8317512ef5ccd5997354c8a583d7587bab0b8f535", 198278, "d5_522", 5, 2, 2, 913, 100, 10**10, 8, 88),
    ("certs/cert_d5_211.json.gz", "62b18e7116554a4b41d4dfb061078b5faabf0a70d046f96d98946259fbb5d235", 212248, "d5_211", 2, 1, 1, 427, 100, 10**11, 8, 88),
    ("certs/cert_d5_11_4_4.json.gz", "381d58dcd4d390f88d5328e6f280ef88e06aad266d1747bae237b533ebf530e4", 209682, "d5_11_4_4", 11, 4, 4, 9501, 500, 10**11, 8, 88),
    ("certs/cert_d5_512.json.gz", "27ddbd854df049a023fa37eb3ccc0106e9e560f9cd4f1f7f878f909c6e492040", 202832, "d5_512", 5, 1, 2, 4501, 500, 10**11, 8, 88),
)
NEW_BE = (
    "certs/cert_ppt_be_522_nogo.json.gz",
    "179369b8f9b6f026db0574aff5f4225aca47ebf5b00e2bae2c52d2912f588418",
    832,
    100000,
)
PIN_CAB_SHA = "e2ed8b0e3cd4eb33ac4f510cfbc16150a21c4df4764c2f9823a8081616f85223"
PIN_W1_PB_SHA = "9b8e44efa3a5ca63eeff8379154db399466c5658ccab3bb3702ce374885c0252"

FAMS_W1_D4 = {
    "g00_d2": ((0, 0, 0, 0), ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1))),
    "g20_d1": ((2, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g11_d1": ((1, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m22": ((2, 2, 0, 0), ((0, 0, 0, 0),)),
    "m211": ((2, 1, 1, 0), ((0, 0, 0, 0),)),
    "m1111": ((1, 1, 1, 1), ((0, 0, 0, 0),)),
}
FAMS_S4_D5 = {
    "g001": ((2, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g012": ((1, 1, 1, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m3200": ((3, 2, 0, 0), ((0, 0, 0, 0),)),
    "m2111": ((2, 1, 1, 1), ((0, 0, 0, 0),)),
    "g000": ((3, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m3110": ((3, 1, 1, 0), ((0, 0, 0, 0),)),
    "m2210": ((2, 2, 1, 0), ((0, 0, 0, 0),)),
    "m4100": ((4, 1, 0, 0), ((0, 0, 0, 0),)),
}
FAMS_R6 = {k: FAMS_S4_D5[k] for k in ("g001", "g012", "m3200", "m2111")}


class IndepFail(Exception):
    """Raised on any failed independent exact check."""


def must(ok, msg):
    if not ok:
        raise IndepFail(msg)


def as_int(x, tag):
    if type(x) is not int:
        raise IndepFail(f"{tag}: non-int {type(x).__name__}")
    return x


def as_str(x, tag):
    if type(x) is not str:
        raise IndepFail(f"{tag}: non-str {type(x).__name__}")
    return x


def as_canon_int_str(x, tag):
    s = as_str(x, tag)
    must(len(s) > 0, f"{tag}: empty")
    body = s[1:] if s[0] == "-" else s
    must(len(body) > 0 and body.isascii() and body.isdigit(), f"{tag}: bad digits {s!r}")
    if len(body) > 1:
        must(body[0] != "0", f"{tag}: leading zero {s!r}")
    must(s != "-0", f"{tag}: negative zero")
    return int(s)


def as_finite_real(x, tag):
    must(type(x) in (int, float), f"{tag}: non-real {type(x).__name__}")
    if type(x) is float:
        must(math.isfinite(x), f"{tag}: non-finite float")
    return x


def as_list(x, tag, n=None):
    if type(x) is not list:
        raise IndepFail(f"{tag}: non-list {type(x).__name__}")
    if n is not None and len(x) != n:
        raise IndepFail(f"{tag}: len {len(x)} != {n}")
    return x


def exact_keys(d, keys, tag):
    if type(d) is not dict:
        raise IndepFail(f"{tag}: non-dict {type(d).__name__}")
    got = set(d.keys())
    exp = set(keys)
    if got != exp:
        raise IndepFail(f"{tag}: key mismatch miss={sorted(exp - got)} extra={sorted(got - exp)}")


def _strict_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise IndepFail(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _no_nan(tok):
    raise IndepFail(f"forbidden JSON token: {tok!r}")


def parse_json_strict(raw_str):
    try:
        return json.loads(raw_str, object_pairs_hook=_strict_pairs, parse_constant=_no_nan)
    except IndepFail:
        raise
    except Exception as exc:
        raise IndepFail(f"JSON parse error: {exc}")


def read_pinned_gz(relpath, sha_exp, size_exp):
    ap = os.path.normpath(os.path.join(ROOT, relpath))
    must(os.path.isfile(ap), f"missing {relpath}")
    with open(ap, "rb") as f:
        blob = f.read()
    must(len(blob) == size_exp, f"{relpath}: size {len(blob)} != {size_exp}")
    got = hashlib.sha256(blob).hexdigest()
    must(got == sha_exp, f"{relpath}: sha256 mismatch")
    text = gzip.decompress(blob).decode("utf-8")
    return parse_json_strict(text)


def read_pinned_json(relpath, sha_exp):
    ap = os.path.normpath(os.path.join(ROOT, relpath))
    must(os.path.isfile(ap), f"missing {relpath}")
    with open(ap, "rb") as f:
        blob = f.read()
    got = hashlib.sha256(blob).hexdigest()
    must(got == sha_exp, f"{relpath}: sha256 mismatch")
    return parse_json_strict(blob.decode("utf-8"))


def lcm2(a, b):
    return a // math.gcd(a, b) * b


# ---------------------------------------------------------------------------
# Distinct PD checks:
#   (A) Reverse-order (n-1 -> 0) exact Fraction U D U^T WITH full entrywise
#       reconstruction `U D U^T == M` (used for all dim <= 24 matrices!).
#   (B) Reverse-order (n-1 -> 0) exact fraction-free integer Bareiss with
#       `divmod` exact divisibility (`rem == 0`) AND exact Sylvester minor
#       reconstruction check on all diagonals + border rows (for dim > 24).
# ---------------------------------------------------------------------------
def cert_pd_reverse_udut_reconstruct(mat, tag):
    """Reverse-order exact Fraction U D U^T == M (unit upper-triangular U, D > 0)."""
    n = len(mat)
    must(n >= 1, f"{tag}: empty")
    for i in range(n):
        must(len(mat[i]) == n, f"{tag}: non-square")
        for j in range(i + 1, n):
            must(mat[i][j] == mat[j][i], f"{tag}: asymmetric")
    u = [[Z0] * n for _ in range(n)]
    d = [Z0] * n
    for k in range(n - 1, -1, -1):
        s = Frac(mat[k][k])
        for m in range(k + 1, n):
            ukm = u[k][m]
            if ukm:
                s -= ukm * ukm * d[m]
        must(s > 0, f"{tag}: UDU^T pivot {k} <= 0 ({s})")
        d[k] = s
        u[k][k] = Z1
        for i in range(k):
            t = Frac(mat[i][k])
            for m in range(k + 1, n):
                if u[i][m] and u[k][m]:
                    t -= u[i][m] * u[k][m] * d[m]
            u[i][k] = t / s
    # Explicit entrywise reconstruction U D U^T == M!
    for i in range(n):
        ui = u[i]
        for j in range(i, n):
            uj = u[j]
            acc = Z0
            for m in range(j, n):
                if ui[m] and uj[m]:
                    acc += ui[m] * d[m] * uj[m]
            must(acc == mat[i][j], f"{tag}: UDU^T recon fail at ({i},{j})")
    return min(d)


def cert_pd_reverse_bareiss_sylvester(mat, tag):
    """Reverse-order (n-1 -> 0) integer Bareiss + exact rem==0 + Sylvester diag/border recon."""
    n = len(mat)
    must(n >= 1, f"{tag}: empty")
    # Reverse index order: rmat[a][b] = mat[n-1-a][n-1-b]
    a = [[mat[n - 1 - i][n - 1 - j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            must(a[i][j] == a[j][i], f"{tag}: asymmetric")
    # Save fraction-free lower factors L[i][k] (i >= k) and trailing minors piv[k]
    piv = [0] * n
    l_cols = [None] * n
    prev = 1
    for k in range(n):
        pk = a[k][k]
        must(pk > 0, f"{tag}: rev-Bareiss pivot {k} <= 0")
        piv[k] = pk
        l_cols[k] = [a[i][k] for i in range(k, n)]
        if k == n - 1:
            break
        ak = a[k]
        for i in range(k + 1, n):
            ai = a[i]
            aik = ai[k]
            for j in range(i, n):
                num = pk * ai[j] - aik * ak[j]
                if prev == 1:
                    val = num
                else:
                    val, rem = divmod(num, prev)
                    must(rem == 0, f"{tag}: Bareiss non-exact div at ({k},{i},{j})")
                ai[j] = val
            for j in range(k + 1, i):
                ai[j] = a[j][i]
        prev = pk
    # Sylvester identity check: rmat[i][j] == sum_{k=0}^{min(i,j)} L[i,k]*L[j,k] / (piv[k-1]*piv[k])
    # Verify ALL diagonal entries (i, i) plus border pairs (0, j) and (i, n-1) exactly!
    denoms = [(1 if k == 0 else piv[k - 1]) * piv[k] for k in range(n)]
    check_pairs = [(i, i) for i in range(n)] + [(0, j) for j in range(1, n)] + [(i, n - 1) for i in range(1, n - 1)]
    for i, j in check_pairs:
        s = Z0
        for k in range(i + 1):
            lik = l_cols[k][i - k]
            ljk = l_cols[k][j - k]
            if lik and ljk:
                s += Frac(lik * ljk, denoms[k])
        must(s == mat[n - 1 - i][n - 1 - j], f"{tag}: Sylvester recon fail at ({i},{j})")


def cert_pd_dispatch(mat, tag):
    if len(mat) <= 24:
        return cert_pd_reverse_udut_reconstruct(mat, tag)
    cert_pd_reverse_bareiss_sylvester(mat, tag)
    return None


# ---------------------------------------------------------------------------
# Sparse Gaussian-rational helpers over Q(i) = (re: Frac, im: Frac)
# ---------------------------------------------------------------------------
def qi_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qi_conj(x):
    return (x[0], -x[1])


# ---------------------------------------------------------------------------
# 16x16 qubit partial transpose & independent frame tensor setup
# ---------------------------------------------------------------------------
def pt16(mat, mask):
    if mask == 0:
        return [row[:] for row in mat]
    out = [[0] * 16 for _ in range(16)]
    # bit 3 = qubit 0, bit 2 = qubit 1, bit 1 = qubit 2, bit 0 = qubit 3
    m_bits = (((mask >> 0) & 1) << 3) | (((mask >> 1) & 1) << 2) | (((mask >> 2) & 1) << 1) | ((mask >> 3) & 1)
    keep = 15 ^ m_bits
    for r in range(16):
        rk = r & keep
        rm = r & m_bits
        mr = mat[r]
        for c in range(16):
            v = mr[c]
            if v:
                nr = rk | (c & m_bits)
                nc = (c & keep) | rm
                out[nr][nc] = v
    return out


def zmat16():
    return [[0] * 16 for _ in range(16)]


def add_scaled_16(dst, src, sc=1):
    for r in range(16):
        dr = dst[r]; sr = src[r]
        for c in range(16):
            v = sr[c]
            if v:
                dr[c] += sc * v


def monoms_of_deg(d):
    res = []
    for a in range(d + 1):
        for b in range(d + 1 - a):
            for c in range(d + 1 - a - b):
                res.append((a, b, c, d - a - b - c))
    return res


def build_independent_setup():
    # Orthogonal complement frame A_k: 4x2 integer matrices with row k == (0,0) and column sums == 0
    frames = (
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    )
    for k in range(4):
        must(frames[k][k] == (0, 0), "frame diag")
        must(sum(frames[k][t][0] for t in range(4)) == 0 and sum(frames[k][t][1] for t in range(4)) == 0, "frame sum")

    # Build 2x2 cross-blocks m2[i,j][k] for each coordinate k in {0,1,2,3}
    m2 = {}
    for i in range(4):
        for j in range(4):
            items = []
            for k in range(4):
                fi, fj = frames[i][k], frames[j][k]
                b = ((fi[0] * fj[0], fi[0] * fj[1]), (fi[1] * fj[0], fi[1] * fj[1]))
                if any((b[0][0], b[0][1], b[1][0], b[1][1])):
                    items.append((k, b))
            m2[(i, j)] = tuple(items)

    def idx_bits(x):
        return ((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1)

    bt = [idx_bits(x) for x in range(16)]

    def make_4tensor(pairs_spec):
        """pairs_spec: tuple of 4 (bra_q, ket_q, i, j) specifying entry prod_t b_t[rb[bra_q]][cb[ket_q]]."""
        acc = {}
        (bq0, kq0, i0, j0), (bq1, kq1, i1, j1), (bq2, kq2, i2, j2), (bq3, kq3, i3, j3) = pairs_spec
        for k0, b0 in m2[(i0, j0)]:
            for k1, b1 in m2[(i1, j1)]:
                for k2, b2 in m2[(i2, j2)]:
                    for k3, b3 in m2[(i3, j3)]:
                        mk = [0, 0, 0, 0]
                        mk[k0] += 1; mk[k1] += 1; mk[k2] += 1; mk[k3] += 1
                        key = tuple(mk)
                        mat = acc.get(key)
                        for r in range(16):
                            rb = bt[r]
                            r0, r1, r2, r3 = rb[bq0], rb[bq1], rb[bq2], rb[bq3]
                            for c in range(16):
                                cb = bt[c]
                                v = b0[r0][cb[kq0]] * b1[r1][cb[kq1]] * b2[r2][cb[kq2]] * b3[r3][cb[kq3]]
                                if v:
                                    if mat is None:
                                        mat = zmat16(); acc[key] = mat
                                    mat[r][c] += v
        return {k: m for k, m in acc.items() if any(any(row) for row in m)}

    g4 = make_4tensor(((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)))
    o4 = {}
    for (i, j), (k, l) in PMATCH:
        # <psi_i|psi_j><psi_j|psi_i> <psi_k|psi_l><psi_l|psi_k>
        part = make_4tensor(((i, j, i, j), (j, i, j, i), (k, l, k, l), (l, k, l, k)))
        for mk, m in part.items():
            add_scaled_16(o4.setdefault(mk, zmat16()), m)
    s4 = {}
    for i, j in EDGES:
        k, l = [q for q in range(4) if q != i and q != j]
        part = make_4tensor(((i, j, i, j), (j, i, j, i), (k, k, k, k), (l, l, l, l)))
        for mk, m in part.items():
            add_scaled_16(s4.setdefault(mk, zmat16()), m)
    c4 = tuple(make_4tensor(((a, b, a, b), (b, c, b, c), (c, d, c, d), (d, a, d, a))) for a, b, c, d in CYCS)
    must(len(g4) == 31, "g4 len")

    def lift1(pd):
        out = {}
        for mk, m in pd.items():
            for t in range(4):
                nk = list(mk); nk[t] += 1
                add_scaled_16(out.setdefault(tuple(nk), zmat16()), m)
        return out

    g5, o5, s5 = lift1(g4), lift1(o4), lift1(s4)
    c5 = tuple(lift1(x) for x in c4)
    must(len(g5) == 52, "g5 len")

    # Build S_4 integer transition matrices T_{pi, k} with P_pi A_k = A_{pi(k)} T_{pi, k}
    # Solving 4x2 linear system over Q and certifying entries are in {-1, 0, 1}!
    def solve_2x2(a00, a01, a10, a11, b0, b1):
        det = a00 * a11 - a01 * a10
        must(det != 0, "sing 2x2")
        x0 = Frac(b0 * a11 - a01 * b1, det)
        x1 = Frac(a00 * b1 - b0 * a10, det)
        must(x0.denominator == 1 and x1.denominator == 1, "non-int trans")
        return int(x0), int(x1)

    def build_u_sparse(pi):
        # Solve A_{pi(k)}[pi(t)] = A_k[t] * S_k => S_k^T m_k[t] S_k = m_{pi(k)}[pi(t)]!
        ss = []
        for k in range(4):
            pk = pi[k]
            t0, t1 = [t for t in range(4) if t != k][:2]
            cols_s = []
            for col in (0, 1):
                c0, c1 = solve_2x2(
                    frames[k][t0][0], frames[k][t0][1],
                    frames[k][t1][0], frames[k][t1][1],
                    frames[pk][pi[t0]][col], frames[pk][pi[t1]][col],
                )
                cols_s.append((c0, c1))
            smat = ((cols_s[0][0], cols_s[1][0]), (cols_s[0][1], cols_s[1][1]))
            # Verify ALL 4 rows exact: A_k[t] * S_k == A_{pi(k)}[pi(t)]
            for t in range(4):
                for col in (0, 1):
                    lhs = frames[k][t][0] * smat[0][col] + frames[k][t][1] * smat[1][col]
                    must(lhs == frames[pk][pi[t]][col], "frame trans mismatch")
            ss.append(smat)
        # Forward operator U_pi: (U_pi M U_pi^T)_{r, c} scatters m_k[t] -> m_{pi(k)}[pi(t)]
        u_rows = [[] for _ in range(16)]
        for r in range(16):
            rb = bt[r]
            for c in range(16):
                cb = bt[c]
                val = 1
                for k in range(4):
                    sv = ss[k][cb[k]][rb[pi[k]]]
                    if sv == 0:
                        val = 0
                        break
                    val *= sv
                if val:
                    u_rows[r].append((c, val))
        return tuple(tuple(row) for row in u_rows)

    def cyc_action(pi):
        cyc_sets = [frozenset(tuple(sorted(e)) for e in ((a, b), (b, c), (c, d), (d, a))) for a, b, c, d in CYCS]
        out = []
        for a, b, c, d in CYCS:
            pa, pb, pc, pd = pi[a], pi[b], pi[c], pi[d]
            es = frozenset(tuple(sorted(e)) for e in ((pa, pb), (pb, pc), (pc, pd), (pd, pa)))
            out.append(cyc_sets.index(es))
        return tuple(out)

    # Check direction: for scalar monomial scattering, if input tensor has M at mk,
    # output tensor gets U_pi M U_pi^T at scatter_mon(mk, pi) where out[pi[t]] = mk[t]!
    def scatter_mon(mk, pi):
        nm = [0, 0, 0, 0]
        for t in range(4):
            nm[pi[t]] = mk[t]
        return tuple(nm)

    def fwd_conj(u_rows, mat):
        # Returns U M U^T directly (distinct from U^T M U pull used in primary verifier!)
        tmp = [[0] * 16 for _ in range(16)]
        for r in range(16):
            ur = u_rows[r]
            tr = tmp[r]
            for k, uk in ur:
                mk = mat[k]
                for c in range(16):
                    mv = mk[c]
                    if mv:
                        tr[c] += uk * mv
        out = zmat16()
        for r in range(16):
            tr = tmp[r]; orow = out[r]
            for c in range(16):
                s = 0
                for k, uk in u_rows[c]:
                    tv = tr[k]
                    if tv:
                        s += tv * uk
                orow[c] = s
        return out

    # Compute exact oriented cycle sign/conjugation under pi: C_r(pi(z), pi(w)) = C_{r'}(z, w) or C_{r'}(z, w)^T
    s4_elems = []
    d4_elems = []
    for pi in itertools.permutations(range(4)):
        ur = build_u_sparse(pi)
        ca = cyc_action(pi)
        # Verify forward-scatter invariance of g4 directly!
        for mk, m in g4.items():
            sm = scatter_mon(mk, pi)
            must(fwd_conj(ur, m) == g4[sm], f"g4 S4 inv fail pi={pi}")
        # Determine exact directed conjugation (C_{ca[r]} vs C_{ca[r]}^T)
        c_trans = []
        mk0 = next(iter(c4[0].keys()))
        for r in range(3):
            mk_r = next(iter(c4[r].keys()))
            fm = fwd_conj(ur, c4[r][mk_r])
            tgt = c4[ca[r]][scatter_mon(mk_r, pi)]
            if fm == tgt:
                c_trans.append(False)
            else:
                tgt_t = [[tgt[j][i] for j in range(16)] for i in range(16)]
                must(fm == tgt_t, f"c4 S4 inv fail pi={pi} r={r}")
                c_trans.append(True)
        entry = (pi, ur, ca, tuple(c_trans))
        s4_elems.append(entry)
        if ca[0] == 0:
            d4_elems.append(entry)
    must(len(s4_elems) == 24 and len(d4_elems) == 8, "group orders")

    # Canonical D_4 family orbits matching pinned deg-4 & deg-5 certs
    def d4_orbit_min(m):
        return min(scatter_mon(m, e[0]) for e in d4_elems)

    def build_d4_fams(deg, slots_set):
        fams = {}
        # d_v = 1 (deg(g) = deg - 2)
        g_seen = sorted({d4_orbit_min(m) for m in monoms_of_deg(deg - 2)})
        v1 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        for g in g_seen:
            vs = tuple(v for v in v1 if tuple(g[t] + 2 * v[t] for t in range(4)) in slots_set)
            if len(vs) >= 2:
                fams["g" + "".join(str(x) for x in g)] = (g, vs)
        # d_v = 0 (deg(g) = deg)
        m_seen = sorted({d4_orbit_min(m) for m in monoms_of_deg(deg) if m in slots_set})
        for g in m_seen:
            fams["m" + "".join(str(x) for x in g)] = (g, ((0, 0, 0, 0),))
        return fams

    d4_f4 = build_d4_fams(4, set(g4.keys()))
    d4_f5 = build_d4_fams(5, set(g5.keys()))
    must(len(d4_f4) == 10 and len(d4_f5) == 13, f"d4 fam counts {len(d4_f4)}, {len(d4_f5)}")

    return {
        "frames": frames,
        "g4": g4, "o4": o4, "s4": s4, "c4": c4,
        "g5": g5, "o5": o5, "s5": s5, "c5": c5,
        "s4_elems": s4_elems, "d4_elems": d4_elems,
        "scatter_mon": scatter_mon, "fwd_conj": fwd_conj,
        "d4_f4": d4_f4, "d4_f5": d4_f5,
    }


# ---------------------------------------------------------------------------
# Sparse correction & slot-basis parsers (strict type/range/reduction)
# ---------------------------------------------------------------------------
def parse_corr_strict(raw, dim, tag, is_str):
    lst = as_list(raw, tag)
    seen = set()
    out = []
    for idx, row in enumerate(lst):
        r = as_list(row, f"{tag}[{idx}]", 4)
        i = as_int(r[0], f"{tag}[{idx}].i")
        j = as_int(r[1], f"{tag}[{idx}].j")
        must(0 <= i <= j < dim, f"{tag}[{idx}]: OOB ({i},{j}) dim={dim}")
        must((i, j) not in seen, f"{tag}[{idx}]: dup ({i},{j})")
        seen.add((i, j))
        num = as_canon_int_str(r[2], f"{tag}[{idx}].n") if is_str else as_int(r[2], f"{tag}[{idx}].n")
        den = as_canon_int_str(r[3], f"{tag}[{idx}].d") if is_str else as_int(r[3], f"{tag}[{idx}].d")
        must(den >= 2 and num != 0 and math.gcd(abs(num), den) == 1, f"{tag}[{idx}]: bad frac {num}/{den}")
        must(2 * abs(num) <= den, f"{tag}[{idx}]: |corr| > 1/2")
        out.append((i, j, num, den))
    return out


def parse_slots_strict(raw, exp_mons, tag, key_name, as_dict, transpose_cols):
    slots = {}
    if as_dict:
        must(type(raw) is dict and len(raw) == len(exp_mons), f"{tag}: dict len")
        pairs = list(raw.items())
    else:
        lst = as_list(raw, tag, len(exp_mons))
        pairs = [(str(i), it) for i, it in enumerate(lst)]
    for kstr, item in pairs:
        exact_keys(item, ("monom", key_name), f"{tag}[{kstr}]")
        mt = tuple(as_int(x, f"{tag}.m") for x in as_list(item["monom"], f"{tag}.m", 4))
        must(all(x >= 0 for x in mt) and mt not in slots, f"{tag}: bad/dup monom")
        if as_dict:
            must(kstr == ",".join(str(x) for x in mt), f"{tag}: key!=monom")
        rb = as_list(item[key_name], f"{tag}.{key_name}")
        if transpose_cols:
            nc = len(rb)
            must(nc >= 1, f"{tag}: empty cols")
            cols = [[as_int(x, f"{tag}.v") for x in as_list(col, f"{tag}.c", 16)] for col in rb]
            bm = [[cols[c][r] for c in range(nc)] for r in range(16)]
        else:
            must(len(rb) == 16, f"{tag}: rows!=16")
            nc = len(as_list(rb[0], f"{tag}.r0"))
            must(nc >= 1, f"{tag}: empty basis")
            bm = [[as_int(x, f"{tag}.v") for x in as_list(row, f"{tag}.r", nc)] for row in rb]
        slots[mt] = bm
    must(set(slots.keys()) == set(exp_mons), f"{tag}: monom set mismatch")
    return slots


def lift_block_to_16(acc_d, acc_q, blist, vms, gm, pmask, ws, dh):
    offs = [0]
    for bm in blist:
        offs.append(offs[-1] + len(bm[0]))
    bnz = [[[(c, bm[r][c]) for c in range(len(bm[0])) if bm[r][c]] for r in range(16)] for bm in blist]
    nv = len(vms)
    for a in range(nv):
        oa = offs[a]; ra = len(blist[a][0]); an = bnz[a]
        for b in range(nv):
            ob = offs[b]; rb = len(blist[b][0]); bn = bnz[b]
            mk = (gm[0] + vms[a][0] + vms[b][0], gm[1] + vms[a][1] + vms[b][1],
                  gm[2] + vms[a][2] + vms[b][2], gm[3] + vms[a][3] + vms[b][3])
            zd = [[ws[oa + i][ob + j] + ws[dh + oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
            zq = [[ws[oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
            md = zmat16(); mq = zmat16()
            for r in range(16):
                ar = an[r]
                if not ar:
                    continue
                td = [sum(va * zd[ia][j] for ia, va in ar) for j in range(rb)]
                tq = [sum(va * zq[ia][j] for ia, va in ar) for j in range(rb)]
                mdr = md[r]; mqr = mq[r]
                for c in range(16):
                    bc = bn[c]
                    if bc:
                        mdr[c] = sum(td[jb] * vb for jb, vb in bc)
                        mqr[c] = sum(tq[jb] * vb for jb, vb in bc)
            add_scaled_16(acc_d.setdefault(mk, zmat16()), pt16(md, pmask))
            add_scaled_16(acc_q.setdefault(mk, zmat16()), pt16(mq, pmask))


def forward_scatter_avg(raw_d, raw_q, active_rs, grp_elems, setup):
    """Forward-scatter U_pi M U_pi^T onto pi(mk) — algorithmically distinct from pull!"""
    sc_m = setup["scatter_mon"]
    fconj = setup["fwd_conj"]
    avg_d = {}
    avg_q = {r: {} for r in active_rs}
    for pi, ur, ca, ctr in grp_elems:
        for mk, mat in raw_d.items():
            add_scaled_16(avg_d.setdefault(sc_m(mk, pi), zmat16()), fconj(ur, mat))
        for r in active_rs:
            nr = ca[r]
            must(nr in avg_q, "group did not preserve active cycles")
            do_t = ctr[r]
            dst_r = avg_q[nr]
            for mk, mat in raw_q[r].items():
                fm = fconj(ur, mat)
                if do_t:
                    fm = [[fm[j][i] for j in range(16)] for i in range(16)]
                add_scaled_16(dst_r.setdefault(sc_m(mk, pi), zmat16()), fm)
    return avg_d, avg_q


# ---------------------------------------------------------------------------
# Certificate verifiers (all 5 schemas)
# ---------------------------------------------------------------------------
def check_a1_cert(obj):
    exact_keys(obj, ("schema", "name", "rhs_num", "rhs_den", "scale_D", "use_dnn", "n_orb_nonneg", "blocks"), "a1")
    must(as_str(obj["schema"], "a1.s") == "pc1816_allcd_cs81_exact_sos_v1", "a1 schema")
    must(as_str(obj["name"], "a1.n") == "2sp2_plus_sr2_le_4", "a1 name")
    must(as_int(obj["rhs_num"], "a1.rn") == 4 and as_int(obj["rhs_den"], "a1.rd") == 1, "a1 rhs")
    sd = as_int(obj["scale_D"], "a1.D")
    must(sd == PIN_A1[3], "a1 scale_D")
    must(obj["use_dnn"] is False, "a1 use_dnn")
    no = as_list(obj["n_orb_nonneg"], "a1.no", 15)
    must(all(as_int(x, "a1.noi") == 0 for x in no), "a1 n_orb_nonneg")

    labs = list(itertools.product(*([k for k in range(4) if k != i] for i in range(4))))
    l2i = {l: i for i, l in enumerate(labs)}
    by_par = {}
    for i, l in enumerate(labs):
        by_par.setdefault(tuple(l.count(k) % 2 for k in range(4)), []).append(i)
    blks = obj["blocks"]
    must(type(blks) is dict and len(blks) == 2, "a1 blocks")
    y_raw = [[0] * 81 for _ in range(81)]
    for bk, bv in blks.items():
        must(type(bk) is str and len(bk) == 4 and set(bk) <= {"0", "1"}, "a1 bk")
        pe = tuple(int(c) for c in bk)
        must(pe in by_par, "a1 pe")
        exact_keys(bv, ("parity", "dim", "rank", "K_int", "W_upper_int"), f"a1[{bk}]")
        must(tuple(as_int(x, "a1.p") for x in as_list(bv["parity"], "a1.p", 4)) == pe, "a1 par")
        idxs = by_par[pe]
        dim = as_int(bv["dim"], "a1.dim"); must(dim == len(idxs), "a1 dim")
        rk = as_int(bv["rank"], "a1.rk"); must(1 <= rk <= dim, "a1 rk")
        km = [[as_int(x, "a1.K") for x in as_list(r, "a1.Kr", rk)] for r in as_list(bv["K_int"], "a1.K", dim)]
        wu = as_list(bv["W_upper_int"], "a1.W", rk * (rk + 1) // 2)
        wm = [[0] * rk for _ in range(rk)]
        p = 0
        for i in range(rk):
            for j in range(i, rk):
                v = as_int(wu[p], "a1.Wv"); p += 1
                wm[i][j] = wm[j][i] = v
        cert_pd_reverse_udut_reconstruct(wm, f"a1[{bk}]")
        kw = [[sum(km[i][t] * wm[t][j] for t in range(rk)) for j in range(rk)] for i in range(dim)]
        for i in range(dim):
            for j in range(dim):
                y_raw[idxs[i]][idxs[j]] += sum(kw[i][t] * km[j][t] for t in range(rk))
    # Forward-scatter S_4 average on 81x81
    y_avg = [[0] * 81 for _ in range(81)]
    for pi in itertools.permutations(range(4)):
        pm = [0] * 81
        for i, l in enumerate(labs):
            nl = [0] * 4
            for q in range(4):
                nl[pi[q]] = pi[l[q]]
            pm[i] = l2i[tuple(nl)]
        for i in range(81):
            yi = y_raw[i]; di = y_avg[pm[i]]
            for j in range(81):
                v = yi[j]
                if v:
                    di[pm[j]] += v
    # Direct exact polynomial equality in Z[s_{0,1},...,s_{3,2}]: v(s)^T y_avg v(s) == 24*sd*(4*prod n_q - 2*O_d(s) - S_{r2}(s))
    # Monomial key: tuple of 4 sorted pairs (min(li[q], lj[q]), max(li[q], lj[q]))
    poly_y = {}
    for i in range(81):
        li = labs[i]
        for j in range(81):
            lj = labs[j]
            must(y_avg[i][j] == y_avg[j][i], f"a1 asym ({i},{j})")
            mk = tuple((li[q], lj[q]) if li[q] <= lj[q] else (lj[q], li[q]) for q in range(4))
            poly_y[mk] = poly_y.get(mk, 0) + y_avg[i][j]
    poly_t = {}
    for i in range(81):
        li = labs[i]
        mk_d = tuple((li[q], li[q]) for q in range(4))
        poly_t[mk_d] = poly_t.get(mk_d, 0) + 4
        for j in range(81):
            lj = labs[j]
            mk = tuple((li[q], lj[q]) if li[q] <= lj[q] else (lj[q], li[q]) for q in range(4))
            c_sub = 0
            for (a, b), (c, d) in PMATCH:
                if li[a] == li[b] and lj[a] == lj[b] and li[c] == li[d] and lj[c] == lj[d]:
                    c_sub += 2
            for a, b in EDGES:
                c, d = [q for q in range(4) if q != a and q != b]
                if li[a] == li[b] and lj[a] == lj[b] and li[c] == lj[c] and li[d] == lj[d]:
                    c_sub += 1
            if c_sub:
                poly_t[mk] = poly_t.get(mk, 0) - c_sub
    all_mks = set(poly_y.keys()) | set(poly_t.keys())
    for mk in all_mks:
        must(poly_y.get(mk, 0) == 24 * sd * poly_t.get(mk, 0), f"a1 Z[s] poly mismatch at {mk}")
    must(len(all_mks) == 1296, f"a1 monomial count {len(all_mks)}")
    return 6561


def check_r6_cert(obj, setup):
    exact_keys(obj, ("schema", "degree", "s4_group_order", "bound_num", "bound_den", "scale_D", "slot_bases", "blocks"), "r6")
    must(as_str(obj["schema"], "r6.s") == "pc1816_c2_exact_t1_deg5_s4_v1", "r6 schema")
    must(as_int(obj["degree"], "r6.d") == 5 and as_int(obj["s4_group_order"], "r6.g") == 24, "r6 meta")
    must(as_int(obj["bound_num"], "r6.bn") == 1 and as_int(obj["bound_den"], "r6.bd") == 1, "r6 bound")
    sd = as_int(obj["scale_D"], "r6.D"); must(sd == PIN_R6[3], "r6 scale_D")
    slots = parse_slots_strict(obj["slot_bases"], sorted(setup["g5"].keys()), "r6.sb", "cols", True, True)
    bdict = obj["blocks"]
    must(type(bdict) is dict and len(bdict) == 40, "r6 n_blocks")
    parsed = []; lcm_d = 1
    for tag, b in bdict.items():
        bctx = f"r6[{tag}]"
        exact_keys(b, ("tag", "family", "g_monom", "vec_monoms", "r_idx", "mask", "K_rows", "rank", "K_int", "W_upper_int", "W_corr_frac"), bctx)
        must(as_str(b["tag"], "tag") == tag, "r6 tag")
        fn = as_str(b["family"], "fn"); must(fn in FAMS_R6, "r6 fam")
        gm = tuple(as_int(x, "gm") for x in as_list(b["g_monom"], "gm", 4))
        vms = tuple(tuple(as_int(x, "vm") for x in as_list(v, "vm", 4)) for v in as_list(b["vec_monoms"], "vms"))
        must((gm, vms) == FAMS_R6[fn], "r6 fam spec")
        ri = as_int(b["r_idx"], "r"); must(ri in (0, 1, 2), "r6 r")
        pm = as_int(b["mask"], "m"); must(pm in ALLOWED_MASKS, "r6 mask")
        must(tag == f"{fn}_r{ri}_m{pm}", "r6 key format")
        blist = [slots[tuple(gm[t] + 2 * v[t] for t in range(4))] for v in vms]
        dh = sum(len(bm[0]) for bm in blist)
        must(as_int(b["K_rows"], "kr") == 2 * dh, "r6 K_rows")
        rk = as_int(b["rank"], "rk"); must(1 <= rk <= 2 * dh, "r6 rk")
        km = [[as_int(x, "K") for x in as_list(r, "Kr", rk)] for r in as_list(b["K_int"], "K", 2 * dh)]
        wu = as_list(b["W_upper_int"], "W", rk * (rk + 1) // 2)
        wi = [[0] * rk for _ in range(rk)]
        p = 0
        for i in range(rk):
            for j in range(i, rk):
                v = as_int(wu[p], "Wv"); p += 1
                wi[i][j] = wi[j][i] = v
        corr = parse_corr_strict(b["W_corr_frac"], rk, f"{bctx}.c", False)
        ra = [Z0] * rk
        for i, j, num, den in corr:
            lcm_d = lcm2(lcm_d, den)
            af = Frac(abs(num), den); ra[i] += af
            if i != j:
                ra[j] += af
        ms = [r[:] for r in wi]
        for i in range(rk):
            if ra[i] > 0:
                ms[i][i] -= (ra[i].numerator + ra[i].denominator - 1) // ra[i].denominator
        cert_pd_dispatch(ms, bctx)
        parsed.append((blist, vms, gm, ri, pm, km, wi, corr, dh, rk))
    raw_d = {}; raw_q = {0: {}, 1: {}, 2: {}}
    for blist, vms, gm, ri, pm, km, wi, corr, dh, rk in parsed:
        ws = [[wi[i][j] * lcm_d for j in range(rk)] for i in range(rk)]
        for i, j, num, den in corr:
            av = num * (lcm_d // den); ws[i][j] += av
            if i != j:
                ws[j][i] += av
        knz = [[(c, km[i][c]) for c in range(rk) if km[i][c]] for i in range(2 * dh)]
        kw = [[sum(vk * ws[tk][j] for tk, vk in knz[i]) for j in range(rk)] for i in range(2 * dh)]
        zm = [[sum(kw[i][tk] * vk for tk, vk in knz[j]) for j in range(2 * dh)] for i in range(2 * dh)]
        lift_block_to_16(raw_d, raw_q[ri], blist, vms, gm, pm, zm, dh)
    avg_d, avg_q = forward_scatter_avg(raw_d, raw_q, (0, 1, 2), setup["s4_elems"], setup)
    z0 = zmat16(); sc = 24 * sd * lcm_d; qsc = -12 * sd * lcm_d
    eqs = 0
    for mk in monoms_of_deg(5):
        gd = setup["g5"].get(mk, z0); od = setup["o5"].get(mk, z0); ad = avg_d.get(mk, z0)
        for r in range(16):
            for c in range(16):
                must(ad[r][c] == sc * (gd[r][c] - od[r][c]), f"r6 D eq {mk}")
        eqs += 256
        for ri in (0, 1, 2):
            cr = setup["c5"][ri].get(mk, z0); aq = avg_q[ri].get(mk, z0)
            for r in range(16):
                for c in range(16):
                    must(aq[r][c] == qsc * cr[r][c], f"r6 Q{ri} eq {mk}")
            eqs += 256
    must(eqs == 57344, "r6 eqs")
    return eqs


def check_pf_cert(obj, spec, setup):
    kind = spec["kind"]; deg = spec["deg"]; ctx = spec["name"]
    is_d4 = spec["grp"] == "D4_fix_c0"
    grp_elems = setup["d4_elems"] if is_d4 else setup["s4_elems"]
    gord = 8 if is_d4 else 24
    ars = spec["ars"]
    gd, od, sd_t, cd = (setup["g4"], setup["o4"], setup["s4"], setup["c4"]) if deg == 4 else (setup["g5"], setup["o5"], setup["s5"], setup["c5"])

    if kind == "w1_d4":
        exact_keys(obj, ("schema", "name", "coeffs", "rhs_num", "rhs_den", "scale_D", "slot_bases", "blocks"), ctx)
        must(as_str(obj["schema"], ctx) == "pc1816_c3_d4_pf_s4_v1", f"{ctx} schema")
        must(as_str(obj["name"], ctx) == spec["cert_name"], f"{ctx} name")
        cdi = obj["coeffs"]; exact_keys(cdi, ("c_sp", "c_sab", "c_sr"), f"{ctx}.c")
        must((as_int(cdi["c_sp"], ctx), as_int(cdi["c_sab"], ctx), as_int(cdi["c_sr"], ctx)) == (spec["csp"], spec["cc"], spec["csr"]), f"{ctx} coeffs")
        fams = FAMS_W1_D4; is_str = False; wk, ck, pmk = "W_upper_int", "W_corr_sparse", "ppt_mask"
        nblk = spec["nb"]; meta_nc = None
    elif kind == "d4_asym":
        exact_keys(obj, ("schema", "name", "degree", "group", "group_order", "cycle_mode", "active_cycles",
                         "c_sp", "c_cyc", "c_sr", "rhs_num", "rhs_den", "scale_D", "n_blocks", "n_corr",
                         "lcm_bits", "max_shift", "min_ldlt_pivot", "slot_bases", "blocks"), ctx)
        must(as_str(obj["schema"], ctx) == "pc1816_c3_d4_pf_d4sym_v1", f"{ctx} schema")
        must(as_str(obj["name"], ctx) == ctx and as_int(obj["degree"], ctx) == 4, f"{ctx} hdr")
        must(as_str(obj["group"], ctx) == "D4_fix_c0" and as_int(obj["group_order"], ctx) == 8, f"{ctx} grp")
        must(as_str(obj["cycle_mode"], ctx) == spec["cm"], f"{ctx} cm")
        must(tuple(as_int(x, ctx) for x in as_list(obj["active_cycles"], ctx, len(ars))) == ars, f"{ctx} ac")
        must((as_int(obj["c_sp"], ctx), as_int(obj["c_cyc"], ctx), as_int(obj["c_sr"], ctx)) == (spec["csp"], spec["cc"], spec["csr"]), f"{ctx} coeffs")
        as_finite_real(obj["min_ldlt_pivot"], ctx)
        fams = setup["d4_f4"]; is_str = True; wk, ck, pmk = "W_triu", "W_corr", "pt_mask"
        nblk = as_int(obj["n_blocks"], ctx); meta_nc = as_int(obj["n_corr"], ctx)
    elif kind == "d5_asym":
        exact_keys(obj, ("schema", "name", "degree", "group", "group_order", "cycle_mode", "active_cycles",
                         "c_sp", "c_cyc", "c_sr", "rhs_num", "rhs_den", "scale_D", "n_families", "n_blocks",
                         "n_corr", "lcm_bits", "max_shift", "min_shifted_eig_float", "slot_bases", "blocks"), ctx)
        must(as_str(obj["schema"], ctx) == "pc1816_c3_d5_pf_d4sym_v1", f"{ctx} schema")
        must(as_str(obj["name"], ctx) == ctx and as_int(obj["degree"], ctx) == 5, f"{ctx} hdr")
        must(as_str(obj["group"], ctx) == "D4_fix_c0" and as_int(obj["group_order"], ctx) == 8, f"{ctx} grp")
        must(as_str(obj["cycle_mode"], ctx) == spec["cm"], f"{ctx} cm")
        must(tuple(as_int(x, ctx) for x in as_list(obj["active_cycles"], ctx, len(ars))) == ars, f"{ctx} ac")
        must((as_int(obj["c_sp"], ctx), as_int(obj["c_cyc"], ctx), as_int(obj["c_sr"], ctx)) == (spec["csp"], spec["cc"], spec["csr"]), f"{ctx} coeffs")
        must(as_int(obj["n_families"], ctx) == spec["nf"], f"{ctx} nf")
        as_finite_real(obj["min_shifted_eig_float"], ctx)
        fams = setup["d4_f5"]; is_str = True; wk, ck, pmk = "W_triu", "W_corr", "pt_mask"
        nblk = as_int(obj["n_blocks"], ctx); meta_nc = as_int(obj["n_corr"], ctx)
    else:
        must(kind == "d5_s4", "bad kind")
        exact_keys(obj, ("schema", "name", "degree", "group", "group_order", "c_sp", "c_sab", "c_sr",
                         "rhs_num", "rhs_den", "scale_D", "n_families", "n_blocks", "n_corr",
                         "lcm_bits", "max_shift", "min_ldlt_pivot", "slot_bases", "blocks"), ctx)
        must(as_str(obj["schema"], ctx) == "pc1816_c3_d5_pf_s4_v1", f"{ctx} schema")
        must(as_str(obj["name"], ctx) == ctx and as_int(obj["degree"], ctx) == 5, f"{ctx} hdr")
        must(as_str(obj["group"], ctx) == "S4" and as_int(obj["group_order"], ctx) == 24, f"{ctx} grp")
        must((as_int(obj["c_sp"], ctx), as_int(obj["c_sab"], ctx), as_int(obj["c_sr"], ctx)) == (spec["csp"], spec["cc"], spec["csr"]), f"{ctx} coeffs")
        must(as_int(obj["n_families"], ctx) == spec["nf"], f"{ctx} nf")
        as_finite_real(obj["min_ldlt_pivot"], ctx)
        fams = FAMS_S4_D5; is_str = True; wk, ck, pmk = "W_triu", "W_corr", "pt_mask"
        nblk = as_int(obj["n_blocks"], ctx); meta_nc = as_int(obj["n_corr"], ctx)

    rn = as_int(obj["rhs_num"], ctx); rd = as_int(obj["rhs_den"], ctx)
    must(rn == spec["rn"] and rd == spec["rd"] and rd > 0, f"{ctx} rhs")
    sd = as_int(obj["scale_D"], ctx)
    must(sd == spec["sd"] and sd > 0 and sd % rd == 0, f"{ctx} scale_D")
    must(nblk == spec["nb"], f"{ctx} n_blocks")

    slots = parse_slots_strict(obj["slot_bases"], sorted(gd.keys()), f"{ctx}.sb", "basis", kind == "w1_d4", False)
    if kind == "w1_d4":
        bd = obj["blocks"]; must(type(bd) is dict and len(bd) == nblk, f"{ctx} blocks dict")
        biter = list(bd.items())
    else:
        biter = [(str(i), b) for i, b in enumerate(as_list(obj["blocks"], f"{ctx}.b", nblk))]

    parsed = []; lcm_d = 1; tot_c = 0; max_sh = 0; udut_cnt = 0
    for btag, b in biter:
        bctx = f"{ctx}[{btag}]"
        exact_keys(b, ("family", "g_monom", "v_monoms", "r_idx", pmk, "dim", wk, ck), bctx)
        fn = as_str(b["family"], bctx); must(fn in fams, f"{bctx} fam")
        gm = tuple(as_int(x, bctx) for x in as_list(b["g_monom"], bctx, 4))
        vms = tuple(tuple(as_int(x, bctx) for x in as_list(v, bctx, 4)) for v in as_list(b["v_monoms"], bctx))
        must((gm, vms) == fams[fn], f"{bctx} fam def")
        ri = as_int(b["r_idx"], bctx); must(ri in ars, f"{bctx} r_idx")
        pm = as_int(b[pmk], bctx); must(pm in ALLOWED_MASKS, f"{bctx} pm")
        if kind == "w1_d4":
            must(btag == f"{fn}_r{ri}_m{pm}", f"{bctx} key tag")
        blist = [slots[tuple(gm[t] + 2 * v[t] for t in range(4))] for v in vms]
        dh = sum(len(bm[0]) for bm in blist)
        dim = as_int(b["dim"], bctx); must(dim == 2 * dh and dim > 0, f"{bctx} dim")
        wu = as_list(b[wk], bctx, dim * (dim + 1) // 2)
        wi = [[0] * dim for _ in range(dim)]
        p = 0
        for i in range(dim):
            for j in range(i, dim):
                v = as_int(wu[p], bctx); p += 1
                wi[i][j] = wi[j][i] = v
        corr = parse_corr_strict(b[ck], dim, f"{bctx}.c", is_str)
        tot_c += len(corr)
        ra = [Z0] * dim
        for i, j, num, den in corr:
            lcm_d = lcm2(lcm_d, den)
            af = Frac(abs(num), den); ra[i] += af
            if i != j:
                ra[j] += af
        ms = [r[:] for r in wi]
        for i in range(dim):
            if ra[i] > 0:
                sh = (ra[i].numerator + ra[i].denominator - 1) // ra[i].denominator
                if sh > max_sh:
                    max_sh = sh
                ms[i][i] -= sh
        mp = cert_pd_dispatch(ms, bctx)
        if mp is not None:
            udut_cnt += 1
        parsed.append((blist, vms, gm, ri, pm, wi, corr, dh, dim))

    if kind != "w1_d4":
        must(tot_c == meta_nc, f"{ctx} n_corr")
        must(lcm_d.bit_length() == as_int(obj["lcm_bits"], ctx), f"{ctx} lcm_bits")
        must(max_sh == as_int(obj["max_shift"], ctx), f"{ctx} max_shift")

    raw_d = {}; raw_q = {r: {} for r in ars}
    for blist, vms, gm, ri, pm, wi, corr, dh, dim in parsed:
        ws = [[wi[i][j] * lcm_d for j in range(dim)] for i in range(dim)]
        for i, j, num, den in corr:
            av = num * (lcm_d // den); ws[i][j] += av
            if i != j:
                ws[j][i] += av
        lift_block_to_16(raw_d, raw_q[ri], blist, vms, gm, pm, ws, dh)

    avg_d, avg_q = forward_scatter_avg(raw_d, raw_q, ars, grp_elems, setup)
    z0 = zmat16()
    g_sc = gord * (sd // rd) * rn * lcm_d
    o_sc = gord * sd * spec["csp"] * lcm_d
    s_sc = gord * sd * spec["csr"] * lcm_d
    c_sc = -(gord // 2) * sd * spec["cc"] * lcm_d
    eqs = 0
    for mk in monoms_of_deg(deg):
        gm16 = gd.get(mk, z0); om16 = od.get(mk, z0); sm16 = sd_t.get(mk, z0); ad16 = avg_d.get(mk, z0)
        for r in range(16):
            for c in range(16):
                must(ad16[r][c] == g_sc * gm16[r][c] - o_sc * om16[r][c] - s_sc * sm16[r][c], f"{ctx} D {mk}")
        eqs += 256
        for ri in ars:
            cm16 = cd[ri].get(mk, z0); aq16 = avg_q[ri].get(mk, z0)
            for r in range(16):
                for c in range(16):
                    must(aq16[r][c] == c_sc * cm16[r][c], f"{ctx} Q{ri} {mk}")
            eqs += 256
    return eqs, udut_cnt, parsed


def check_qi_block_identity(parsed, spec, setup, w_pt, zk_pt, phi_map, tag):
    """Exact Q(i) identity check: LHS(w,z,phi) == (1/|G|D) sum_{pi, blk} [u; e^{-i phi} u]^H W [u; e^{-i phi} u]
    AND verify EVERY SINGLE averaged block quadratic form is strictly >= 0 over Q!"""
    gord = 8 if spec["grp"] == "D4_fix_c0" else 24
    grp_elems = setup["d4_elems"] if spec["grp"] == "D4_fix_c0" else setup["s4_elems"]
    sd = spec["sd"]; rhs = Frac(spec["rn"], spec["rd"])
    # Tensor product state psi in Q(i)^16
    psi = [(Z1, Z0)]
    for q in range(4):
        psi = [qi_mul(p, z) for p in psi for z in zk_pt[q]]

    def eval_poly_mat(pm):
        acc = (Z0, Z0)
        for mk, mat in pm.items():
            cw = Frac((w_pt[0] ** mk[0]) * (w_pt[1] ** mk[1]) * (w_pt[2] ** mk[2]) * (w_pt[3] ** mk[3]))
            s_re = Z0; s_im = Z0
            for r in range(16):
                prc = qi_conj(psi[r]); mr = mat[r]
                for c in range(16):
                    mv = mr[c]
                    if mv:
                        pr = qi_mul(prc, psi[c])
                        s_re += mv * pr[0]; s_im += mv * pr[1]
            acc = (acc[0] + cw * s_re, acc[1] + cw * s_im)
        return acc

    vg = eval_poly_mat(setup["g4"]); vo = eval_poly_mat(setup["o4"]); vs = eval_poly_mat(setup["s4"])
    must(vg[1] == 0 and vo[1] == 0 and vs[1] == 0 and vg[0] > 0, f"{tag}: non-real diag")
    lhs = rhs * vg[0] - spec["csp"] * vo[0] - spec["csr"] * vs[0]
    for ri in spec["ars"]:
        vc = eval_poly_mat(setup["c4"][ri])
        ph = phi_map[ri]
        # Verify unit Gaussian rational |ph|^2 == 1
        must(ph[0] * ph[0] + ph[1] * ph[1] == Z1, f"{tag}: non-unit phase")
        # 2 Re(ph * vc) -> note H = D + e^{i phi} Q + e^{-i phi} Q^T, Q = -(c_cyc/2) C_r
        # so <psi| e^{i phi} Q + e^{-i phi} Q^T |psi> = -c_cyc Re(e^{i phi} <psi|C_r|psi>)
        lhs -= spec["cc"] * (ph[0] * vc[0] - ph[1] * vc[1])

    # Evaluate RHS block-by-block directly on transformed separable state (U_pi^T psi, pi^{-1}(w))!
    # Under forward scatter U_pi M U_pi^T at pi(mk), <psi| U_pi M^{T_S} U_pi^T |psi> = <phi_S| M |phi_S>
    # where phi_S conjugates qubits in S of (U_pi^T psi)!
    rhs_acc = Z0
    for pi, ur, ca, ctr in grp_elems:
        # u_psi = U_pi^T psi
        u_psi = [(Z0, Z0)] * 16
        for r in range(16):
            pr = psi[r]
            for c, val in ur[r]:
                u_psi[c] = (u_psi[c][0] + val * pr[0], u_psi[c][1] + val * pr[1])
        # w_back[t] = w_pt[pi[t]] (since sum_t mk[t] log w[pi[t]] == sum_s (scatter mk)[s] log w[s])
        wb = tuple(w_pt[pi[t]] for t in range(4))
        # Precompute qubit-conjugated u_psi for each mask!
        # Since U_pi^T psi is STILL a product state (U_pi is local+perm!), <x| M^{T_S} |x> == <x_S| M |x_S>
        # where x_S replaces z_q -> conj(z_q) for q in S!
        # Let's build x_S via explicit 16x16 rank-1 matrix rho^{T_S} = |x_S><x_S| verified exact!
        rho = [[qi_mul(u_psi[r], qi_conj(u_psi[c])) for c in range(16)] for r in range(16)]
        for blist, vms, gm, ri, pm, wi, corr, dh, dim in parsed:
            wg = Frac((wb[0] ** gm[0]) * (wb[1] ** gm[1]) * (wb[2] ** gm[2]) * (wb[3] ** gm[3]))
            nr = ca[ri]
            ph = qi_conj(phi_map[nr]) if ctr[ri] else phi_map[nr]
            ph_c = qi_conj(ph)
            # Extract vector x_s from rank-1 rho^{T_pm}: pick first nonzero diagonal row r0
            m_bits = (((pm >> 0) & 1) << 3) | (((pm >> 1) & 1) << 2) | (((pm >> 2) & 1) << 1) | ((pm >> 3) & 1)
            keep = 15 ^ m_bits
            r0 = next(r for r in range(16) if rho[r][r][0] != 0)
            norm0 = rho[r0][r0][0]
            # (rho^{T_pm})[r, c] = rho[(r&keep)|(c&m_bits), (c&keep)|(r&m_bits)]
            # For rank-1 separable rho, (rho^{T_pm})[r, c] = col[r] * conj(col[c]) / norm0!
            col0 = [rho[(r & keep) | (r0 & m_bits)][(r0 & keep) | (r & m_bits)] for r in range(16)]
            # Build stacked vector x_vec in Q(i)^{2*dh}: top = B^T conj(col0), bot = e^{i phi} * top
            # Careful: Tr(M rho^{T_pm}) = (1/norm0) sum_{r,c} M_{r,c} col0[c] conj(col0[r]) = (1/norm0) col0^H M col0!
            top = []
            for bm, vm in zip(blist, vms):
                wv = Frac((wb[0] ** vm[0]) * (wb[1] ** vm[1]) * (wb[2] ** vm[2]) * (wb[3] ** vm[3]))
                nc = len(bm[0])
                for col in range(nc):
                    sr = Z0; si = Z0
                    for r in range(16):
                        bv = bm[r][col]
                        if bv:
                            sr += bv * col0[r][0]; si += bv * col0[r][1]
                    top.append((wv * sr, wv * si))
            # [top; ph_c * top]^H W [top; ph_c * top] = top^H (W00 + W11 + ph_c W01 + ph W10) top
            # Wait: M = D + ph Q + ph_c Q^T with Q = W01, so top^H (W00+W11 + ph W01 + ph_c W10) top = [top; ph * top]^H W [top; ph * top]!
            bot = [qi_mul(ph, v) for v in top]
            xvec = top + bot
            q_re = Z0
            for i in range(dim):
                xi = xvec[i]
                if xi[0] == 0 and xi[1] == 0:
                    continue
                q_re += Frac(wi[i][i]) * (xi[0] * xi[0] + xi[1] * xi[1])
                wii = wi[i]
                for j in range(i + 1, dim):
                    wij = wii[j]
                    if wij:
                        xj = xvec[j]
                        q_re += 2 * wij * (xi[0] * xj[0] + xi[1] * xj[1])
            for i, j, num, den in corr:
                cf = Frac(num, den)
                xi, xj = xvec[i], xvec[j]
                if i == j:
                    q_re += cf * (xi[0] * xi[0] + xi[1] * xi[1])
                else:
                    q_re += 2 * cf * (xi[0] * xj[0] + xi[1] * xj[1])
            blk_val = wg * q_re / norm0
            must(blk_val >= 0, f"{tag}: negative block Q(i) quadratic form {blk_val}")
            rhs_acc += blk_val
    rhs_tot = rhs_acc / (gord * sd)
    must(lhs == rhs_tot, f"{tag}: Q(i) identity mismatch lhs={float(lhs):.9f} rhs={float(rhs_tot):.9f}")
    must(lhs > 0, f"{tag}: Q(i) lhs <= 0")
    return float(lhs / vg[0])


def check_be_nogo(obj, setup):
    exact_keys(obj, ("schema", "claim_label", "w_int", "scale_int", "R_triu_136",
                     "exact_traces", "exact_ratios", "min_ldlt_pivot_all16_pt"), "be")
    must(as_str(obj["schema"], "be.s") == "pc1816_ppt_be_nogo_v1", "be schema")
    must(as_str(obj["claim_label"], "be.cl") == "exact", "be label")
    w = [as_int(x, "be.w") for x in as_list(obj["w_int"], "be.w", 4)]
    must(w == [1000, 1000, 1000, 1] and all(x > 0 for x in w), "be w_int")
    sc = as_int(obj["scale_int"], "be.sc"); must(sc == NEW_BE[3], "be scale_int")
    as_finite_real(obj["min_ldlt_pivot_all16_pt"], "be.mp")
    ru = as_list(obj["R_triu_136"], "be.R", 136)
    rmat = zmat16(); p = 0
    for i in range(16):
        for j in range(i, 16):
            v = as_int(ru[p], "be.Rv"); p += 1
            rmat[i][j] = rmat[j][i] = v
    # Check ALL 16 partial transposes with reverse-order exact Fraction U D U^T == M!
    mp_all = None
    for mask in range(16):
        mp = cert_pd_reverse_udut_reconstruct(pt16(rmat, mask), f"be.pt[{mask}]")
        mp_all = mp if mp_all is None or mp < mp_all else mp_all

    def eval_tr(pm):
        tot = 0
        for mk, mat in pm.items():
            cw = (w[0] ** mk[0]) * (w[1] ** mk[1]) * (w[2] ** mk[2]) * (w[3] ** mk[3])
            t = sum(rmat[r][c] * mat[r][c] for r in range(16) for c in range(16))
            tot += cw * t
        return tot

    tg = eval_tr(setup["g4"]); to = eval_tr(setup["o4"]); ts = eval_tr(setup["s4"])
    tc = [eval_tr(setup["c4"][r]) for r in range(3)]
    must(tg > 0, "be tg<=0")
    et = obj["exact_traces"]; exact_keys(et, ("Gten", "Od", "Sr2", "C_r"), "be.et")
    must(as_canon_int_str(et["Gten"], "tg") == tg, "be tg")
    must(as_canon_int_str(et["Od"], "to") == to, "be to")
    must(as_canon_int_str(et["Sr2"], "ts") == ts, "be ts")
    cr_l = [as_canon_int_str(x, "tc") for x in as_list(et["C_r"], "be.cr", 3)]
    must(cr_l == tc, "be C_r")
    sab_t = sum(abs(x) for x in tc)
    r522 = Frac(5 * to + 2 * sab_t + 2 * ts, tg)
    r1767 = Frac(17 * to + 6 * sab_t + 7 * ts, tg)
    rfc2 = Frac(to + sab_t, tg)
    r1144 = Frac(11 * to + 4 * sab_t + 4 * ts, tg)
    r512 = Frac(5 * to + sab_t + 2 * ts, tg)
    ra522 = Frac(5 * to + 2 * (abs(tc[1]) + abs(tc[2])) + 2 * ts, tg)
    ra120 = Frac(to + 2 * abs(tc[0]), tg)
    must(r522 > Frac(902, 100) and r522 > 9, "be 522<=9.02")
    must(r1767 > 31, "be 17_6_7<=31")
    must(rfc2 < 1 and r1144 < 19 and r512 < 9 and ra522 < 9 and ra120 < 1, "be escapes")
    er = obj["exact_ratios"]
    exp_r = {
        "522_gt_9": r522,
        "17_6_7_gt_31": r1767,
        "fc2_le_1": rfc2,
        "11_4_4_lt_19": r1144,
        "512_lt_9": r512,
        "asym522_lt_9": ra522,
        "asym120_lt_1": ra120,
    }
    exact_keys(er, tuple(exp_r.keys()), "be.er")
    for k, fr in exp_r.items():
        ent = as_list(er[k], f"be.er.{k}", 3)
        en = as_canon_int_str(ent[0], f"be.er.{k}.n")
        ed = as_canon_int_str(ent[1], f"be.er.{k}.d")
        must(ed > 0 and en == fr.numerator and ed == fr.denominator, f"be.er.{k}: exact ratio mismatch")
        fv = as_finite_real(ent[2], f"be.er.{k}.f")
        must(abs(fv - float(fr)) < 1e-8, f"be.er.{k}: float preview mismatch")
    return float(r522), float(mp_all)


# ---------------------------------------------------------------------------
# Independent FIFO-BFS 3D water-filling B&B (reverse tie-break, den=16)
# ---------------------------------------------------------------------------
def _max_1d(g, h, w):
    v = g * w + h * w * w
    best = v if v > 0 else Z0
    if h < 0:
        t = -g / (2 * h)
        if 0 < t < w:
            vt = g * t + h * t * t
            if vt > best:
                best = vt
    return best


def _q3_ub(l1, l2, l3, w1, w2, w3, c0, q1, q2, q3, q11, q22, q33, q12, q13, q23):
    f0 = (c0 + q1 * l1 + q2 * l2 + q3 * l3
          + q11 * l1 * l1 + q22 * l2 * l2 + q33 * l3 * l3
          + q12 * l1 * l2 + q13 * l1 * l3 + q23 * l2 * l3)
    g1 = q1 + 2 * q11 * l1 + q12 * l2 + q13 * l3
    g2 = q2 + 2 * q22 * l2 + q12 * l1 + q23 * l3
    g3 = q3 + 2 * q33 * l3 + q13 * l1 + q23 * l2
    res = f0 + _max_1d(g1, q11, w1) + _max_1d(g2, q22, w2) + _max_1d(g3, q33, w3)
    if q12 > 0:
        res += q12 * w1 * w2
    if q13 > 0:
        res += q13 * w1 * w3
    if q23 > 0:
        res += q23 * w2 * w3
    return res


def _snap_pos(val, den=16):
    if val <= 0:
        return Z0
    k = (val.numerator * den + val.denominator // 2) // val.denominator
    return Frac(k, den) if k > 0 else Z0


def _build_lagr_q3_exact(cid, s, csp, csa, csr, c0, csab_o, mu_k, n1, n2, n3, r120):
    """Exact 3-case water-filling sadj(a, s) = max_{sum x_i = s, x_i >= 2 a_i} sum_{i<j} x_i x_j."""
    cc = c0 + csr * s
    q1 = q2 = q3 = Z0
    q11 = q22 = q33 = Frac(csp)
    q12 = q13 = q23 = Frac(csab_o)
    csaf = Frac(csa)
    if cid == 1:
        # s >= 2*a1 + 4*a2 => water level lambda = (s - 2*a1)/4 >= a2 >= a3, x1 = 2*a1, x2 = x3 = (s-2*a1)/2
        # sum_{pairs} x_i x_j = 2*a1*(s-2*a1) + ((s-2*a1)/2)^2 = (s-2*a1)(s+6*a1)/4 = s^2/4 + s*a1 - 3*a1^2
        # Wait: exact Case I is 2*a2 + 2*a3? No: sum x_i = s, x_i >= 2*a_i!
        # Let x_1 = 2*a1, x_2 = x_3 = (s-2*a1)/2 (valid iff (s-2*a1)/2 >= 2*a2, i.e., s >= 2*a1 + 4*a2)!
        cc += csaf * s * s * Frac(1, 4)
        q1 += csaf * s
        q11 -= 3 * csaf
    elif cid == 2:
        # x_1 = 2*a1, x_2 = 2*a2, x_3 = s - 2*a1 - 2*a2 (valid iff 2*a3 <= s - 2*a1 - 2*a2 <= 2*a2, i.e., 2(a1+a2+a3)<=s<=2*a1+4*a2)
        # sadj = 4*a1*a2 + 2*(a1+a2)*(s - 2*a1 - 2*a2) = 2*s*(a1+a2) - 4*a1^2 - 4*a2^2 - 4*a1*a2
        q1 += 2 * csaf * s; q2 += 2 * csaf * s
        q11 -= 4 * csaf; q22 -= 4 * csaf; q12 -= 4 * csaf
    elif cid == 3:
        # s >= 6*a1 => x_1 = x_2 = x_3 = s/3 => sadj = 3*(s/3)^2 = s^2/3!
        cc += csaf * s * s * Frac(1, 3)
    else:
        raise IndepFail("bad cid")
    if mu_k is not None:
        mu, kc_sp, kc_sa, kc_c12, kc_sr, krhs = mu_k
        cc += mu * (krhs - kc_sr * s)
        q11 -= mu * kc_sp; q22 -= mu * kc_sp; q33 -= mu * kc_sp
        q12 -= mu * (kc_sa + kc_c12); q13 -= mu * (kc_sa + kc_c12); q23 -= mu * kc_sa
    if n1:
        cc += n1; q11 -= n1; q22 -= n1; q33 -= n1; q12 -= n1; q13 -= n1; q23 -= n1
    if n2:
        cc += n2 * r120; q11 -= n2; q22 -= n2; q33 -= n2; q12 -= 2 * n2
    if n3:
        cc += n3; q1 -= n3; q2 -= n3
    return cc, q1, q2, q3, q11, q22, q33, q12, q13, q23


def _wf_sadj_point(a1, a2, a3, s):
    """Exact pointwise water-filling sadj = max_{sum x_i=s, x_i>=2 a_i} (x1 x2 + x2 x3 + x3 x1)."""
    must(a1 >= a2 >= a3 >= 0 and s >= 2 * (a1 + a2 + a3), "invalid wf point")
    if s >= 6 * a1:
        return s * s * Frac(1, 3)
    if s >= 2 * a1 + 4 * a2:
        return (s - 2 * a1) * (s + 6 * a1) * Frac(1, 4)
    return 4 * a1 * a2 + 2 * (a1 + a2) * (s - 2 * a1 - 2 * a2)


def bfs_bnb_3d(csp, csa, csr, c0, csab_o, rhs, a1_cap, cuts, r120, max_boxes=12000):
    """Independent FIFO-BFS exact Fraction 3D B&B over sorted a1>=a2>=a3>=0, s in [2, 3]."""
    q = collections.deque()
    q.append((Z0, a1_cap, Z0, Frac(1, 2), Z0, Frac(1, 2)))
    visited = 0; pruned = 0
    while q:
        l1, h1, l2, h2, l3, h3 = q.popleft()
        visited += 1
        if visited > max_boxes:
            return False, visited, pruned
        # Tight feasibility pruning on sorted (a1, a2, a3)
        if h2 > h1: h2 = h1
        if h3 > h2: h3 = h2
        if l1 < l2: l1 = l2
        if l2 < l3: l2 = l3
        if l1 > h1 or l2 > h2 or l3 > h3:
            pruned += 1; continue
        if l1 + l2 > Z1:
            pruned += 1; continue
        if l1 * l1 + l2 * l2 + l3 * l3 + l1 * l2 + l2 * l3 + l3 * l1 > Z1:
            pruned += 1; continue
        if (l1 + l2) ** 2 + l3 * l3 > r120:
            pruned += 1; continue
        if 2 * (l1 + l2 + l3) > Z3:
            pruned += 1; continue
        # Clamp upper endpoints using linear a1+a2 <= 1
        if h2 > Z1 - l1: h2 = Z1 - l1
        if h3 > h2: h3 = h2
        if l1 > h1 or l2 > h2 or l3 > h3:
            pruned += 1; continue

        s_lo = max(Z2, 2 * (l1 + l2 + l3))
        s_hi = Z3
        cut_info = []
        for kc_sp, kc_sa, kc_c12, kc_sr, krhs in cuts:
            p_lo = (kc_sp * (l1 * l1 + l2 * l2 + l3 * l3)
                    + kc_sa * (l1 * l2 + l2 * l3 + l3 * l1)
                    + kc_c12 * l1 * (l2 + l3))
            p_hi = (kc_sp * (h1 * h1 + h2 * h2 + h3 * h3)
                    + kc_sa * (h1 * h2 + h2 * h3 + h3 * h1)
                    + kc_c12 * h1 * (h2 + h3))
            ub_s = (krhs - p_lo) / kc_sr
            lb_s = (krhs - p_hi) / kc_sr
            if ub_s < s_hi:
                s_hi = ub_s
            cut_info.append((lb_s, ub_s, kc_sp, kc_sa, kc_c12, kc_sr, krhs))
        if s_lo > s_hi:
            pruned += 1; continue

        w1, w2, w3 = h1 - l1, h2 - l2, h3 - l3
        m1, m2, m3 = (l1 + h1) * Frac(1, 2), (l2 + h2) * Frac(1, 2), (l3 + h3) * Frac(1, 2)
        # Sort candidate cuts by tightness at box midpoint (try up to 3 tightest!)
        ranked_cuts = []
        for ci in cut_info:
            lb_s, ub_s, kc_sp, kc_sa, kc_c12, kc_sr, krhs = ci
            pm = kc_sp * (m1 * m1 + m2 * m2 + m3 * m3) + kc_sa * (m1 * m2 + m2 * m3 + m3 * m1) + kc_c12 * m1 * (m2 + m3)
            ranked_cuts.append(((krhs - pm) / kc_sr, ci))
        ranked_cuts.sort(key=lambda x: x[0])

        def _try_pt_lagr(cid, sv, mk_t):
            mu_v = mk_t[0] if mk_t is not None else Z0
            g1 = 2 * csp * m1 + csab_o * (m2 + m3)
            g2 = 2 * csp * m2 + csab_o * (m1 + m3)
            if cid == 1:
                g1 += csa * (sv - 6 * m1)
            elif cid == 2:
                g1 += csa * (2 * sv - 8 * m1 - 4 * m2)
                g2 += csa * (2 * sv - 8 * m2 - 4 * m1)
            if mu_v:
                _, ksp, ksa, kc12, _, _ = mk_t
                g1 -= mu_v * (2 * ksp * m1 + (ksa + kc12) * (m2 + m3))
                g2 -= mu_v * (2 * ksp * m2 + (ksa + kc12) * m1 + ksa * m3)
            n1 = n2 = n3 = Z0
            if h1 * h1 + h2 * h2 + h3 * h3 + h1 * h2 + h2 * h3 + h3 * h1 > Z1:
                d1, d2 = 2 * m1 + m2 + m3, 2 * m2 + m1 + m3
                cand = [g1 / d1 if d1 > 0 else Z0, g2 / d2 if d2 > 0 else Z0]
                n1 = _snap_pos(max(cand), den=16)
            if (h1 + h2) ** 2 + h3 * h3 > r120:
                g1r = g1 - n1 * (2 * m1 + m2 + m3)
                g2r = g2 - n1 * (2 * m2 + m1 + m3)
                d12 = 2 * (m1 + m2)
                if d12 > 0:
                    n2 = _snap_pos(max(g1r, g2r) / d12, den=16)
            if h1 + h2 > Z1:
                g1r = g1 - n1 * (2 * m1 + m2 + m3) - n2 * 2 * (m1 + m2)
                g2r = g2 - n1 * (2 * m2 + m1 + m3) - n2 * 2 * (m1 + m2)
                n3 = _snap_pos(max(g1r, g2r), den=16)
            if _q3_ub(l1, l2, l3, w1, w2, w3, *_build_lagr_q3_exact(cid, sv, csp, csa, csr, c0, csab_o, mk_t, Z0, Z0, Z0, r120)) <= rhs:
                return True
            if (n1 or n2 or n3) and _q3_ub(l1, l2, l3, w1, w2, w3, *_build_lagr_q3_exact(cid, sv, csp, csa, csr, c0, csab_o, mk_t, n1, n2, n3, r120)) <= rhs:
                return True
            if (h1 + h2) ** 2 + h3 * h3 > r120 and (m1 + m2) > 0:
                n2_only = _snap_pos(max(g1, g2) / (2 * (m1 + m2)), den=16)
                if n2_only and _q3_ub(l1, l2, l3, w1, w2, w3, *_build_lagr_q3_exact(cid, sv, csp, csa, csr, c0, csab_o, mk_t, Z0, n2_only, Z0, r120)) <= rhs:
                    return True
            return False

        # Active water-filling intervals overlapping [s_lo, s_hi]
        segs = (
            (3, max(s_lo, 6 * l1), s_hi),
            (1, max(s_lo, 2 * l1 + 4 * l2), min(s_hi, 6 * h1)),
            (2, s_lo, min(s_hi, 2 * h1 + 4 * h2)),
        )
        ok_box = True
        for cid, ea, eb in segs:
            if ea > eb:
                continue
            if not _try_pt_lagr(cid, ea, None):
                ok_box = False; break
            if _try_pt_lagr(cid, eb, None):
                continue
            seg_ok = False
            for _, ci in ranked_cuts[:3]:
                lb_s, ub_s, kc_sp, kc_sa, kc_c12, kc_sr, krhs = ci
                hi_r = min(eb, ub_s)
                if hi_r < ea:
                    seg_ok = True; break
                lo_r = max(ea, lb_s)
                if lo_r > ea and not _try_pt_lagr(cid, lo_r, None):
                    continue
                sm_r = (lo_r + hi_r) * Frac(1, 2)
                if cid == 3:
                    df_ds = Frac(csr) + Frac(2 * csa, 3) * sm_r
                elif cid == 1:
                    df_ds = Frac(csr) + Frac(csa, 2) * sm_r + Frac(csa) * m1
                else:
                    df_ds = Frac(csr) + 2 * Frac(csa) * (m1 + m2)
                mu = _snap_pos(df_ds / kc_sr, den=16)
                mk_t = (mu, kc_sp, kc_sa, kc_c12, kc_sr, krhs) if mu > 0 else None
                if _try_pt_lagr(cid, lo_r, mk_t) and _try_pt_lagr(cid, hi_r, mk_t):
                    seg_ok = True; break
            if not seg_ok:
                ok_box = False; break
        if ok_box:
            pruned += 1; continue
        # Reverse tie-break split (prefer axis 3, then 2, then 1 on equal widths)
        if w3 >= w2 and w3 >= w1:
            q.append((l1, h1, l2, h2, l3, m3)); q.append((l1, h1, l2, h2, m3, h3))
        elif w2 >= w1:
            q.append((l1, h1, l2, m2, l3, h3)); q.append((l1, h1, m2, h2, l3, h3))
        else:
            q.append((l1, m1, l2, h2, l3, h3)); q.append((m1, h1, l2, h2, l3, h3))
    return True, visited, pruned


def bernstein_nonpos_0_u(coeffs_asc, u_hi, tag):
    d = len(coeffs_asc) - 1
    scaled = [coeffs_asc[k] * (u_hi ** k) for k in range(d + 1)]
    for i in range(d + 1):
        b = sum(Frac(math.comb(i, k), math.comb(d, k)) * scaled[k] for k in range(i + 1))
        must(b <= 0, f"{tag}: bernstein coeff {i} = {b} > 0")


def verify_analytic_closures_and_barriers():
    # 1. Exact Thm U2 quadratic Hessian PSD for all 16 S_4 & D_4 targets via reverse UDU^T or explicit rank-2 check
    tlist = [("fc2", "sym", 1, 1, 0, Z1)]
    tlist += [(x[3], "sym", x[4], x[5], x[6], Frac(x[7], x[8])) for x in PIN_W1_LIST]
    tlist += [(x[3], "sym", x[4], x[5], x[6], Frac(x[7], x[8])) for x in NEW_D5S_LIST]
    tlist += [(x[3], x[4], x[6], x[7], x[8], Frac(x[9], x[10])) for x in NEW_D4_LIST]
    tlist += [(x[3], x[4], x[6], x[7], x[8], Frac(x[9], x[10])) for x in NEW_D5A_LIST]
    for nm, mode, csp, cc, csr, rhs in tlist:
        must(csp >= 0 and cc >= 0 and csr >= 0, f"{nm}: neg")
        if mode == "sym":
            h = [[2 * csp, -cc, -cc], [-cc, 2 * csp, -cc], [-cc, -cc, 2 * csp]]
            must(csp >= cc, f"{nm}: sym hess")
        elif mode == "c0":
            h = [[2 * csp, -cc, 0], [-cc, 2 * csp, 0], [0, 0, 2 * csp]]
            must(2 * csp >= cc, f"{nm}: c0 hess")
        else:
            must(mode == "c12", f"{nm}: mode")
            h = [[2 * csp, -cc, -cc], [-cc, 2 * csp, 0], [-cc, 0, 2 * csp]]
            must(csp >= cc, f"{nm}: c12 hess")
        # All 7 principal minors >= 0 (exact Sylvester criterion for 3x3 PSD matrices!)
        must(h[0][0] >= 0 and h[1][1] >= 0 and h[2][2] >= 0, f"{nm}: 1x1 minor")
        must(h[0][0] * h[1][1] - h[0][1] ** 2 >= 0, f"{nm}: 2x2 minor (0,1)")
        must(h[0][0] * h[2][2] - h[0][2] ** 2 >= 0, f"{nm}: 2x2 minor (0,2)")
        must(h[1][1] * h[2][2] - h[1][2] ** 2 >= 0, f"{nm}: 2x2 minor (1,2)")
        det3 = (h[0][0] * (h[1][1] * h[2][2] - h[1][2] ** 2)
                - h[0][1] * (h[1][0] * h[2][2] - h[1][2] * h[2][0])
                + h[0][2] * (h[1][0] * h[2][1] - h[1][1] * h[2][0]))
        must(det3 >= 0, f"{nm}: det3 < 0")
        # u_2 = u_3 = 0 boundary (a = (z, p, p), p in [0, (1-z)/2], z in [0,1]):
        # Endpoint p=0: exact 3-state CFS gives x+y <= 1 - z^2 => sp2 = z^2, cross = 0, sr2 = 3 - z^2
        bernstein_nonpos_0_u([3 * csr - rhs, Z0, csp - csr], Z1, f"{nm}.u23.p0")
        # Endpoint p=(1-z)/2: test all 3 matching assignments of z
        for perm_c in (0, 1, 2):
            # a_0, a_1, a_2 as linear polys in z
            pa = [Z0, Z1]; pb = [Frac(1, 2), Frac(-1, 2)]
            arr = [pb, pb, pb]; arr[perm_c] = pa
            def pmul(u, v):
                return [u[0] * v[0], u[0] * v[1] + u[1] * v[0], u[1] * v[1]]
            sp_c = [sum(pmul(arr[i], arr[i])[k] for i in range(3)) for k in range(3)]
            sr_c = [Z3, -Z2, Z1]
            if mode == "sym":
                cy_c = [pmul(arr[0], arr[1])[k] + pmul(arr[1], arr[2])[k] + pmul(arr[2], arr[0])[k] for k in range(3)]
            elif mode == "c0":
                cy_c = pmul(arr[0], arr[1])
            else:
                cy_c = [pmul(arr[0], arr[1])[k] + pmul(arr[0], arr[2])[k] for k in range(3)]
            tot_c = [csp * sp_c[k] + cc * cy_c[k] + csr * sr_c[k] - (rhs if k == 0 else Z0) for k in range(3)]
            bernstein_nonpos_0_u(tot_c, Z1, f"{nm}.u23.p1.{perm_c}")

    # 2. C^4 counterexample to asym_120 <= 1 over Q(sqrt(2)): ONB-excluded (v_k[k]==0)
    def s2m(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    h2 = (Frac(1, 2), Z0); sh2 = (Z0, Frac(1, 2)); zz = (Z0, Z0)
    v_w = ((zz, sh2, h2, h2), (sh2, zz, h2, h2), (h2, h2, zz, sh2), (h2, h2, sh2, zz))
    # Wait: v0.v1 = 1/4 + 1/4 = 1/2! v2.v3 = 1/4 + 1/4 = 1/2! v0.v2 = 1/(2 s2) + 1/(2 s2) = 1/s2 => r2=1/2!
    # v1.v3 = 1/s2 => r2=1/2! v0.v3 = 1/s2 => r2=1/2! v1.v2 = 1/s2 => r2=1/2!
    # WAIT: that gives a0=1/2, a1=1/2, a2=1/2 => (a0+a1)^2 + a2^2 = 5/4 > 17/16?! Check rank & norm!
    # v0=(0, 1/s2, 1/2, 1/2): norm^2 = 1/2 + 1/4 + 1/4 = 1!
    # v0.v1 = 0 + 0 + 1/4 + 1/4 = 1/2 => r2(01) = 1/4! (so a0 = 1/4!)
    # v2.v3 = 1/4 + 1/4 = 1/2 => r2(23) = 1/4!
    # v0.v2 = 0 + 1/(2 s2) + 0 + 1/(2 s2) = 1/s2 => r2(02) = 1/2!
    # v1.v3 = 1/(2 s2) + 0 + 1/(2 s2) + 0 = 1/s2 => r2(13) = 1/2! => a1 = 1/2!
    # v0.v3 = 0 + 1/(2 s2) + 1/(2 s2) + 0 = 1/s2 => r2(03) = 1/2!
    # v1.v2 = 1/(2 s2) + 0 + 0 + 1/(2 s2) = 1/s2 => r2(12) = 1/2! => a2 = 1/2!
    # (a1 + a2)^2 + a0^2 = (1/2 + 1/2)^2 + (1/4)^2 = 1 + 1/16 = 17/16!! EXACT!!
    r2_w = {}
    for i in range(4):
        must(v_w[i][i] == zz, "c4 w excl")
        for j in range(4):
            ip = (Z0, Z0)
            for t in range(4):
                p = s2m(v_w[i][t], v_w[j][t]); ip = (ip[0] + p[0], ip[1] + p[1])
            if i == j:
                must(ip == (Z1, Z0), "c4 w norm")
            else:
                sq = s2m(ip, ip)
                must(sq[1] == 0, "c4 w rational r2")
                r2_w[(i, j)] = sq[0]
    must(r2_w[(0, 1)] == Frac(1, 4) and r2_w[(2, 3)] == Frac(1, 4), "c4 w a2")
    must(r2_w[(0, 2)] == Frac(1, 2) and r2_w[(1, 3)] == Frac(1, 2), "c4 w a0")
    must(r2_w[(0, 3)] == Frac(1, 2) and r2_w[(1, 2)] == Frac(1, 2), "c4 w a1")
    a_c4 = (Frac(1, 2), Frac(1, 2), Frac(1, 4))
    must((a_c4[0] + a_c4[1]) ** 2 + a_c4[2] ** 2 == Frac(17, 16), "c4 17/16")

    # 3. Thm W5a symmetric chord barrier: (a1,a2,a3,s) = (3/5, 2/5, 1/5, 133/50)
    ac1, ac2, ac3, sc_ = Frac(3, 5), Frac(2, 5), Frac(1, 5), Frac(133, 50)
    sp_c = ac1 ** 2 + ac2 ** 2 + ac3 ** 2; sa_c = ac1 * ac2 + ac2 * ac3 + ac3 * ac1
    must((sp_c, sa_c, sc_) == (Frac(14, 25), Frac(11, 25), Frac(133, 50)), "chord coords")
    must(sp_c == Frac(3, 25) * 1 + Frac(22, 25) * Frac(1, 2), "chord mix sp2")
    must(sa_c == Frac(3, 25) * 0 + Frac(22, 25) * Frac(1, 2), "chord mix sab")
    must(sc_ == Frac(3, 25) * 2 + Frac(22, 25) * Frac(11, 4), "chord mix sr2")
    ws_ch = _wf_sadj_point(ac1, ac2, ac3, sc_)
    must(28 * sp_c + 11 * ws_ch - 19 * sc_ + 10 == Frac(11, 50), "chord p28=11/50")
    must(3 * sp_c + ws_ch - 2 * sc_ + 1 == Frac(-9, 25), "chord simple=-9/25")
    must((ac1 + ac2) ** 2 + ac3 ** 2 == Frac(26, 25) > Frac(10001, 10000), "chord shattered by W1")

    # 4. Thm W5b absolute R^2 qubit barrier over Q(sqrt(3)):
    # ((sqrt(3)/2, 1/2, 0), (1, 0, 0), (0, 1, 0), (1/2, sqrt(3)/2, 0)), M1=|e1><e1|, M2=|e0><e0|+|e2><e2|
    def s3m(x, y): return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    q_s = (((Z0, Frac(1, 2)), (Frac(1, 2), Z0), zz), ((Z1, Z0), zz, zz),
           (zz, (Z1, Z0), zz), ((Frac(1, 2), Z0), (Z0, Frac(1, 2)), zz))
    must(q_s[1][1] == zz and q_s[2][0] == zz and q_s[2][2] == zz, "r2 excl")
    r2_q = {}
    for i, j in EDGES:
        ip = (Z0, Z0)
        for t in range(3):
            p = s3m(q_s[i][t], q_s[j][t]); ip = (ip[0] + p[0], ip[1] + p[1])
        sq = s3m(ip, ip); must(sq[1] == 0, "r2 rat")
        r2_q[(i, j)] = sq[0]
    sr_q = sum(r2_q.values()); s4_q = sum(v * v for v in r2_q.values())
    sp_q = sum(r2_q[e1] * r2_q[e2] for e1, e2 in PMATCH)
    sadj_true = (sr_q * sr_q - s4_q - 2 * sp_q) * Frac(1, 2)
    must(sr_q == Frac(11, 4) and sp_q == Frac(5, 8) and sadj_true == Frac(9, 4), "r2 invs")
    must(28 * sp_q + 11 * sadj_true - 19 * sr_q + 10 == 0, "r2 true p28=0")
    ws_r2 = _wf_sadj_point(Frac(3, 4), Frac(1, 4), Z0, Frac(11, 4))
    must(ws_r2 == Frac(145, 64), "r2 wf sadj=145/64")
    must(28 * sp_q + 11 * ws_r2 - 19 * sr_q + 10 == Frac(11, 64), "r2 wf p28=11/64")
    # Quartic family at a1 = 4/5: lam = 99/191
    a45 = Frac(4, 5); s45 = 2 + 4 * a45 * (1 - a45); sp45 = a45 ** 2 + (1 - a45) ** 2
    ws45 = _wf_sadj_point(a45, 1 - a45, Z0, s45)
    p45 = 28 * sp45 + 11 * ws45 - 19 * s45 + 10
    sm45 = 3 * sp45 + ws45 - 2 * s45 + 1
    must(p45 == 11 * (1 - a45) ** 2 * (2 * a45 - 1) ** 2, "r2 quartic")
    must(-p45 / sm45 == Frac(99, 191), "r2 lam=99/191")

    # 5. Analytic [2/3, 2] Bernstein check for pure28 <= 0 and exact31 <= 0 with t0(s) = 1/3 - (s - 2/3)/4
    def poly_mul(a, b):
        out = [Z0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out
    def poly_pow(a, k):
        r = [Z1]
        for _ in range(k):
            r = poly_mul(r, a)
        return r
    def poly_add(*ps):
        m = max(len(p) for p in ps)
        return [sum((p[i] if i < len(p) else Z0) for p in ps) for i in range(m)]
    def poly_sc(p, c):
        return [x * c for x in p]
    # Substitute s = 2/3 + u, t0 = 1/3 - u/4
    t0 = [Frac(1, 3), Frac(-1, 4)]
    t0_3 = poly_pow(t0, 3); t0_4 = poly_pow(t0, 4)
    # pure28: Eq1 = (s-2)(7s-5) - 36*t^4 on [2/3, 5/7] (u in [0, 1/21]); Eq2 = 9s - 18 + 224 t^3 + 300 t^4
    eq1_p = poly_add(poly_mul([Frac(-4, 3), Z1], [Frac(-1, 3), Frac(7)]), poly_sc(t0_4, Frac(-36)))
    eq2_p = poly_add([Frac(-12), Frac(9)], poly_sc(t0_3, Frac(224)), poly_sc(t0_4, Frac(300)))
    bernstein_nonpos_0_u(eq1_p, Frac(1, 21), "p28.eq1")
    bernstein_nonpos_0_u(eq2_p, Frac(1, 21), "p28.eq2")
    # exact31: Eq1 = (s-2)(31s-22)/4 - 36*t^4 on [2/3, 22/31] (u in [0, 4/93]); Eq2 = 10s - 20 + 248 t^3 + 336 t^4
    eq1_e = poly_add(poly_sc(poly_mul([Frac(-4, 3), Z1], [Frac(-4, 3), Frac(31)]), Frac(1, 4)), poly_sc(t0_4, Frac(-36)))
    eq2_e = poly_add([Frac(-40, 3), Frac(10)], poly_sc(t0_3, Frac(248)), poly_sc(t0_4, Frac(336)))
    bernstein_nonpos_0_u(eq1_e, Frac(4, 93), "e31.eq1")
    bernstein_nonpos_0_u(eq2_e, Frac(4, 93), "e31.eq2")
    # Also twin corner analytic check for (1,1) on [0, 2/57] and (11,6) on [0, 4/199]
    for q_c, p_c, e0 in ((1, 1, Frac(2, 57)), (11, 6, Frac(4, 199))):
        csp = 28 * q_c + 3 * p_c; csa = 11 * q_c + p_c; csr = -(19 * q_c + 2 * p_c); c0 = 10 * q_c + p_c
        # d=0: csp*(1-2e+3e^2) + csa*(4e-3e^2) + 2*csr + c0
        c0_0 = csp + 2 * csr + c0
        c1_0 = -2 * csp + 4 * csa
        c2_0 = 3 * csp - 3 * csa
        # d=4e: csp*(1-2e+3e^2) + csa*(12e-3e^2) + csr*(2+4e) + c0
        c1_4 = -2 * csp + 12 * csa + 4 * csr
        c2_4 = 3 * csp - 3 * csa
        must(c0_0 == 0 and c1_0 < 0 and c1_4 < 0 and csa > 0, "twin coeffs")
        must(c1_0 + c2_0 * e0 <= 0 and c1_4 + c2_4 * e0 <= 0, "twin bound")


def verify_archived_brackets_and_cabello():
    # Verify every archived width-10^-9 bracket by direct rational polynomial sign checks!
    sum_path = os.path.join(RESULTS, "c2_sharp_summary_r8.json")
    must(os.path.isfile(sum_path), "missing c2_sharp_summary_r8.json")
    with open(sum_path, "r", encoding="utf-8") as f:
        sdoc = parse_json_strict(f.read())
    br = sdoc["sec7_brackets"]["brackets"]
    exp_quads = {
        "Thm_A1_allCd": (3, 3, -2),
        "Cor_A4p_d5_522": (2600, 600, -813),
        "Cor_W3a_d5_11_4_4": (27500, 6000, -8501),
        "Cor_W3b_d5_512": (10250, 4500, -4251),
        "W6a_exact31_noS_sharp": (237, -126, 11),
        "W6b_lam6_11_sharp": (1251, -663, 58),
        "W6c_pure28_le_7_40": (2880, -1520, 131),
        "W1_Thm_A5_baseline": (180, -95, 8),
    }
    for k, (A, B, C) in exp_quads.items():
        e = br[k]
        xl = Frac(e["TrG2_lo"]); xh = Frac(e["TrG2_hi"])
        must(0 <= xh - xl <= Frac(1, 10**9), f"{k} width")
        must(A * xl * xl + B * xl + C <= 0 <= A * xh * xh + B * xh + C, f"{k} root")
        l1 = Frac(e["lam1_hi"]); l3 = Frac(e["lam3_lo"])
        s1 = Frac(e["s1_hi"]); s3 = Frac(e["s3_lo"]); sr = Frac(e["s3_over_s1_lo"])
        must(l1 * l1 + 2 * ((1 - l1) * Frac(1, 2)) ** 2 >= xh, f"{k} l1")
        must(l3 * l3 + 2 * ((1 - l3) * Frac(1, 2)) ** 2 >= xh and l3 > 0, f"{k} l3")
        must(s1 * s1 >= l1 and s3 * s3 <= l3, f"{k} s1/s3")
        r = sr * sr
        must(1 + r * r >= 2 * xh * (1 + r + r * r), f"{k} s3/s1")
    # W6d cubic
    ed = br["W6d_exact31_le_69_100"]
    xdl = Frac(ed["TrG2_lo"]); xdh = Frac(ed["TrG2_hi"])
    must(0 <= xdh - xdl <= Frac(1, 10**9), "W6d width")
    p3 = lambda x: 600 * x**3 + 23700 * x**2 - 12600 * x + 1031
    must(p3(xdl) <= 0 < p3(xdh), "W6d cubic")
    # Strict subsumption + separating witnesses
    must(Frac(br["W6c_pure28_le_7_40"]["TrG2_hi"]) < Frac(br["W6b_lam6_11_sharp"]["TrG2_hi"]) < Frac(42, 100), "sub1")
    must(Frac(42, 100) < Frac(br["W6a_exact31_noS_sharp"]["TrG2_hi"]) < Frac(br["W1_Thm_A5_baseline"]["TrG2_hi"]), "sub2")
    g1 = (Frac(287, 500), Frac(213, 1000), Frac(213, 1000))
    x1 = sum(v * v for v in g1); must(sum(g1) == 1 and x1 == Frac(210107, 500000), "sep1")
    must(180 * x1**2 - 95 * x1 + 8 < 0 < 1251 * x1**2 - 663 * x1 + 58, "sep1 W6b")
    must(2880 * x1**2 - 1520 * x1 + 131 > 0 and 237 * x1**2 - 126 * x1 + 11 < 0, "sep1 W6c/a")
    g2 = (Frac(72, 125), Frac(53, 250), Frac(53, 250))
    x2 = sum(v * v for v in g2); must(sum(g2) == 1 and x2 == Frac(13177, 31250), "sep2")
    must(180 * x2**2 - 95 * x2 + 8 < 0 < 237 * x2**2 - 126 * x2 + 11, "sep2 W6a")

    # Exact Q replay of integer M_3=0 counterexample to Wave 1 numerical w19
    cab = read_pinned_json("results/cabello_deg6_probe_r8.json", PIN_CAB_SHA)
    w1pb = read_pinned_json("../c2_sos/results/part_b_search_r8.json", PIN_W1_PB_SHA)
    vecs = cab["wave1_w19_int_m3_zero_counterexample"]["unnormalized_int_vectors"]
    must(vecs == [[0, -4, -9], [7, 0, -7], [-9, 4, 0], [-6, 5, 6]], "vecs")
    must(all(type(x) is int for r in vecs for x in r), "vecs strict int")
    must(vecs[0][0] == 0 and vecs[1][1] == 0 and vecs[2][2] == 0, "ONB M3=0")
    ns = [sum(x * x for x in r) for r in vecs]
    must(ns == [97, 98, 97, 97], "ns")
    w19 = [Frac(str(x)) for x in w1pb["deg6_real_separation"]["hyperplane_w_19"]]
    dp = {(i, j): sum(vecs[i][t] * vecs[j][t] for t in range(3)) for i in range(4) for j in range(4)}
    r2 = {(i, j): Frac(dp[(i, j)] ** 2, ns[i] * ns[j]) for i in range(4) for j in range(4)}
    sr2 = sum(r2[e] for e in EDGES); sr4 = sum(r2[e] ** 2 for e in EDGES); sr6 = sum(r2[e] ** 3 for e in EDGES)
    sp2 = sum(r2[e1] * r2[e2] for e1, e2 in PMATCH)
    sadj = (sr2 * sr2 - sr4 - 2 * sp2) * Frac(1, 2)
    t3 = [Frac(dp[(i, j)] * dp[(j, k)] * dp[(k, i)], ns[i] * ns[j] * ns[k]) for i, j, k in TRIS]
    t3s = sum(t3); t3_2 = sum(x * x for x in t3)
    t3_tr = sum(r2[(i, j)] * r2[(j, k)] * r2[(k, i)] for i, j, k in TRIS)
    cs = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
    q4 = [Frac(dp[(a, b)] * dp[(b, c)] * dp[(c, d)] * dp[(d, a)], ns[a] * ns[b] * ns[c] * ns[d]) for a, b, c, d in cs]
    s_st = sum(r2[(i, j)] * r2[(i, k)] * r2[(i, l)] for i in range(4) for j, k, l in [[x for x in range(4) if x != i]])
    s_p3 = sum(r2[(a, b)] * r2[(b, c)] * r2[(c, d)] for a, b, c, d in itertools.permutations(range(4))) * Frac(1, 2)
    s_ea = sum(r2[e1] ** 2 * r2[e2] for e1 in EDGES for e2 in EDGES if e1 != e2 and len(set(e1) & set(e2)) == 1)
    s_eo = sum(r2[e1] ** 2 * r2[e2] + r2[e2] ** 2 * r2[e1] for e1, e2 in PMATCH)
    t3_ei = sum(t3[ix] * (r2[(i, j)] + r2[(j, k)] + r2[(k, i)]) for ix, (i, j, k) in enumerate(TRIS))
    t3_eo = sum(t3[ix] * (sr2 - r2[(i, j)] - r2[(j, k)] - r2[(k, i)]) for ix, (i, j, k) in enumerate(TRIS))
    q4_ei = sum(q4[ix] * (r2[(a, b)] + r2[(b, c)] + r2[(c, d)] + r2[(d, a)]) for ix, (a, b, c, d) in enumerate(cs))
    q4_eo = sum(q4[ix] * (r2[(a, c)] + r2[(b, d)]) for ix, (a, b, c, d) in enumerate(cs))
    feats = (Z1, sr2, sr4, sp2, sadj, t3s, sum(q4), sr6, s_st, s_p3, t3_tr, s_ea, s_eo, t3_2, t3s * t3s, t3_ei, t3_eo, q4_ei, q4_eo)
    val = sum(w19[i] * feats[i] for i in range(19))
    must(val > Frac(11, 1000), "w19 cx fail")
    must(abs(float(val) - cab["wave1_w19_int_m3_zero_counterexample"]["w19_value"]) < 1e-11, "w19 cx drift")
    return float(val)


def run_21_hostile_controls(setup, a1_obj, w1_obj, d4_obj, d5s_obj, d5a_obj, be_obj, cuts, r120):
    def must_reject(name, fn):
        try:
            fn()
        except IndepFail:
            return name
        raise AssertionError(f"UNREJECTED TAMPER: {name}")

    sw1 = {"kind": "w1_d4", "deg": 4, "grp": "S4", "ars": (0, 1, 2), "name": "d4_111", "cert_name": "sp2_sab_sr2_le_3751_1000",
           "csp": 1, "cc": 1, "csr": 1, "rn": 3751, "rd": 1000, "sd": 10**8, "nb": 50}
    sd4 = {"kind": "d4_asym", "deg": 4, "grp": "D4_fix_c0", "cm": "c0", "ars": (0,), "name": "d4_asym_120",
           "csp": 1, "cc": 2, "csr": 0, "rn": 10001, "rd": 10000, "sd": 10**9, "nb": 60}
    sd5s = {"kind": "d5_s4", "deg": 5, "grp": "S4", "ars": (0, 1, 2), "name": "d5_522",
            "csp": 5, "cc": 2, "csr": 2, "rn": 913, "rd": 100, "sd": 10**10, "nf": 8, "nb": 88}
    sd5a = {"kind": "d5_asym", "deg": 5, "grp": "D4_fix_c0", "cm": "c12", "ars": (1, 2), "name": "d5_asym_522",
            "csp": 5, "cc": 2, "csr": 2, "rn": 451, "rd": 50, "sd": 10**11, "nf": 13, "nb": 144}

    def m_d4(fn):
        c = copy.deepcopy(d4_obj); fn(c); check_pf_cert(c, sd4, setup)
    def m_w1(fn):
        c = copy.deepcopy(w1_obj); fn(c); check_pf_cert(c, sw1, setup)
    def m_a1(fn):
        c = copy.deepcopy(a1_obj); fn(c); check_a1_cert(c)
    def m_d5(base, sp, fn):
        c = dict(base); c["blocks"] = list(base["blocks"]); c["blocks"][0] = copy.deepcopy(base["blocks"][0])
        fn(c); check_pf_cert(c, sp, setup)
    def m_be(fn):
        c = copy.deepcopy(be_obj); fn(c); check_be_nogo(c, setup)

    ok = [
        must_reject("dup_key", lambda: parse_json_strict('{"k":1,"k":2}')),
        must_reject("json_nan", lambda: parse_json_strict('{"k":NaN}')),
        must_reject("neg_zero_str", lambda: as_canon_int_str("-0", "t")),
        must_reject("bool_int", lambda: as_int(True, "t")),
        must_reject("corr_neg", lambda: parse_corr_strict([[-1, 0, "1", "2"]], 4, "t", True)),
        must_reject("corr_dup", lambda: parse_corr_strict([[0, 1, "1", "2"], [0, 1, "1", "2"]], 4, "t", True)),
        must_reject("corr_unred", lambda: parse_corr_strict([[0, 0, "3", "6"]], 4, "t", True)),
        must_reject("corr_big", lambda: parse_corr_strict([[0, 0, "3", "5"]], 4, "t", True)),
        must_reject("a1_nonzero_orb", lambda: m_a1(lambda c: c["n_orb_nonneg"].__setitem__(0, 1))),
        must_reject("a1_bad_scale", lambda: m_a1(lambda c: c.__setitem__("scale_D", 12001))),
        must_reject("w1_key_tag_mismatch", lambda: m_w1(lambda c: c["blocks"].__setitem__("wrong_tag", c["blocks"].pop("g00_d2_r0_m0")))),
        must_reject("d4_loosen_rhs", lambda: m_d4(lambda c: c.__setitem__("rhs_num", 10002))),
        must_reject("d4_bad_scale", lambda: m_d4(lambda c: c.__setitem__("scale_D", 10**8))),
        must_reject("d4_extra_key", lambda: m_d4(lambda c: c.__setitem__("x", 1))),
        must_reject("d4_bad_mask", lambda: m_d4(lambda c: c["blocks"][0].__setitem__("pt_mask", 15))),
        must_reject("d4_eq_bump", lambda: m_d4(lambda c: c["blocks"][0]["W_triu"].__setitem__(0, c["blocks"][0]["W_triu"][0] + 2))),
        must_reject("d5s_non_pd", lambda: m_d5(d5s_obj, sd5s, lambda c: c["blocks"][0]["W_triu"].__setitem__(0, -5))),
        must_reject("d5a_bad_ridx", lambda: m_d5(d5a_obj, sd5a, lambda c: c["blocks"][0].__setitem__("r_idx", 0))),
        must_reject("be_pt_fail", lambda: m_be(lambda c: c["R_triu_136"].__setitem__(0, 1))),
        must_reject("bnb_below_r2_barrier", lambda: must(bfs_bnb_3d(28, 11, -19, 10, 0, Frac(17, 100), Z1, cuts, r120, 250)[0], "false")),
        must_reject("bnb_fc2_int_a3_gt_1_3", lambda: must(bfs_bnb_3d(-1, 0, 0, 0, 2, Frac(49, 100), Z1, ((2, 0, 0, 1, Z4),), r120, 250)[0], "false")),
    ]
    must(len(ok) == 21, "expected 21 neg ctrls")
    return len(ok)


def main():
    must(len(sys.argv) == 1, f"unexpected CLI arguments: {sys.argv[1:]}")
    t0 = time.time()
    verify_analytic_closures_and_barriers()
    setup = build_independent_setup()
    print(f"[Indep 1] Analytic closures + barriers + S4/D4 frames: OK [{time.time()-t0:.2f}s]")

    eq_tot = 0; udut_tot = 0
    a1_obj = read_pinned_gz(PIN_A1[0], PIN_A1[1], PIN_A1[2])
    eq_tot += check_a1_cert(a1_obj); udut_tot += 2

    r6_obj = read_pinned_gz(PIN_R6[0], PIN_R6[1], PIN_R6[2])
    eq_tot += check_r6_cert(r6_obj, setup)

    w1_first = None
    for rel, sha, sz, cnm, csp, cc, csr, rn, rd, sd, nb in PIN_W1_LIST:
        obj = read_pinned_gz(rel, sha, sz)
        if w1_first is None:
            w1_first = obj
        eq, uc, _ = check_pf_cert(obj, {"kind": "w1_d4", "deg": 4, "grp": "S4", "ars": (0, 1, 2),
                                        "name": cnm, "cert_name": cnm, "csp": csp, "cc": cc, "csr": csr,
                                        "rn": rn, "rd": rd, "sd": sd, "nb": nb}, setup)
        eq_tot += eq; udut_tot += uc
    print(f"[Indep 2] 6 pinned baseline certs (fwd-scatter + rev-UDU^T/Bareiss): OK [{time.time()-t0:.2f}s]")

    d4_120_obj = None; d4_120_parsed = None; d4_211_parsed = None
    for rel, sha, sz, nm, cm, ars, csp, cc, csr, rn, rd, sd, nb in NEW_D4_LIST:
        obj = read_pinned_gz(rel, sha, sz)
        sp = {"kind": "d4_asym", "deg": 4, "grp": "D4_fix_c0", "cm": cm, "ars": ars, "name": nm,
              "csp": csp, "cc": cc, "csr": csr, "rn": rn, "rd": rd, "sd": sd, "nb": nb}
        eq, uc, parsed = check_pf_cert(obj, sp, setup)
        must(uc == nb, f"{nm}: expected ALL {nb} blocks checked by full UDU^T==M, got {uc}")
        eq_tot += eq; udut_tot += uc
        if nm == "d4_asym_120":
            d4_120_obj = obj; d4_120_parsed = (parsed, sp)
        elif nm == "d4_asym_211":
            d4_211_parsed = (parsed, sp)
    print(f"[Indep 3] 6 NEW D_4 deg-4 certs (ALL 545 blocks exact rev-UDU^T==M): OK [{time.time()-t0:.2f}s]")

    # Direct exact Q(i) block-by-block SOS identity check on two Gaussian-rational test points!
    qi1 = check_qi_block_identity(
        d4_120_parsed[0], d4_120_parsed[1], setup,
        (3, 2, 7, 5),
        (((Z1, Z1), (Z2, -Z1)), ((Z1, Z0), (-Z1, Z2)), ((Z2, Z1), (Z1, -Z1)), ((Z1, -Z2), (Z1, Z1))),
        {0: (Frac(5, 13), Frac(-12, 13))},
        "qi_120",
    )
    qi2 = check_qi_block_identity(
        d4_211_parsed[0], d4_211_parsed[1], setup,
        (2, 5, 3, 1),
        (((Z1, Z0), (Z1, Z1)), ((Z2, -Z1), (Z0, Z1)), ((Z1, Z2), (-Z1, Z1)), ((Z1, -Z1), (Z2, Z1))),
        {1: (Frac(8, 17), Frac(15, 17)), 2: (Frac(-7, 25), Frac(24, 25))},
        "qi_211",
    )
    print(f"[Indep 4] Direct Q(i) block-by-block SOS identities (d4_120={qi1:.6f}, d4_211={qi2:.6f}): OK [{time.time()-t0:.2f}s]")

    d5a_obj = None
    for rel, sha, sz, nm, cm, ars, csp, cc, csr, rn, rd, sd, nf, nb in NEW_D5A_LIST:
        d5a_obj = read_pinned_gz(rel, sha, sz)
        eq, uc, _ = check_pf_cert(d5a_obj, {"kind": "d5_asym", "deg": 5, "grp": "D4_fix_c0", "cm": cm, "ars": ars,
                                            "name": nm, "csp": csp, "cc": cc, "csr": csr, "rn": rn, "rd": rd,
                                            "sd": sd, "nf": nf, "nb": nb}, setup)
        eq_tot += eq; udut_tot += uc
    d5s_first = None
    for rel, sha, sz, nm, csp, cc, csr, rn, rd, sd, nf, nb in NEW_D5S_LIST:
        obj = read_pinned_gz(rel, sha, sz)
        if d5s_first is None:
            d5s_first = obj
        eq, uc, _ = check_pf_cert(obj, {"kind": "d5_s4", "deg": 5, "grp": "S4", "ars": (0, 1, 2),
                                        "name": nm, "csp": csp, "cc": cc, "csr": csr, "rn": rn, "rd": rd,
                                        "sd": sd, "nf": nf, "nb": nb}, setup)
        eq_tot += eq; udut_tot += uc
    must(eq_tot == 631969, f"total eqs {eq_tot} != 631969")
    print(f"[Indep 5] 5 NEW deg-5 certs (total={eq_tot:,} Z eqs, rev-Bareiss+Sylvester): OK [{time.time()-t0:.2f}s]")

    be_obj = read_pinned_gz(NEW_BE[0], NEW_BE[1], NEW_BE[2])
    r522_f, mp_be = check_be_nogo(be_obj, setup)
    print(f"[Indep 6] Thm W4 PPT-BE no-go (16/16 PT rev-UDU^T==M, min_piv={mp_be:.3f}, 522={r522_f:.9f}>9): OK [{time.time()-t0:.2f}s]")

    cuts = (
        (2, 0, 0, 1, Z4),
        (1, 1, 0, 1, Frac(3751, 1000)),
        (4, 3, 0, 2, Frac(9001, 1000)),
        (3, 2, 0, 1, Frac(5251, 1000)),
        (2, 2, 0, 1, Frac(4751, 1000)),
        (2, 0, 1, 1, Frac(4251, 1000)),
        (4, 0, 3, 2, Frac(8751, 1000)),
        (5, 0, 2, 2, Frac(9087, 1000)),
        (9, 0, 4, 4, Frac(438, 25)),
        (5, 0, 3, 2, Frac(9271, 1000)),
        (5, 0, 2, 2, Frac(451, 50)),
        (5, 2, 0, 2, Frac(913, 100)),
        (2, 1, 0, 1, Frac(427, 100)),
        (11, 4, 0, 4, Frac(9501, 500)),
        (5, 1, 0, 2, Frac(4501, 500)),
    )
    r120 = Frac(10001, 10000)
    binfo = []
    for nm, csp, csa, csr, c0, csab_o, tgt, acap in (
        ("W6a", 31, 12, -21, 11, 0, Z0, Frac(55, 57)),
        ("W6b", 326, 127, -221, 116, 0, Z0, Frac(195, 199)),
        ("W6c", 28, 11, -19, 10, 0, Frac(7, 40), Z1),
        ("W6d", 31, 12, -21, 11, 2, Frac(69, 100), Z1),
    ):
        ok, nb, np_ = bfs_bnb_3d(csp, csa, csr, c0, csab_o, tgt, acap, cuts, r120, 12000)
        must(ok, f"BFS B&B failed {nm} (nb={nb})")
        binfo.append(f"{nm}:{nb}bx")
    print(f"[Indep 7] Independent FIFO-BFS 3D B&B ({', '.join(binfo)}): OK [{time.time()-t0:.2f}s]")

    w19_cx = verify_archived_brackets_and_cabello()
    print(f"[Indep 8] Direct bracket sign checks + W1 w19 exact cx ({w19_cx:.12f}): OK [{time.time()-t0:.2f}s]")

    n_nc = run_21_hostile_controls(setup, a1_obj, w1_first, d4_120_obj, d5s_first, d5a_obj, be_obj, cuts, r120)
    print(f"[Indep 9] {n_nc}/{n_nc} independent hostile tamper controls rejected: OK [{time.time()-t0:.2f}s]")
    print(f"INDEPENDENT VERIFICATION PASSED ({eq_tot:,} Z eqs, {udut_tot} full UDU^T==M blocks, {n_nc}/{n_nc} neg ctrls) in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
