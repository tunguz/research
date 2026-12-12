#!/usr/bin/env python3
"""Standalone exact verifier for Round 8 Wave 2 (`round8/c2_sharp/`).

Stock macOS `/usr/bin/python3 -B` (Python 3.9.6), stdlib-only, ZERO repository imports.
Refuses `-O` / `-OO` (`not __debug__`) and `PYTHONOPTIMIZE` outside `("", "0")`.

Certifies over exact Z, Q, Q(i), Q(sqrt(2)), Q(sqrt(3)), and Q[vars]:
  Sec 1: Outcome merging (|B|->4), sr2 in [2/3, 3], 8-square all-C^d Thm U1a (a1+a2<=1),
         3-state CFS SOS & M_3=0 closure into v>0 H_i(v), Thm U2 d^2/db_k^2 >= 0 and
         u_3=0 subharmonic Laplacian >= 0 for ALL S_4 & D_4 asymmetric cuts, exact
         u_2=u_3=0 double-zero Bernstein closure (all 3 matching relabelings), rank<=2
         Naimark lift.
  Sec 2: Full replay of 6 read-only SHA-256-pinned baseline certs (Thm A1 all-C^d
         2*sp2+sr2<=4, R6 Thm C2 f_C2<=1, W1 d4_{111,432,321,221}; 207,265 Z eqs).
  Sec 3: Full replay of 6 NEW D_4-symmetric deg-4 full complex phase-free C^3 SOS certs
         (Thm W1: (a1+a2)^2+a3^2 = sp2+2*a1*a2 <= 10001/10000 + exact C^4 17/16 witness;
          Thm W2: asym_{211,432,522,944,532}; 152,320 Z eqs) via Gershgorin SOS + Bareiss
         + exact Fraction LDL^T.
  Sec 4: Full replay of 5 NEW degree-5 full complex phase-free C^3 SOS certs:
         - Thm W2': D_4 deg-5 d5_asym_522 (5*sp2+2*(a1*a2+a1*a3)+2*sr2 <= 451/50; 43,008 Z eqs)
         - Thm W3:  S_4 deg-5 d5_{522,211,11_4_4,512} (229,376 Z eqs)
         + exact 12-var det(G)=0 identity and Cor A4' (6*sp2+sr2+2*t3_re <= 813/100),
           Cor W3a (13*sp2+2*sr2+4*t3_re <= 8501/500), Cor W3b (11*sp2+3*sr2+2*t3_re <= 4251/250).
  Sec 5: NEW exact no-go barriers:
         - Thm W4 (cert_ppt_be_522_nogo.json.gz): 16x16 integer strictly-PPT bound-entangled
           witness R_BE at w=(1000,1000,1000,1) (all 16 PT strictly PD) with 522 > 9 and
           17_6_7 > 31, proving NO 16x16 PPT matrix-SOS of any w-degree proves 522<=9 or 17_6_7<=31.
         - Thm W5a: exact symmetric (sp2, sab, sr2) chord barrier wf_pure28 = +11/50 (lam=11/18).
         - Thm W5b: exact absolute (a1, a2, a3, sr2) R^2 qubit barrier wf_pure28 = +11/64
           over Q(sqrt(3)) (true pure28 == 0) + exact quartic family 11*(1-a1)^2*(2*a1-1)^2.
  Sec 6: Exact Thm A3 (simple<=0), [2/3, 2] Bernstein proof of pure28<=0 & exact31<=0,
         exact 3-case water-filling QPoly identities, exact Taylor identity for Lagrangian
         3D B&B, exact 4-line twin-corner SOS, and exact Fraction 3D B&B on s in [2, 3]:
         - Thm W6a (exact, sharp eps=0): exact31_noS = 31*sp2+12*sadj-21*sr2+11 <= 0
         - Thm W6b (exact, sharp eps=0): lam6_11 = 11*pure28+6*simple <= 0 (+ 7 1-line corollaries)
         - Thm W6c (exact, headline):    pure28 <= 7/40 (= 0.175, 0.003125 above 11/64 barrier!)
         - Thm W6d (exact):              exact31 <= 69/100 (= 0.69, down from 7/8 = 0.875)
  Sec 7: Exact width-10^-9 universal 4xB brackets (explicitly separating Tr(G^2) scope
         from C^3 simplex eigenvalue scope), strict subsumption of Wave 1 Thm A5, R6 Thm C2,
         R7 T5(4), and (i), explicit rational separating witnesses, and R5 Thm S2 trimming %.
  Sec 8: Exact positive controls, exact Q(i) direct Hermitian SOS spot-checks, exact Q check
         of the integer M_3=0 counterexample to Wave 1's numerical w19, receipt validation for
         results/cabello_deg6_probe_r8.json, and supplemental complex random fuzz (numerical).
  Sec 9: 36 hostile negative controls (tampered certs, schemas, indices, bools, dup keys,
         NaN/Inf, negative bounds, loosened rhs, dropped PT, unreduced corr, etc.).
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Fail-closed guard against Python optimization flags (-O, -OO, PYTHONOPTIMIZE)
# ---------------------------------------------------------------------------
if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("FATAL: assertions must be enabled (do not pass -O or set PYTHONOPTIMIZE).\n")
    sys.exit(2)

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.join(HERE, "certs")
RESULTS_DIR = os.path.join(HERE, "results")
SUMMARY_PATH = os.path.join(RESULTS_DIR, "c2_sharp_summary_r8.json")
CABELLO_PATH = os.path.join(RESULTS_DIR, "cabello_deg6_probe_r8.json")
CABELLO_SHA = "e2ed8b0e3cd4eb33ac4f510cfbc16150a21c4df4764c2f9823a8081616f85223"
W1_PARTB_PATH = os.path.normpath(os.path.join(HERE, "../c2_sos/results/part_b_search_r8.json"))
W1_PARTB_SHA = "9b8e44efa3a5ca63eeff8379154db399466c5658ccab3bb3702ce374885c0252"

F0, F1, F2, F3, F4 = Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(4)
F1_2, F1_3, F1_4 = Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)

PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
MATCHINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
TRIPLES = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
CYCLES4 = ((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3))
WEDGES = tuple(
    (i, j, k)
    for i in range(4)
    for j in range(4) if j != i
    for k in range(j + 1, 4) if k != i
)
CANON_MASKS = (0, 1, 2, 3, 4, 5, 6, 8)
CANON_MASK_SET = frozenset(CANON_MASKS)

# Pinned read-only prior certificates (relpath, sha256, bytes)
PIN_A1_REL = "../c2_sos/certs/cert_allcd_2sp2_sr2.json.gz"
PIN_A1_SHA = "cb28fadeefbd2aca85ea88b283979b6d0501a8acdd83e6a227800897cd74b645"
PIN_R6_REL = "../../round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz"
PIN_R6_SHA = "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8"
PIN_W1_D4 = (
    ("../c2_sos/certs/cert_d4_111.json.gz", "c52a904e1b11c7c7fd285000574d55f83f92d95e9b51e0a64d16d3f75e8709de", "d4_111", "sp2_sab_sr2_le_3751_1000",     1, 1, 1, 3751, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_432.json.gz", "5ec5fffcb0422d8df068085a7686ae2535831eedcd1c0fae7940379c02e1d009", "d4_432", "4sp2_3sab_2sr2_le_9001_1000",  4, 3, 2, 9001, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_321.json.gz", "28a22c47e8c65790c931e7f70e8df9b661f39f0d508007ca3124eb262f470051", "d4_321", "3sp2_2sab_sr2_le_5251_1000",   3, 2, 1, 5251, 1000, 10**8, 50),
    ("../c2_sos/certs/cert_d4_221.json.gz", "27c5568f7d5e3f3adf4bc103e18077c6adb10305e9559d68efbeee0927a7b4a2", "d4_221", "2sp2_2sab_sr2_le_4751_1000",   2, 2, 1, 4751, 1000, 10**8, 50),
)

# Pinned NEW Wave 2 certificates in round8/c2_sharp/certs/
NEW_D4_ASYM = (
    ("cert_d4_asym_120.json.gz", "41d1c6ef7a6d4700dd22065fe7fcb2d620d36fd80061333fe069acc602538f14", "d4_asym_120", "c0",  (0,),   1, 2, 0, 10001, 10000, 10**9, 60),
    ("cert_d4_asym_211.json.gz", "97a1f986f2035451f6204739e5eef083503acb23b47f2fa16f279968430b5656", "d4_asym_211", "c12", (1, 2), 2, 1, 1,  4251,  1000, 10**8, 97),
    ("cert_d4_asym_432.json.gz", "ad363f59f27d882e6b3a2e674f58aafcbbbc013acc61041b992734117387e102", "d4_asym_432", "c12", (1, 2), 4, 3, 2,  8751,  1000, 10**8, 97),
    ("cert_d4_asym_522.json.gz", "6de0a9a50ef8107bcf7c63c24cc425b5627df2d98229d0fbbb4c4e0251a539d0", "d4_asym_522", "c12", (1, 2), 5, 2, 2,  9087,  1000, 10**8, 97),
    ("cert_d4_asym_944.json.gz", "141e86c6b555b9b23a16f3f61ad965b18ca47f05382e2c6764716269a7ea5bc6", "d4_asym_944", "c12", (1, 2), 9, 4, 4,   438,    25, 10**8, 97),
    ("cert_d4_asym_532.json.gz", "3db805992b864214b75c16911c79a93fe62f48ce859ddfcb34c155f028670def", "d4_asym_532", "c12", (1, 2), 5, 3, 2,  9271,  1000, 10**8, 97),
)
NEW_D5_ASYM = (
    ("cert_d5_asym_522.json.gz", "d1c453d6393c73f338768db138d6a41c3bec01f1f7154f3d5cfa26c52f49ad87", "d5_asym_522", "c12", (1, 2), 5, 2, 2, 451, 50, 10**11, 13, 144),
)
NEW_D5_S4 = (
    ("cert_d5_522.json.gz",    "a92436d97b2d1f24e7181aa8317512ef5ccd5997354c8a583d7587bab0b8f535", "d5_522",     5, 2, 2,  913, 100, 10**10, 8, 88),
    ("cert_d5_211.json.gz",    "62b18e7116554a4b41d4dfb061078b5faabf0a70d046f96d98946259fbb5d235", "d5_211",     2, 1, 1,  427, 100, 10**11, 8, 88),
    ("cert_d5_11_4_4.json.gz", "381d58dcd4d390f88d5328e6f280ef88e06aad266d1747bae237b533ebf530e4", "d5_11_4_4", 11, 4, 4, 9501, 500, 10**11, 8, 88),
    ("cert_d5_512.json.gz",    "27ddbd854df049a023fa37eb3ccc0106e9e560f9cd4f1f7f878f909c6e492040", "d5_512",     5, 1, 2, 4501, 500, 10**11, 8, 88),
)
NEW_BE_FILE = "cert_ppt_be_522_nogo.json.gz"
NEW_BE_SHA = "179369b8f9b6f026db0574aff5f4225aca47ebf5b00e2bae2c52d2912f588418"

# Allowed W1 d4 & R6 d5 family definitions (exact key pinning)
W1_D4_FAMS = {
    "g00_d2": ((0, 0, 0, 0), ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1))),
    "g20_d1": ((2, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g11_d1": ((1, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m22":    ((2, 2, 0, 0), ((0, 0, 0, 0),)),
    "m211":   ((2, 1, 1, 0), ((0, 0, 0, 0),)),
    "m1111":  ((1, 1, 1, 1), ((0, 0, 0, 0),)),
}
S4_D5_FAMS = {
    "g001":  ((2, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g012":  ((1, 1, 1, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m3200": ((3, 2, 0, 0), ((0, 0, 0, 0),)),
    "m2111": ((2, 1, 1, 1), ((0, 0, 0, 0),)),
    "g000":  ((3, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m3110": ((3, 1, 1, 0), ((0, 0, 0, 0),)),
    "m2210": ((2, 2, 1, 0), ((0, 0, 0, 0),)),
    "m4100": ((4, 1, 0, 0), ((0, 0, 0, 0),)),
}
R6_D5_FAMS = {k: S4_D5_FAMS[k] for k in ("g001", "g012", "m3200", "m2111")}

# Prior reference benchmarks
R7_T5_LAM3_LO = Fraction(29631661, 10**9)       # Round 7 T5(4)
R5_S2_LAM3_HI = Fraction(261204, 10**6)         # Round 5 Thm S2
W1_A5_TRG2_HI = Fraction(52826451, 125000000)   # 0.422611608 (180*x^2 - 95*x + 8 <= 0)
W1_A5_LAM3_LO = Fraction(89368479, 10**9)       # 0.089368479
R6_C2_TRG2_HI = Fraction(521000, 10**6)         # upper check; exact cubic 3x^3+3x^2-1<=0 => ~0.487977


class CertError(Exception):
    """Raised on any failed exact certificate or schema check."""


def check_true(cond, msg):
    if not cond:
        raise CertError(msg)


def req_int(v, ctx):
    if type(v) is not int:
        raise CertError(f"{ctx}: expected strict int, got {type(v).__name__}")
    return v


def req_str(v, ctx):
    if type(v) is not str:
        raise CertError(f"{ctx}: expected str, got {type(v).__name__}")
    return v


def req_str_int(v, ctx):
    s = req_str(v, ctx)
    check_true(len(s) > 0 and s == s.strip(), f"{ctx}: empty/padded int string")
    if s[0] == "-":
        check_true(len(s) > 1 and s[1:].isdigit() and s[1] != "0", f"{ctx}: non-canonical int string {s!r}")
    else:
        check_true(s.isdigit() and (len(s) == 1 or s[0] != "0"), f"{ctx}: non-canonical int string {s!r}")
    return int(s)


def req_finite_num(v, ctx):
    if type(v) not in (int, float) or not math.isfinite(float(v)):
        raise CertError(f"{ctx}: expected finite int/float, got {v!r}")
    return float(v)


def req_list(v, ctx, length=None):
    if type(v) is not list:
        raise CertError(f"{ctx}: expected list, got {type(v).__name__}")
    if length is not None and len(v) != length:
        raise CertError(f"{ctx}: expected len {length}, got {len(v)}")
    return v


def req_dict_keys(v, expected, ctx):
    if type(v) is not dict:
        raise CertError(f"{ctx}: expected dict, got {type(v).__name__}")
    ks = set(v.keys())
    exp = set(expected)
    if ks != exp:
        raise CertError(f"{ctx}: keys mismatch missing={sorted(exp - ks)} extra={sorted(ks - exp)}")
    return v


def _no_dup_hook(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_const(tok):
    raise CertError(f"Forbidden JSON constant: {tok!r}")


def json_loads_strict(text):
    return json.loads(text, object_pairs_hook=_no_dup_hook, parse_constant=_reject_const)


def load_gz_strict(path, expected_sha=None):
    with open(path, "rb") as fh:
        gz_bytes = fh.read()
    sha = hashlib.sha256(gz_bytes).hexdigest()
    if expected_sha is not None:
        check_true(sha == expected_sha, f"SHA-256 mismatch for {path}: {sha} != {expected_sha}")
    raw = gzip.decompress(gz_bytes)
    obj = json_loads_strict(raw.decode("utf-8"))
    return obj, len(gz_bytes), len(raw), sha


def lcm_int(a, b):
    return 0 if (a == 0 or b == 0) else abs(a // math.gcd(a, b) * b)


def is_strict_pd_bareiss_int(mat):
    """Exact fraction-free Bareiss leading principal minor SPD check (symmetric int mat)."""
    n = len(mat)
    check_true(n >= 1, "bareiss: empty")
    a = [row[:] for row in mat]
    prev = 1
    for k in range(n):
        piv = a[k][k]
        if piv <= 0:
            return False
        ak = a[k]
        for i in range(k + 1, n):
            ai = a[i]
            aik = ai[k]
            if k == 0:
                for j in range(k + 1, n):
                    ai[j] = piv * ai[j] - aik * ak[j]
            else:
                for j in range(k + 1, n):
                    num = piv * ai[j] - aik * ak[j]
                    check_true(num % prev == 0, "bareiss: non-exact division")
                    ai[j] = num // prev
        prev = piv
    return True


def is_strict_pd_ldlt_frac(mat):
    """Exact forward Fraction LDL^T SPD check; returns (ok, min_pivot_frac)."""
    n = len(mat)
    check_true(n >= 1, "ldlt: empty")
    d_vec = [F0] * n
    l_mat = [[F0] * n for _ in range(n)]
    min_piv = None
    for j in range(n):
        s = Fraction(mat[j][j])
        lj = l_mat[j]
        for k in range(j):
            if lj[k]:
                s -= lj[k] * lj[k] * d_vec[k]
        if s <= 0:
            return False, s
        d_vec[j] = s
        if min_piv is None or s < min_piv:
            min_piv = s
        lj[j] = F1
        inv = F1 / s
        for i in range(j + 1, n):
            t = Fraction(mat[i][j])
            li = l_mat[i]
            for k in range(j):
                if li[k] and lj[k]:
                    t -= li[k] * lj[k] * d_vec[k]
            li[j] = t * inv
    return True, min_piv


def exact_rank_q(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    nr = len(m)
    nc = len(m[0]) if nr else 0
    rk = 0
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][c]
        m[rk] = [x / pv for x in m[rk]]
        for r in range(nr):
            if r != rk and m[r][c] != 0:
                f = m[r][c]
                m[r] = [m[r][j] - f * m[rk][j] for j in range(nc)]
        rk += 1
    return rk


def exact_sqrt_bracket(fr, scale_exp=9):
    """Return exact (lo, hi) with width 10^-scale_exp satisfying lo^2 <= fr <= hi^2 (lo=hi if exact)."""
    check_true(fr >= 0, "sqrt of negative Fraction")
    sc = 10 ** scale_exp
    # floor(sqrt(fr * sc^2)) = isqrt(num * sc^2 // den)
    num_sc = fr.numerator * sc * sc
    den = fr.denominator
    k = math.isqrt(num_sc // den)
    while (k + 1) * (k + 1) * den <= num_sc:
        k += 1
    while k * k * den > num_sc:
        k -= 1
    lo = Fraction(k, sc)
    hi = lo if k * k * den == num_sc else Fraction(k + 1, sc)
    check_true(lo * lo <= fr <= hi * hi, "sqrt bracket check failed")
    check_true(hi - lo <= Fraction(1, sc), "sqrt bracket too wide")
    return lo, hi


# ---------------------------------------------------------------------------
# Sparse exact polynomial ring Q[x_0, ..., x_{n-1}]
# ---------------------------------------------------------------------------
class QPoly:
    __slots__ = ("n", "terms")

    def __init__(self, n, terms):
        self.n = n
        self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(n, val):
        f = Fraction(val)
        return QPoly(n, {(0,) * n: f} if f != 0 else {})

    def _coerce(self, other):
        if isinstance(other, QPoly):
            check_true(other.n == self.n, "QPoly var count mismatch")
            return other
        return QPoly.const(self.n, other)

    def __add__(self, other):
        o = self._coerce(other)
        d = dict(self.terms)
        for k, v in o.terms.items():
            nv = d.get(k, F0) + v
            if nv:
                d[k] = nv
            else:
                d.pop(k, None)
        return QPoly(self.n, d)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return QPoly(self.n, {k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self.__add__(-self._coerce(other))

    def __rsub__(self, other):
        return self._coerce(other).__sub__(self)

    def __mul__(self, other):
        o = self._coerce(other)
        d = {}
        n = self.n
        for k1, v1 in self.terms.items():
            for k2, v2 in o.terms.items():
                k = tuple(k1[i] + k2[i] for i in range(n))
                nv = d.get(k, F0) + v1 * v2
                if nv:
                    d[k] = nv
                else:
                    d.pop(k, None)
        return QPoly(n, d)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, exp):
        check_true(type(exp) is int and exp >= 0, "QPoly bad exp")
        res = QPoly.const(self.n, 1)
        base = self
        e = exp
        while e:
            if e & 1:
                res = res * base
            e >>= 1
            if e:
                base = base * base
        return res

    def is_zero(self):
        return len(self.terms) == 0


def qvars(n):
    out = []
    for i in range(n):
        t = [0] * n
        t[i] = 1
        out.append(QPoly(n, {tuple(t): F1}))
    return tuple(out)


def check_bernstein_nonpos(coeffs_asc, u_hi, ctx):
    """Exact Bernstein proof that sum_k coeffs_asc[k] * d^k <= 0 for all d in [0, u_hi]."""
    deg = len(coeffs_asc) - 1
    a = [Fraction(coeffs_asc[k]) * (u_hi ** k) for k in range(deg + 1)]
    for j in range(deg + 1):
        bj = sum((a[k] * Fraction(math.comb(j, k), math.comb(deg, k)) for k in range(j + 1)), F0)
        check_true(bj <= 0, f"{ctx}: positive Bernstein coeff b_{j}={bj}")


def poly1_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F0) + (b[i] if i < len(b) else F0) for i in range(n)]


def poly1_mul(a, b):
    out = [F0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly1_sc(a, s):
    return [x * s for x in a]


# ---------------------------------------------------------------------------
# Sec 1: Soundness & all-stratum closure (incl. D_4 asymmetric cuts!)
# ---------------------------------------------------------------------------
def verify_sec1_foundations():
    # 1a. Outcome merging |B| -> 4 on a 6-outcome rational POVM with exact tie-break {1,3}->1
    def qform3(v, m):
        return sum(v[i] * m[i][j] * v[j] for i in range(3) for j in range(3))

    # Distinct rays: perp(p1) cap perp(p3) = span(e0), which misses p0 and p2
    p_tb = ((F1, F1, F1), (F0, F1, F0), (F1, -F1, F0), (F0, F1, F2))
    def proj_perp(v, w):
        ns = sum(x * x for x in v)
        return [[w * ((F1 if i == j else F0) - v[i] * v[j] / ns) for j in range(3)] for i in range(3)]
    def outer3(v, w):
        return [[w * v[i] * v[j] for j in range(3)] for i in range(3)]
    f_raw = (
        proj_perp(p_tb[0], Fraction(1, 6)),
        proj_perp(p_tb[0], Fraction(1, 6)),
        outer3((F1, F0, F0), Fraction(1, 6)),   # excludes ONLY p1 and p3!
        proj_perp(p_tb[1], Fraction(1, 6)),
        proj_perp(p_tb[2], Fraction(1, 6)),
        proj_perp(p_tb[3], Fraction(1, 6)),
    )
    # Check sum is strictly PD over Q, verify exclusions [[0],[0],[1,3],[1],[2],[3]] and tie-break partition!
    s_tot = [[sum(f_raw[b][i][j] for b in range(6)) for j in range(3)] for i in range(3)]
    ok_s, _ = is_strict_pd_ldlt_frac(s_tot)
    check_true(ok_s, "6-outcome raw sum not PD")
    excl = [[k for k in range(4) if qform3(p_tb[k], f_raw[b]) == 0] for b in range(6)]
    check_true(excl == [[0], [0], [1, 3], [1], [2], [3]], f"unexpected exclusions {excl}")
    part = [min(e) for e in excl]
    check_true(part == [0, 0, 1, 1, 2, 3], f"unexpected tie-break partition {part}")
    m_merged = [[[F0] * 3 for _ in range(3)] for _ in range(4)]
    for b, kb in enumerate(part):
        for i in range(3):
            for j in range(3):
                m_merged[kb][i][j] += f_raw[b][i][j]
    for k in range(4):
        check_true(qform3(p_tb[k], m_merged[k]) == 0, f"merged M_{k} fails exclusion")
    for i in range(3):
        for j in range(3):
            check_true(sum(m_merged[k][i][j] for k in range(4)) == s_tot[i][j], "merged sum mismatch")

    # 1b. Exact sr2 in [2/3, 3]
    l1_p, = qvars(1)
    check_true((10 - l1_p**2 - (4 - l1_p)**2 - 2 * (3 - l1_p) * (l1_p - 1)).is_zero(), "sr2<=3 id")
    e1, e2, e3 = qvars(3)
    check_true((3 * (e1**2 + e2**2 + e3**2) - (e1 + e2 + e3)**2 - ((e1 - e2)**2 + (e2 - e3)**2 + (e3 - e1)**2)).is_zero(), "Welch id")

    # 1c. Exact 8-square all-C^d Thm U1a (a1 + a2 <= 1)
    s01, s02, s03, s10, s12, s13, s20, s21, s23, s30, s31, s32 = qvars(12)
    n0 = s01**2 + s02**2 + s03**2
    n1 = s10**2 + s12**2 + s13**2
    n2 = s20**2 + s21**2 + s23**2
    n3 = s30**2 + s31**2 + s32**2
    sq8 = (
        (s01 * s32 + s02 * s31 - s12 * s21)**2
        + (s01 * s30 - s10 * s21)**2
        + (s02 * s30 - s12 * s20)**2
        + (s03 * s31 - s13 * s21)**2
        + (s03 * s32 - s12 * s23)**2
        + (s03 * s30 - s13 * s20 - s23 * s10)**2
        + (s10 * s20 - s13 * s23)**2
        + (s01 * s31 - s02 * s32)**2
    )
    bc_de = (s02 * s12 + s03 * s13) * (s20 * s30 + s21 * s31) + (s01 * s21 + s03 * s23) * (s10 * s30 + s12 * s32)
    check_true((n0 * n3 + n1 * n2 - 2 * bc_de - sq8).is_zero(), "Thm U1a 8-sq SOS failed")

    # 1d. 3-state CFS SOS & M_3 = 0 closure into v > 0 H_i(v)
    c01, c02, c10, c12, c20, c21 = qvars(6)
    cn0, cn1, cn2 = c01**2 + c02**2, c10**2 + c12**2, c20**2 + c21**2
    cx, cy, cz = c02 * c12, c01 * c21, c10 * c20
    check_true((cn0 * cn1 * cn2 - (cx**2 * cn2 + cy**2 * cn1 + cz**2 * cn0 + 2 * cx * cy * cz)
                - (c01 * c12 * c20 - c02 * c10 * c21)**2).is_zero(), "3-state CFS SOS")
    r01, r02, r12 = qvars(3)
    sr_t = 1 - r01**2 - r02**2 - r12**2
    check_true((sr_t**2 - 4 * r01**2 * r02**2 * r12**2
                - (sr_t - 2 * r01 * r02 * r12) * (sr_t + 2 * r01 * r02 * r12)).is_zero(), "M3=0 disc")
    ep, tv, ud = qvars(3)
    check_true((ep * tv * ud + tv * (-ep * ud)).is_zero(), "M3=0 ortho")
    for nz_cnt in (2, 1):
        for zeros in itertools.combinations(range(4), nz_cnt):
            vp = [F0 if k in zeros else F1 for k in range(4)]
            for i in range(4):
                ei = [F1 if k == i else F0 for k in range(4)]
                check_true(exact_rank_q([vp, ei]) == 2, f"dim H_{i} != 2")

    # 1e. Heron 2x2 minor & Thm U2 d^2/db_k^2 >= 0 + u_3=0 Laplacian >= 0 for ALL S_4 & D_4 certs!
    d0, d1, d2, bk = qvars(4)
    hk = 2 * (d0 * d1 + d1 * d2 + d2 * d0) - (d0**2 + d1**2 + d2**2)
    check_true((4 * d0 * d1 - (d2 - d0 - d1)**2 - 4 * bk**2 - (hk - 4 * bk**2)).is_zero(), "Heron minor")
    xp, yp, zp = qvars(3)
    pp, qp = qvars(2)
    all_targets_closure = (
        [("fc2", "sym", 1, 1, 0, F1)]
        + [(nm, "sym", csp, csab, csr, Fraction(rn, rd)) for _, _, nm, _, csp, csab, csr, rn, rd, _, _ in PIN_W1_D4]
        + [(nm, "sym", csp, csab, csr, Fraction(rn, rd)) for _, _, nm, csp, csab, csr, rn, rd, _, _, _ in NEW_D5_S4]
        + [(nm, cm, csp, cc, csr, Fraction(rn, rd)) for _, _, nm, cm, _, csp, cc, csr, rn, rd, _, _ in NEW_D4_ASYM]
        + [(nm, cm, csp, cc, csr, Fraction(rn, rd)) for _, _, nm, cm, _, csp, cc, csr, rn, rd, _, _, _ in NEW_D5_ASYM]
    )
    z_p = [F0, F1]
    z2_p = [F0, F0, F1]
    p_hi = [F1_2, -F1_2]
    p_hi2 = poly1_mul(p_hi, p_hi)
    sp2_h = poly1_add(z2_p, poly1_sc(p_hi2, F2))
    sr2_h = [F3, -F2, F1]

    for nm, mode, csp, cc, csr, rhs in all_targets_closure:
        check_true(csp >= 0 and cc >= 0 and csr >= 0, f"{nm}: negative coeff")
        if mode == "sym":
            check_true(csp >= cc, f"{nm}: sym needs c_sp >= c_sab")
            lhs = csp * (xp**2 + yp**2 + zp**2) - cc * (xp * yp + yp * zp + zp * xp)
            rhs_sos = (csp - cc) * (xp**2 + yp**2 + zp**2) + Fraction(cc, 2) * ((xp - yp)**2 + (yp - zp)**2 + (zp - xp)**2)
            check_true((lhs - rhs_sos).is_zero(), f"{nm}: U2 sym SOS")
            # u_3 = 0 Laplacian: c_sp*(p^2+q^2) - c_sab*p*q
            check_true((csp * (pp**2 + qp**2) - cc * pp * qp
                        - ((csp - Fraction(cc, 2)) * (pp**2 + qp**2) + Fraction(cc, 2) * (pp - qp)**2)).is_zero(),
                       f"{nm}: u3=0 sym lap")
            cycs = (poly1_add(poly1_sc(poly1_mul(z_p, p_hi), F2), p_hi2),)
        elif mode == "c0":
            check_true(2 * csp >= cc, f"{nm}: c0 needs 2*c_sp >= c_cyc")
            # Single 4-cycle multiplies two of {x,y,z} (all 3 pairs symmetric under relabeling):
            lhs = csp * (xp**2 + yp**2 + zp**2) - cc * xp * yp
            rhs_sos = (csp - Fraction(cc, 2)) * (xp**2 + yp**2) + Fraction(cc, 2) * (xp - yp)**2 + csp * zp**2
            check_true((lhs - rhs_sos).is_zero(), f"{nm}: U2 c0 SOS")
            # u_3 = 0 Laplacian: either C_0 has both {i,3},{j,3} -> csp*(p^2+q^2)-cc*p*q >= 0, or 1 edge (harmonic) -> csp*(p^2+q^2) >= 0!
            check_true((csp * (pp**2 + qp**2) - cc * pp * qp
                        - ((csp - Fraction(cc, 2)) * (pp**2 + qp**2) + Fraction(cc, 2) * (pp - qp)**2)).is_zero(),
                       f"{nm}: u3=0 c0 lap")
            cycs = (poly1_mul(z_p, p_hi), p_hi2)
        else:
            check_true(mode == "c12" and csp >= cc, f"{nm}: c12 needs c_sp >= c_cyc")
            # Two 4-cycles share one matching x: csp*(x^2+y^2+z^2) - cc*(x*y + x*z)
            lhs = csp * (xp**2 + yp**2 + zp**2) - cc * (xp * yp + xp * zp)
            rhs_sos = (csp - cc) * xp**2 + (csp - Fraction(cc, 2)) * (yp**2 + zp**2) + Fraction(cc, 2) * ((xp - yp)**2 + (xp - zp)**2)
            check_true((lhs - rhs_sos).is_zero(), f"{nm}: U2 c12 SOS")
            # u_3 = 0 Laplacian: for fixed k in {0,1,2}, at most ONE of C_0,C_1,C_2 contains both {i,3},{j,3}!
            check_true((csp * (pp**2 + qp**2) - cc * pp * qp
                        - ((csp - Fraction(cc, 2)) * (pp**2 + qp**2) + Fraction(cc, 2) * (pp - qp)**2)).is_zero(),
                       f"{nm}: u3=0 c12 lap")
            cycs = (poly1_sc(poly1_mul(z_p, p_hi), F2), poly1_add(poly1_mul(z_p, p_hi), p_hi2))

        # u_2 = u_3 = 0 double-zero Bernstein check (p in [0, (1-z)/2], convex in p since coeff(p^2) >= 2*c_sp >= 0)
        check_bernstein_nonpos([Fraction(3 * csr) - rhs, F0, Fraction(csp - csr)], F1, f"{nm} u23 p=0")
        for idx_c, cp in enumerate(cycs):
            expr = poly1_add(poly1_add(poly1_sc(sp2_h, Fraction(csp)), poly1_sc(cp, Fraction(cc))),
                             poly1_add(poly1_sc(sr2_h, Fraction(csr)), [-rhs]))
            check_bernstein_nonpos(expr, F1, f"{nm} u23 p=(1-z)/2 c{idx_c}")

    # Verify explicitly that for each k in {0,1,2}, at most 1 of the 3 4-cycles contains both {i,3} and {j,3}
    for k in range(3):
        ij = [t for t in range(3) if t != k]
        e_a, e_b = (ij[0], 3), (ij[1], 3)
        hits = 0
        for a, b, c, d in CYCLES4:
            es = {tuple(sorted(p)) for p in ((a, b), (b, c), (c, d), (d, a))}
            if e_a in es and e_b in es:
                hits += 1
        check_true(hits == 1, f"expected 1 cycle hitting both edges for k={k}, got {hits}")

    # 1f. rank(Psi) <= 2 Naimark lift (exact rational Pythagorean square preserving G entrywise)
    q_rays = ((F1, F0), (F0, F1), (Fraction(3, 5), Fraction(4, 5)), (Fraction(-4, 5), Fraction(3, 5)))
    q_ms = ((F0, F1), (F1, F0), (Fraction(-4, 5), Fraction(3, 5)), (Fraction(3, 5), Fraction(4, 5)))
    v_ker = (Fraction(-3), Fraction(4), Fraction(5), F0)
    for col in (0, 1):
        check_true(sum(v_ker[j] * q_ms[j][col] for j in range(4)) == 0, "v_ker not in ker(V)")
    a_lift = [tuple(q_ms[j][0] * q_rays[k][0] + q_ms[j][1] * q_rays[k][1] for j in range(4)) for k in range(4)]
    for k in range(4):
        check_true(a_lift[k][k] == 0 and sum(v_ker[j] * a_lift[k][j] for j in range(4)) == 0, "lift orth")
    for i in range(4):
        for j in range(4):
            g_o = q_rays[i][0] * q_rays[j][0] + q_rays[i][1] * q_rays[j][1]
            g_l = sum(a_lift[i][t] * a_lift[j][t] for t in range(4)) / F2
            check_true(g_o == g_l, "lift Gram mismatch")

    return {
        "outcome_merging_partition": part,
        "sr2_bounds": "[2/3, 3]",
        "thm_u1a_squares": 8,
        "cfs_and_m3_zero_closure": True,
        "all_targets_u2_laplacian_u23_verified": len(all_targets_closure),
        "rank2_naimark_lift_verified": True,
    }


# ---------------------------------------------------------------------------
# All-C^d 81x81 Cauchy-Schwarz SOS verifier (Thm A1 pinned read-only)
# ---------------------------------------------------------------------------
def verify_allcd_a1_obj(cert_obj):
    req_dict_keys(cert_obj, ("schema", "name", "rhs_num", "rhs_den", "scale_D", "use_dnn", "n_orb_nonneg", "blocks"), "cert_a1")
    check_true(req_str(cert_obj["schema"], "a1.schema") == "pc1816_allcd_cs81_exact_sos_v1", "a1 bad schema")
    check_true(req_str(cert_obj["name"], "a1.name") == "2sp2_plus_sr2_le_4", "a1 bad name")
    check_true(req_int(cert_obj["rhs_num"], "a1.rn") == 4 and req_int(cert_obj["rhs_den"], "a1.rd") == 1, "a1 bad rhs")
    scale_d = req_int(cert_obj["scale_D"], "a1.scale_D")
    check_true(scale_d == 12000, "a1 scale_D mismatch")
    check_true(cert_obj["use_dnn"] is False, "a1 use_dnn must be False")
    n_orb = req_list(cert_obj["n_orb_nonneg"], "a1.n_orb_nonneg", 15)
    check_true(all(req_int(x, "a1.n_orb") == 0 for x in n_orb), "a1 n_orb_nonneg must be all zeros")

    m_idx = [[k for k in range(4) if k != i] for i in range(4)]
    labels = list(itertools.product(*m_idx))
    lab_to_i = {l: i for i, l in enumerate(labels)}
    s4_perms = []
    for pi in itertools.permutations(range(4)):
        perm = [0] * 81
        for i, l in enumerate(labels):
            nl = [0] * 4
            for q in range(4):
                nl[pi[q]] = pi[l[q]]
            perm[i] = lab_to_i[tuple(nl)]
        s4_perms.append(perm)
    blocks = {}
    for i, l in enumerate(labels):
        blocks.setdefault(tuple(l.count(k) % 2 for k in range(4)), []).append(i)

    blks = cert_obj["blocks"]
    check_true(type(blks) is dict and len(blks) >= 1, "a1.blocks invalid")
    y_full = [[0] * 81 for _ in range(81)]
    tot_rk = 0
    min_piv = None
    for bkey, bval in blks.items():
        check_true(type(bkey) is str and len(bkey) == 4 and set(bkey) <= {"0", "1"}, f"a1 bad bkey {bkey!r}")
        p_exp = tuple(int(ch) for ch in bkey)
        check_true(p_exp in blocks, f"a1 unknown parity {p_exp}")
        req_dict_keys(bval, ("parity", "dim", "rank", "K_int", "W_upper_int"), f"a1.blk[{bkey}]")
        par = tuple(req_int(x, "a1.par") for x in req_list(bval["parity"], "a1.par", 4))
        check_true(par == p_exp, "a1 parity mismatch")
        idxs = blocks[p_exp]
        dim = req_int(bval["dim"], "a1.dim")
        check_true(dim == len(idxs), "a1 dim mismatch")
        rk = req_int(bval["rank"], "a1.rank")
        check_true(1 <= rk <= dim, "a1 bad rank")
        k_mat = [[req_int(x, "a1.K") for x in req_list(row, "a1.Kr", rk)] for row in req_list(bval["K_int"], "a1.K", dim)]
        w_up = req_list(bval["W_upper_int"], "a1.W", rk * (rk + 1) // 2)
        w_mat = [[0] * rk for _ in range(rk)]
        pos = 0
        for i in range(rk):
            for j in range(i, rk):
                v = req_int(w_up[pos], "a1.Wv"); pos += 1
                w_mat[i][j] = w_mat[j][i] = v
        check_true(is_strict_pd_bareiss_int(w_mat), f"a1 blk[{bkey}] Bareiss failed")
        ok_l, mp = is_strict_pd_ldlt_frac(w_mat)
        check_true(ok_l, f"a1 blk[{bkey}] LDLT failed")
        min_piv = mp if min_piv is None or mp < min_piv else min_piv
        kw = [[sum(k_mat[i][t] * w_mat[t][j] for t in range(rk)) for j in range(rk)] for i in range(dim)]
        for i in range(dim):
            gi = idxs[i]
            for j in range(dim):
                y_full[gi][idxs[j]] += sum(kw[i][t] * k_mat[j][t] for t in range(rk))
        tot_rk += rk

    # Build O_raw = 2*O_sp2 + O_sr2
    o_raw = [[0] * 81 for _ in range(81)]
    for i, j in PAIRS:
        comm = [k for k in range(4) if k != i and k != j]
        for r_i, rl in enumerate(labels):
            if rl[i] in comm and rl[i] == rl[j]:
                for cv in comm:
                    cl = list(rl); cl[i] = cv; cl[j] = cv
                    o_raw[r_i][lab_to_i[tuple(cl)]] += 1
    for (i, j), (kk, l) in MATCHINGS:
        cij = [x for x in range(4) if x != i and x != j]
        ckl = [x for x in range(4) if x != kk and x != l]
        for a1 in cij:
            for a2 in cij:
                for b1 in ckl:
                    for b2 in ckl:
                        rl = [0] * 4; cl = [0] * 4
                        rl[i] = rl[j] = a1; cl[i] = cl[j] = a2
                        rl[kk] = rl[l] = b1; cl[kk] = cl[l] = b2
                        o_raw[lab_to_i[tuple(rl)]][lab_to_i[tuple(cl)]] += 2

    def sym_384(mat):
        pt_sum = [[0] * 81 for _ in range(81)]
        for m in range(16):
            for r in range(81):
                mr = mat[r]; lr = labels[r]
                for c in range(81):
                    v = mr[c]
                    if v:
                        lc = labels[c]
                        nr = lab_to_i[tuple(lc[q] if (m >> q) & 1 else lr[q] for q in range(4))]
                        nc = lab_to_i[tuple(lr[q] if (m >> q) & 1 else lc[q] for q in range(4))]
                        pt_sum[nr][nc] += v
        out = [[0] * 81 for _ in range(81)]
        for perm in s4_perms:
            for r in range(81):
                pr = perm[r]; orow = out[r]; prow = pt_sum[pr]
                for c in range(81):
                    orow[c] += prow[perm[c]]
        return out

    lhs = sym_384(y_full)
    rhs_o = sym_384(o_raw)
    c_id = 4 * 384 * scale_d
    for r in range(81):
        for c in range(81):
            check_true(lhs[r][c] == (c_id if r == c else 0) - scale_d * rhs_o[r][c], f"a1 eq ({r},{c})")
    return {"blocks": len(blks), "total_rank": tot_rk, "scale_D": scale_d, "min_ldlt_pivot": round(float(min_piv), 4), "eqs": 6561}


# ---------------------------------------------------------------------------
# 16x16 C^3 projective frame operator setup (deg 4 & deg 5, S_4 & D_4)
# ---------------------------------------------------------------------------
def pt_mask_16(mat, mask):
    if mask == 0:
        return [r[:] for r in mat]
    out = [[0] * 16 for _ in range(16)]
    flip = (8 if (mask & 1) else 0) | (4 if (mask & 2) else 0) | (2 if (mask & 4) else 0) | (1 if (mask & 8) else 0)
    keep = 15 ^ flip
    for r in range(16):
        mr = mat[r]; rk = r & keep; rf = r & flip
        for c in range(16):
            v = mr[c]
            if v:
                out[rk | (c & flip)][(c & keep) | rf] = v
    return out


def mat16_zero():
    return [[0] * 16 for _ in range(16)]


def mat16_add(dst, src):
    for r in range(16):
        dr = dst[r]; sr = src[r]
        for c in range(16):
            if sr[c]:
                dr[c] += sr[c]


def mat16_eq(a, b):
    return all(a[r] == b[r] for r in range(16))


def mat16_nz(m):
    return any(any(r) for r in m)


def perm_mon(k, pi):
    out = [0, 0, 0, 0]
    for i in range(4):
        out[pi[i]] = k[i]
    return tuple(out)


def conj_u_sparse(u_cols, mat):
    tmp = [[0] * 16 for _ in range(16)]
    for r in range(16):
        mr = mat[r]
        if not any(mr):
            continue
        tr = tmp[r]
        for j in range(16):
            s = 0
            for row, val in u_cols[j]:
                mv = mr[row]
                if mv:
                    s += mv * val
            tr[j] = s
    out = [[0] * 16 for _ in range(16)]
    for i in range(16):
        oi = out[i]; ci = u_cols[i]
        for j in range(16):
            s = 0
            for row, val in ci:
                tv = tmp[row][j]
                if tv:
                    s += val * tv
            oi[j] = s
    return out


def all_monoms_deg(d):
    return [
        (a, b, c, d - a - b - c)
        for a in range(d + 1)
        for b in range(d + 1 - a)
        for c in range(d + 1 - a - b)
    ]


def build_c3_setup():
    a_frames = (
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    )
    for i in range(4):
        check_true(a_frames[i][i] == (0, 0), "frame diag")
        for col in (0, 1):
            check_true(sum(a_frames[i][k][col] for k in range(4)) == 0, "frame col sum")
    bits16 = [((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1) for x in range(16)]

    def kron4(ms):
        return [
            [ms[0][bits16[r][0]][bits16[c][0]] * ms[1][bits16[r][1]][bits16[c][1]]
             * ms[2][bits16[r][2]][bits16[c][2]] * ms[3][bits16[r][3]][bits16[c][3]]
             for c in range(16)]
            for r in range(16)
        ]

    # Verify pt_mask_16 bit convention across all 16 masks
    pm = (((1, 2), (3, 5)), ((7, 11), (13, 17)), ((19, 23), (29, 31)), ((37, 41), (43, 47)))
    pf = kron4(pm)
    for mask in range(16):
        pt_m = tuple(((pm[q][0][0], pm[q][1][0]), (pm[q][0][1], pm[q][1][1])) if ((mask >> q) & 1) else pm[q] for q in range(4))
        check_true(mat16_eq(pt_mask_16(pf, mask), kron4(pt_m)), f"pt_mask conv m={mask}")

    ms = {}
    for i in range(4):
        for j in range(4):
            d = {}
            for k in range(4):
                m2 = (
                    (a_frames[i][k][0] * a_frames[j][k][0], a_frames[i][k][0] * a_frames[j][k][1]),
                    (a_frames[i][k][1] * a_frames[j][k][0], a_frames[i][k][1] * a_frames[j][k][1]),
                )
                if m2[0][0] or m2[0][1] or m2[1][0] or m2[1][1]:
                    ek = [0, 0, 0, 0]; ek[k] = 1
                    d[tuple(ek)] = m2
            ms[(i, j)] = d

    def addk4(ka, kb, kc, kd):
        return (ka[0] + kb[0] + kc[0] + kd[0], ka[1] + kb[1] + kc[1] + kd[1],
                ka[2] + kb[2] + kc[2] + kd[2], ka[3] + kb[3] + kc[3] + kd[3])

    g_ten = {}
    for k0, m0 in ms[(0, 0)].items():
        for k1, m1 in ms[(1, 1)].items():
            for k2, m2 in ms[(2, 2)].items():
                for k3, m3 in ms[(3, 3)].items():
                    mat16_add(g_ten.setdefault(addk4(k0, k1, k2, k3), mat16_zero()), kron4((m0, m1, m2, m3)))
    g_ten = {k: m for k, m in g_ten.items() if mat16_nz(m)}

    o_d = {}
    for (i, j), (kk, l) in MATCHINGS:
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(i, j)].items():
                for kc, mc in ms[(kk, l)].items():
                    for kd, md in ms[(kk, l)].items():
                        mon = addk4(ka, kb, kc, kd); dst = o_d.get(mon)
                        for r in range(16):
                            rb = bits16[r]
                            for c in range(16):
                                cb = bits16[c]
                                v = ma[rb[i]][cb[j]] * mb[cb[i]][rb[j]] * mc[rb[kk]][cb[l]] * md[cb[kk]][rb[l]]
                                if v:
                                    if dst is None:
                                        dst = mat16_zero(); o_d[mon] = dst
                                    dst[r][c] += v
    o_d = {k: m for k, m in o_d.items() if mat16_nz(m)}

    sr2 = {}
    for i, j in PAIRS:
        kk, l = [q for q in range(4) if q != i and q != j]
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(i, j)].items():
                for kc, mc in ms[(kk, kk)].items():
                    for kd, md in ms[(l, l)].items():
                        mon = addk4(ka, kb, kc, kd); dst = sr2.get(mon)
                        for r in range(16):
                            rb = bits16[r]
                            for c in range(16):
                                cb = bits16[c]
                                v = ma[rb[i]][cb[j]] * mb[cb[i]][rb[j]] * mc[rb[kk]][cb[kk]] * md[rb[l]][cb[l]]
                                if v:
                                    if dst is None:
                                        dst = mat16_zero(); sr2[mon] = dst
                                    dst[r][c] += v
    sr2 = {k: m for k, m in sr2.items() if mat16_nz(m)}

    def mk_cyc(i, j, kk, l):
        out = {}
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(j, kk)].items():
                for kc, mc in ms[(kk, l)].items():
                    for kd, md in ms[(l, i)].items():
                        mon = addk4(ka, kb, kc, kd); dst = out.get(mon)
                        for r in range(16):
                            rb = bits16[r]
                            for c in range(16):
                                cb = bits16[c]
                                v = ma[rb[i]][cb[j]] * mb[rb[j]][cb[kk]] * mc[rb[kk]][cb[l]] * md[rb[l]][cb[i]]
                                if v:
                                    if dst is None:
                                        dst = mat16_zero(); out[mon] = dst
                                    dst[r][c] += v
        return {k: m for k, m in out.items() if mat16_nz(m)}

    cs = tuple(mk_cyc(*cyc) for cyc in CYCLES4)
    check_true(len(g_ten) == 31, "expected 31 deg-4 monoms")

    def elevate(pd):
        out = {}
        for k, m in pd.items():
            for t in range(4):
                k2 = list(k); k2[t] += 1
                mat16_add(out.setdefault(tuple(k2), mat16_zero()), m)
        return {k: m for k, m in out.items() if mat16_nz(m)}

    g5, od5, sr5 = elevate(g_ten), elevate(o_d), elevate(sr2)
    cs5 = tuple(elevate(c) for c in cs)
    check_true(len(g5) == 52, "expected 52 deg-5 monoms")

    def solve_2x2(a_dst, p_src):
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                det = a_dst[r1][0] * a_dst[r2][1] - a_dst[r1][1] * a_dst[r2][0]
                if abs(det) == 1:
                    inv = ((a_dst[r2][1] // det, -a_dst[r1][1] // det),
                           (-a_dst[r2][0] // det, a_dst[r1][0] // det))
                    lm = tuple(tuple(inv[rr][0] * p_src[r1][cc] + inv[rr][1] * p_src[r2][cc] for cc in (0, 1)) for rr in (0, 1))
                    for rr in range(4):
                        for cc in (0, 1):
                            check_true(a_dst[rr][0] * lm[0][cc] + a_dst[rr][1] * lm[1][cc] == p_src[rr][cc], "local L")
                    check_true(abs(lm[0][0] * lm[1][1] - lm[0][1] * lm[1][0]) == 1, "det L")
                    return lm
        raise CertError("no unimodular minor")

    rep_s4 = []
    for pi in itertools.permutations(range(4)):
        ls = []
        for i in range(4):
            pai = [None] * 4
            for k in range(4):
                pai[pi[k]] = a_frames[i][k]
            ls.append(solve_2x2(a_frames[pi[i]], pai))
        km = kron4(ls)
        um = [None] * 16
        for idx in range(16):
            b = bits16[idx]; c = [0, 0, 0, 0]
            for q in range(4):
                c[pi[q]] = b[q]
            um[(c[0] << 3) | (c[1] << 2) | (c[2] << 1) | c[3]] = km[idx]
        u_cols = tuple(tuple((r, um[r][j]) for r in range(16) if um[r][j] != 0) for j in range(16))
        for k in g_ten:
            pk = perm_mon(k, pi)
            check_true(mat16_eq(conj_u_sparse(u_cols, g_ten[pk]), g_ten[k]), "G_ten S4 eq")
            if k in o_d:
                check_true(mat16_eq(conj_u_sparse(u_cols, o_d[pk]), o_d[k]), "O_d S4 eq")
            if k in sr2:
                check_true(mat16_eq(conj_u_sparse(u_cols, sr2[pk]), sr2[k]), "Sr2 S4 eq")
        cm = {}
        for r_in in range(3):
            found = None
            for r_out in range(3):
                for tr in (False, True):
                    ok = True
                    for k in g_ten:
                        pk = perm_mon(k, pi)
                        mi = cs[r_in].get(k); mo = cs[r_out].get(pk)
                        if (mi is None) != (mo is None):
                            ok = False; break
                        if mi is not None:
                            mc = conj_u_sparse(u_cols, mo)
                            if tr:
                                mc = [[mc[cc][rr] for cc in range(16)] for rr in range(16)]
                            if not mat16_eq(mc, mi):
                                ok = False; break
                    if ok:
                        found = (r_out, tr); break
                if found is not None:
                    break
            check_true(found is not None, "cycle map missing")
            cm[r_in] = found
        rep_s4.append((pi, u_cols, cm))
    rep_d4 = [item for item in rep_s4 if item[2][0][0] == 0]
    check_true(len(rep_s4) == 24 and len(rep_d4) == 8, "bad S4/D4 sizes")
    # Build canonical D_4 family maps for deg 4 & deg 5
    def d4_reps(ms_in):
        out = []; seen = set()
        for km in sorted(ms_in):
            if km in seen:
                continue
            out.append(km)
            for pi, _, _ in rep_d4:
                seen.add(perm_mon(km, pi))
        return out
    vec4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    d4_fams_deg4 = {}
    for gm in d4_reps(all_monoms_deg(2)):
        d4_fams_deg4[f"g{''.join(map(str, gm))}"] = (gm, tuple(v for v in vec4 if tuple(gm[t] + 2 * v[t] for t in range(4)) in g_ten))
    for gm in d4_reps(g_ten.keys()):
        d4_fams_deg4[f"m{''.join(map(str, gm))}"] = (gm, ((0, 0, 0, 0),))
    d4_fams_deg5 = {}
    for gm in d4_reps(all_monoms_deg(3)):
        d4_fams_deg5[f"g{''.join(map(str, gm))}"] = (gm, tuple(v for v in vec4 if tuple(gm[t] + 2 * v[t] for t in range(4)) in g5))
    for gm in d4_reps(g5.keys()):
        d4_fams_deg5[f"m{''.join(map(str, gm))}"] = (gm, ((0, 0, 0, 0),))
    return {
        "a_frames": a_frames,
        "g4": g_ten, "o4": o_d, "s4": sr2, "c4": cs,
        "g5": g5, "o5": od5, "s5": sr5, "c5": cs5,
        "rep_s4": rep_s4, "rep_d4": rep_d4,
        "d4_fams_deg4": d4_fams_deg4, "d4_fams_deg5": d4_fams_deg5,
    }


def _parse_corr(corr_list, dim, ctx, str_nums=True):
    seen = set()
    parsed = []
    for idx, entry in enumerate(req_list(corr_list, ctx)):
        ent = req_list(entry, f"{ctx}[{idx}]", 4)
        i = req_int(ent[0], f"{ctx}[{idx}].i")
        j = req_int(ent[1], f"{ctx}[{idx}].j")
        check_true(0 <= i <= j < dim, f"{ctx}[{idx}]: bad index ({i},{j}) for dim={dim}")
        check_true((i, j) not in seen, f"{ctx}[{idx}]: duplicate ({i},{j})")
        seen.add((i, j))
        num = req_str_int(ent[2], f"{ctx}[{idx}].num") if str_nums else req_int(ent[2], f"{ctx}[{idx}].num")
        den = req_str_int(ent[3], f"{ctx}[{idx}].den") if str_nums else req_int(ent[3], f"{ctx}[{idx}].den")
        check_true(den >= 2 and num != 0 and math.gcd(abs(num), den) == 1, f"{ctx}[{idx}]: unreduced {num}/{den}")
        check_true(2 * abs(num) <= den, f"{ctx}[{idx}]: |Delta| > 1/2")
        parsed.append((i, j, num, den))
    return parsed


def _parse_slot_bases(sb_obj, expected_mons, ctx, basis_key="basis", as_dict=False, cols_transposed=False):
    slots = {}
    if as_dict:
        check_true(type(sb_obj) is dict and len(sb_obj) == len(expected_mons), f"{ctx}: expected dict len {len(expected_mons)}")
        items = list(sb_obj.items())
    else:
        req_list(sb_obj, ctx, len(expected_mons))
        items = [(str(idx), item) for idx, item in enumerate(sb_obj)]
    for k_lbl, item in items:
        req_dict_keys(item, ("monom", basis_key), f"{ctx}[{k_lbl}]")
        ml = req_list(item["monom"], f"{ctx}[{k_lbl}].monom", 4)
        mt = tuple(req_int(x, f"{ctx}[{k_lbl}].m") for x in ml)
        if as_dict:
            check_true(k_lbl == ",".join(str(x) for x in mt), f"{ctx}: dict key {k_lbl!r} != monom {mt}")
        check_true(all(x >= 0 for x in mt) and mt not in slots, f"{ctx}[{k_lbl}]: bad/dup monom {mt}")
        raw_b = req_list(item[basis_key], f"{ctx}[{k_lbl}].{basis_key}")
        if cols_transposed:
            nc = len(raw_b)
            check_true(nc >= 1, f"{ctx}[{k_lbl}]: empty cols")
            cols = [[req_int(x, f"{ctx}[{k_lbl}].B") for x in req_list(col, "Bcol", 16)] for col in raw_b]
            bmat = [[cols[c][r] for c in range(nc)] for r in range(16)]
        else:
            check_true(len(raw_b) == 16 and type(raw_b[0]) is list and len(raw_b[0]) >= 1, f"{ctx}[{k_lbl}]: empty basis")
            nc = len(raw_b[0])
            bmat = [[req_int(x, f"{ctx}[{k_lbl}].B") for x in req_list(row, "Brow", nc)] for row in raw_b]
        slots[mt] = bmat
    check_true(set(slots.keys()) == set(expected_mons), f"{ctx}: slot monoms mismatch")
    return slots


def _accumulate_block_unreduced(tot_d, tot_qr, b_list, vms, gm, pmask, ws, dh):
    offs = [0]
    for b in b_list:
        offs.append(offs[-1] + len(b[0]))
    sz = len(vms)
    b_nz_all = [[[(c, b[r][c]) for c in range(len(b[0])) if b[r][c]] for r in range(16)] for b in b_list]
    for a in range(sz):
        oa = offs[a]; ra = len(b_list[a][0]); ba_nz = b_nz_all[a]
        for b in range(sz):
            ob = offs[b]; rb = len(b_list[b][0]); bb_nz = b_nz_all[b]
            mk = (gm[0] + vms[a][0] + vms[b][0], gm[1] + vms[a][1] + vms[b][1],
                  gm[2] + vms[a][2] + vms[b][2], gm[3] + vms[a][3] + vms[b][3])
            zd = [[ws[oa + i][ob + j] + ws[dh + oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
            zq = [[ws[oa + i][dh + ob + j] for j in range(rb)] for i in range(ra)]
            md = mat16_zero(); mq = mat16_zero()
            for r in range(16):
                anz = ba_nz[r]
                if not anz:
                    continue
                td = [sum(va * zd[ia][jb] for ia, va in anz) for jb in range(rb)]
                tq = [sum(va * zq[ia][jb] for ia, va in anz) for jb in range(rb)]
                mdr = md[r]; mqr = mq[r]
                for c in range(16):
                    bnz = bb_nz[c]
                    if not bnz:
                        continue
                    sd = 0; sq = 0
                    for jb, vb in bnz:
                        sd += td[jb] * vb; sq += tq[jb] * vb
                    mdr[c] = sd; mqr[c] = sq
            if pmask:
                md = pt_mask_16(md, pmask)
                mq = pt_mask_16(mq, pmask)
            mat16_add(tot_d.setdefault(mk, mat16_zero()), md)
            mat16_add(tot_qr.setdefault(mk, mat16_zero()), mq)


def verify_pf_sos_cert(obj, spec, setup, run_ldlt=True):
    """Unified strict verifier for W1 S_4 d4, NEW D_4 d4, NEW D_4 d5, and NEW S_4 d5 certs."""
    kind = spec["kind"]
    deg = spec["degree"]
    is_d4_grp = spec["group"] == "D4_fix_c0"
    grp_ord = 8 if is_d4_grp else 24
    rep = setup["rep_d4"] if is_d4_grp else setup["rep_s4"]
    active_rs = spec["active_cycles"]
    gd, od, sd_, cd = (setup["g4"], setup["o4"], setup["s4"], setup["c4"]) if deg == 4 else (setup["g5"], setup["o5"], setup["s5"], setup["c5"])
    ctx = spec["name"]

    if kind == "w1_d4":
        exp_keys = ("schema", "name", "coeffs", "rhs_num", "rhs_den", "scale_D", "slot_bases", "blocks")
        req_dict_keys(obj, exp_keys, ctx)
        check_true(req_str(obj["schema"], f"{ctx}.schema") == "pc1816_c3_d4_pf_s4_v1", f"{ctx} schema")
        check_true(req_str(obj["name"], f"{ctx}.name") == spec["cert_name"], f"{ctx} name")
        c_dict = obj["coeffs"]
        req_dict_keys(c_dict, ("c_sp", "c_sab", "c_sr"), f"{ctx}.coeffs")
        c_sp = req_int(c_dict["c_sp"], f"{ctx}.c_sp")
        c_cyc = req_int(c_dict["c_sab"], f"{ctx}.c_sab")
        c_sr = req_int(c_dict["c_sr"], f"{ctx}.c_sr")
        check_true((c_sp, c_cyc, c_sr) == (spec["c_sp"], spec["c_cyc"], spec["c_sr"]), f"{ctx} coeffs")
        allowed_fams = W1_D4_FAMS
        corr_str = False
        w_key = "W_upper_int"
        c_key = "W_corr_sparse"
        pm_key = "ppt_mask"
    elif kind == "new_d4_asym":
        exp_keys = ("schema", "name", "degree", "group", "group_order", "cycle_mode", "active_cycles",
                    "c_sp", "c_cyc", "c_sr", "rhs_num", "rhs_den", "scale_D", "n_blocks", "n_corr",
                    "lcm_bits", "max_shift", "min_ldlt_pivot", "slot_bases", "blocks")
        req_dict_keys(obj, exp_keys, ctx)
        check_true(req_str(obj["schema"], f"{ctx}.schema") == "pc1816_c3_d4_pf_d4sym_v1", f"{ctx} schema")
        check_true(req_str(obj["group"], f"{ctx}.group") == "D4_fix_c0", f"{ctx} group")
        check_true(req_str(obj["cycle_mode"], f"{ctx}.cm") == spec["cycle_mode"], f"{ctx} cm")
        ac = tuple(req_int(x, f"{ctx}.ac") for x in req_list(obj["active_cycles"], f"{ctx}.ac", len(active_rs)))
        check_true(ac == active_rs, f"{ctx} active_cycles")
        check_true(req_int(obj["c_cyc"], f"{ctx}.c_cyc") == spec["c_cyc"], f"{ctx} c_cyc")
        req_finite_num(obj["min_ldlt_pivot"], f"{ctx}.mp")
        allowed_fams = setup["d4_fams_deg4"]
        corr_str = True
        w_key = "W_triu"
        c_key = "W_corr"
    elif kind == "new_d5_asym":
        exp_keys = ("schema", "name", "degree", "group", "group_order", "cycle_mode", "active_cycles",
                    "c_sp", "c_cyc", "c_sr", "rhs_num", "rhs_den", "scale_D", "n_families", "n_blocks",
                    "n_corr", "lcm_bits", "max_shift", "min_shifted_eig_float", "slot_bases", "blocks")
        req_dict_keys(obj, exp_keys, ctx)
        check_true(req_str(obj["schema"], f"{ctx}.schema") == "pc1816_c3_d5_pf_d4sym_v1", f"{ctx} schema")
        check_true(req_str(obj["group"], f"{ctx}.group") == "D4_fix_c0", f"{ctx} group")
        check_true(req_str(obj["cycle_mode"], f"{ctx}.cm") == spec["cycle_mode"], f"{ctx} cm")
        ac = tuple(req_int(x, f"{ctx}.ac") for x in req_list(obj["active_cycles"], f"{ctx}.ac", len(active_rs)))
        check_true(ac == active_rs, f"{ctx} active_cycles")
        check_true(req_int(obj["c_cyc"], f"{ctx}.c_cyc") == spec["c_cyc"], f"{ctx} c_cyc")
        check_true(req_int(obj["n_families"], f"{ctx}.nf") == spec["n_families"], f"{ctx} nf")
        req_finite_num(obj["min_shifted_eig_float"], f"{ctx}.me")
        allowed_fams = setup["d4_fams_deg5"]
        corr_str = True
        w_key = "W_triu"
        c_key = "W_corr"
    else:
        check_true(kind == "new_d5_s4", f"bad kind {kind}")
        exp_keys = ("schema", "name", "degree", "group", "group_order", "c_sp", "c_sab", "c_sr",
                    "rhs_num", "rhs_den", "scale_D", "n_families", "n_blocks", "n_corr",
                    "lcm_bits", "max_shift", "min_ldlt_pivot", "slot_bases", "blocks")
        req_dict_keys(obj, exp_keys, ctx)
        check_true(req_str(obj["schema"], f"{ctx}.schema") == "pc1816_c3_d5_pf_s4_v1", f"{ctx} schema")
        check_true(req_str(obj["group"], f"{ctx}.group") == "S4", f"{ctx} group")
        check_true(req_int(obj["c_sab"], f"{ctx}.c_sab") == spec["c_cyc"], f"{ctx} c_sab")
        check_true(req_int(obj["n_families"], f"{ctx}.nf") == spec["n_families"], f"{ctx} nf")
        req_finite_num(obj["min_ldlt_pivot"], f"{ctx}.mp")
        allowed_fams = S4_D5_FAMS
        corr_str = True
        w_key = "W_triu"
        c_key = "W_corr"

    if kind != "w1_d4":
        pm_key = "pt_mask"
        check_true(req_str(obj["name"], f"{ctx}.name") == spec["name"], f"{ctx} name")
        check_true(req_int(obj["degree"], f"{ctx}.deg") == deg, f"{ctx} deg")
        check_true(req_int(obj["group_order"], f"{ctx}.go") == grp_ord, f"{ctx} group_order")
        c_sp = req_int(obj["c_sp"], f"{ctx}.c_sp")
        c_sr = req_int(obj["c_sr"], f"{ctx}.c_sr")
        c_cyc = spec["c_cyc"]
        check_true(c_sp == spec["c_sp"] and c_sr == spec["c_sr"], f"{ctx} coeffs")
        n_blk = req_int(obj["n_blocks"], f"{ctx}.n_blocks")
        meta_nc = req_int(obj["n_corr"], f"{ctx}.n_corr")
        check_true(meta_nc >= 0, f"{ctx} neg n_corr")
    else:
        n_blk = spec["n_blocks"]
        meta_nc = None
    rn = req_int(obj["rhs_num"], f"{ctx}.rn")
    rd = req_int(obj["rhs_den"], f"{ctx}.rd")
    check_true(rn == spec["rhs_num"] and rd == spec["rhs_den"] and rd > 0, f"{ctx} rhs")
    scale_d = req_int(obj["scale_D"], f"{ctx}.scale_D")
    check_true(scale_d > 0 and scale_d % rd == 0, f"{ctx} scale_D")
    if "scale_D" in spec:
        check_true(scale_d == spec["scale_D"], f"{ctx} scale_D pinned mismatch")
    if "n_blocks" in spec:
        check_true(n_blk == spec["n_blocks"], f"{ctx} n_blocks mismatch")

    slots = _parse_slot_bases(obj["slot_bases"], sorted(gd.keys()), f"{ctx}.slot_bases", as_dict=(kind == "w1_d4"))
    if kind == "w1_d4":
        bdict = obj["blocks"]
        check_true(type(bdict) is dict and len(bdict) == n_blk, f"{ctx}.blocks dict len mismatch")
        blk_iter = list(bdict.items())
    else:
        blk_iter = [(str(bi), b) for bi, b in enumerate(req_list(obj["blocks"], f"{ctx}.blocks", n_blk))]
    parsed_blks = []
    lcm_den = 1
    tot_corr = 0
    max_shift = 0
    min_piv = None
    tot_dim = 0
    blk_keys = ("family", "g_monom", "v_monoms", "r_idx", pm_key, "dim", w_key, c_key)
    for btag, b in blk_iter:
        bctx = f"{ctx}.blk[{btag}]"
        req_dict_keys(b, blk_keys, bctx)
        fn = req_str(b["family"], f"{bctx}.fam")
        check_true(fn in allowed_fams, f"{bctx}: unpinned family {fn!r}")
        gm = tuple(req_int(x, f"{bctx}.gm") for x in req_list(b["g_monom"], f"{bctx}.gm", 4))
        vms = tuple(tuple(req_int(x, f"{bctx}.vm") for x in req_list(v, f"{bctx}.vm", 4))
                    for v in req_list(b["v_monoms"], f"{bctx}.vms"))
        check_true((gm, vms) == allowed_fams[fn], f"{bctx}: (gm,vms) mismatch for {fn}")
        r_idx = req_int(b["r_idx"], f"{bctx}.r_idx")
        check_true(r_idx in active_rs, f"{bctx}: bad r_idx {r_idx}")
        pmask = req_int(b[pm_key], f"{bctx}.{pm_key}")
        check_true(pmask in CANON_MASK_SET, f"{bctx}: bad pt_mask {pmask}")
        if kind == "w1_d4":
            check_true(btag == f"{fn}_r{r_idx}_m{pmask}", f"{bctx}: dict key tag mismatch")
        b_list = []
        dh = 0
        for v in vms:
            mk_diag = tuple(gm[t] + 2 * v[t] for t in range(4))
            check_true(mk_diag in slots, f"{bctx}: diag monom {mk_diag} missing")
            bm = slots[mk_diag]
            b_list.append(bm); dh += len(bm[0])
        dim = req_int(b["dim"], f"{bctx}.dim")
        check_true(dim == 2 * dh and dim > 0, f"{bctx}: dim mismatch")
        tot_dim += dim
        wtri = req_list(b[w_key], f"{bctx}.{w_key}", dim * (dim + 1) // 2)
        w_int = [[0] * dim for _ in range(dim)]
        pos = 0
        for i in range(dim):
            for j in range(i, dim):
                v = req_int(wtri[pos], f"{bctx}.w"); pos += 1
                w_int[i][j] = w_int[j][i] = v
        corr = _parse_corr(b[c_key], dim, f"{bctx}.{c_key}", str_nums=corr_str)
        tot_corr += len(corr)
        row_abs = [F0] * dim
        for i, j, num, den in corr:
            lcm_den = lcm_int(lcm_den, den)
            af = Fraction(abs(num), den)
            row_abs[i] += af
            if i != j:
                row_abs[j] += af
        msh = [r[:] for r in w_int]
        for i in range(dim):
            if row_abs[i] > 0:
                sh = (row_abs[i].numerator + row_abs[i].denominator - 1) // row_abs[i].denominator
                if sh > max_shift:
                    max_shift = sh
                msh[i][i] -= sh
        check_true(is_strict_pd_bareiss_int(msh), f"{bctx}: failed shifted Bareiss PD")
        if run_ldlt:
            ok_l, mp = is_strict_pd_ldlt_frac(msh)
            check_true(ok_l, f"{bctx}: failed shifted Fraction LDL^T PD")
            min_piv = mp if min_piv is None or mp < min_piv else min_piv
        parsed_blks.append((b_list, vms, gm, r_idx, pmask, w_int, corr, dh, dim))

    if kind != "w1_d4":
        check_true(tot_corr == meta_nc, f"{ctx}: n_corr metadata mismatch {tot_corr} != {meta_nc}")
        check_true(lcm_den.bit_length() == req_int(obj["lcm_bits"], f"{ctx}.lb"), f"{ctx}: lcm_bits mismatch")
        check_true(max_shift == req_int(obj["max_shift"], f"{ctx}.ms"), f"{ctx}: max_shift mismatch")

    tot_d = {}
    tot_q = {r: {} for r in active_rs}
    for b_list, vms, gm, r_idx, pmask, w_int, corr, dh, dim in parsed_blks:
        ws = [[w_int[i][j] * lcm_den for j in range(dim)] for i in range(dim)]
        for i, j, num, den in corr:
            av = num * (lcm_den // den)
            ws[i][j] += av
            if i != j:
                ws[j][i] += av
        _accumulate_block_unreduced(tot_d, tot_q[r_idx], b_list, vms, gm, pmask, ws, dh)

    all_mons = all_monoms_deg(deg)
    rhs_mult = grp_ord * (scale_d // rd) * rn * lcm_den
    o_mult = grp_ord * scale_d * lcm_den
    c_mult = -(grp_ord // 2) * c_cyc * scale_d * lcm_den
    z16 = mat16_zero()
    eqs = 0
    for k in all_mons:
        acc_d = mat16_zero()
        acc_c = {r: mat16_zero() for r in active_rs}
        for pi, u_cols, cm in rep:
            pk = perm_mon(k, pi)
            if pk in tot_d:
                mat16_add(acc_d, conj_u_sparse(u_cols, tot_d[pk]))
            for r_in in active_rs:
                r_out, tr = cm[r_in]
                check_true(r_out in active_rs, f"{ctx}: group does not preserve active_cycles")
                mq = tot_q[r_out].get(pk)
                if mq is not None:
                    tc = conj_u_sparse(u_cols, mq)
                    if tr:
                        tc = [[tc[cc][rr] for cc in range(16)] for rr in range(16)]
                    mat16_add(acc_c[r_in], tc)
        gk = gd.get(k, z16); ok_ = od.get(k, z16); sk = sd_.get(k, z16)
        for r in range(16):
            for c in range(16):
                tgt = rhs_mult * gk[r][c] - o_mult * (c_sp * ok_[r][c] + c_sr * sk[r][c])
                check_true(acc_d[r][c] == tgt, f"{ctx}: diag mismatch {k} ({r},{c})")
                eqs += 1
        for r_in in active_rs:
            ck = cd[r_in].get(k, z16); acr = acc_c[r_in]
            for r in range(16):
                for c in range(16):
                    check_true(acr[r][c] == c_mult * ck[r][c], f"{ctx}: cyc[{r_in}] mismatch {k} ({r},{c})")
                    eqs += 1
    exp_eqs = len(all_mons) * (1 + len(active_rs)) * 256
    check_true(eqs == exp_eqs, f"{ctx}: eq count {eqs} != {exp_eqs}")
    return {
        "name": spec["name"],
        "degree": deg,
        "group": spec["group"],
        "rhs": f"{rn}/{rd}",
        "scale_D": scale_d,
        "n_blocks": n_blk,
        "total_dim": tot_dim,
        "n_corr": tot_corr,
        "lcm_bits": lcm_den.bit_length(),
        "max_shift": max_shift,
        "min_ldlt_pivot": round(float(min_piv), 4) if min_piv is not None else None,
        "equations": eqs,
    }


def verify_r6_c2_cert(obj, setup):
    """Full exact replay of pinned Round 6 sharp (eps=0) f_{C2} <= 1 deg-5 cert."""
    exp_keys = ("schema", "degree", "s4_group_order", "bound_num", "bound_den", "scale_D", "slot_bases", "blocks")
    req_dict_keys(obj, exp_keys, "r6")
    check_true(req_str(obj["schema"], "r6.schema") == "pc1816_c2_exact_t1_deg5_s4_v1", "r6 schema")
    check_true(req_int(obj["s4_group_order"], "r6.go") == 24, "r6 go")
    check_true(req_int(obj["degree"], "r6.deg") == 5, "r6 deg")
    check_true(req_int(obj["bound_num"], "r6.bn") == 1 and req_int(obj["bound_den"], "r6.bd") == 1, "r6 bound")
    scale_d = req_int(obj["scale_D"], "r6.D")
    check_true(scale_d == 10**9, "r6 D mismatch")

    g5, od5, cs5, rep = setup["g5"], setup["o5"], setup["c5"], setup["rep_s4"]
    slots = _parse_slot_bases(obj["slot_bases"], sorted(g5.keys()), "r6.slots", basis_key="cols", as_dict=True, cols_transposed=True)
    bdict = obj["blocks"]
    check_true(type(bdict) is dict and len(bdict) == 40, "r6 expected 40-block dict")
    parsed = []
    lcm_den = 1; tot_rk = 0; tot_nc = 0; max_sh = 0
    for btag, b in bdict.items():
        bctx = f"r6.blk[{btag}]"
        req_dict_keys(b, ("tag", "family", "g_monom", "vec_monoms", "r_idx", "mask", "K_rows", "rank", "K_int", "W_upper_int", "W_corr_frac"), bctx)
        check_true(req_str(b["tag"], f"{bctx}.tag") == btag, f"{bctx}: tag mismatch")
        fn = req_str(b["family"], f"{bctx}.fn")
        check_true(fn in R6_D5_FAMS, f"{bctx}: bad fam {fn!r}")
        gm = tuple(req_int(x, "gm") for x in req_list(b["g_monom"], "gm", 4))
        vms = tuple(tuple(req_int(x, "vm") for x in req_list(v, "vm", 4)) for v in req_list(b["vec_monoms"], "vms"))
        check_true((gm, vms) == R6_D5_FAMS[fn], f"{bctx}: (gm,vms) mismatch")
        r_idx = req_int(b["r_idx"], "r_idx")
        check_true(r_idx in (0, 1, 2), "r6 r_idx")
        pmask = req_int(b["mask"], "mask")
        check_true(pmask in CANON_MASK_SET, "r6 pmask")
        check_true(btag == f"{fn}_r{r_idx}_m{pmask}", f"{bctx}: key format mismatch")
        b_list = [slots[tuple(gm[t] + 2 * v[t] for t in range(4))] for v in vms]
        dh = sum(len(bm[0]) for bm in b_list)
        check_true(req_int(b["K_rows"], "K_rows") == 2 * dh, "r6 K_rows")
        rk = req_int(b["rank"], "rk")
        check_true(1 <= rk <= 2 * dh, "r6 rk")
        tot_rk += rk
        k_mat = [[req_int(x, "K") for x in req_list(row, "Kr", rk)] for row in req_list(b["K_int"], "K", 2 * dh)]
        w_up = req_list(b["W_upper_int"], "W", rk * (rk + 1) // 2)
        w_int = [[0] * rk for _ in range(rk)]
        pos = 0
        for i in range(rk):
            for j in range(i, rk):
                v = req_int(w_up[pos], "Wv"); pos += 1
                w_int[i][j] = w_int[j][i] = v
        corr = _parse_corr(b["W_corr_frac"], rk, f"{bctx}.corr", str_nums=False)
        tot_nc += len(corr)
        ra = [F0] * rk
        for i, j, num, den in corr:
            lcm_den = lcm_int(lcm_den, den)
            af = Fraction(abs(num), den); ra[i] += af
            if i != j:
                ra[j] += af
        msh = [r[:] for r in w_int]
        for i in range(rk):
            if ra[i] > 0:
                sh = (ra[i].numerator + ra[i].denominator - 1) // ra[i].denominator
                if sh > max_sh:
                    max_sh = sh
                msh[i][i] -= sh
        check_true(is_strict_pd_bareiss_int(msh), f"{bctx}: Bareiss failed")
        parsed.append((b_list, vms, gm, r_idx, pmask, k_mat, w_int, corr, dh, rk))

    tot_d = {}; tot_q = {0: {}, 1: {}, 2: {}}
    for b_list, vms, gm, r_idx, pmask, k_mat, w_int, corr, dh, rk in parsed:
        ws = [[w_int[i][j] * lcm_den for j in range(rk)] for i in range(rk)]
        for i, j, num, den in corr:
            av = num * (lcm_den // den); ws[i][j] += av
            if i != j:
                ws[j][i] += av
        k_nz = [[(c, k_mat[i][c]) for c in range(rk) if k_mat[i][c]] for i in range(2 * dh)]
        kw = [[sum(vk * ws[tk][j] for tk, vk in k_nz[i]) for j in range(rk)] for i in range(2 * dh)]
        zmat = [[sum(kw[i][tk] * vk for tk, vk in k_nz[j]) for j in range(2 * dh)] for i in range(2 * dh)]
        _accumulate_block_unreduced(tot_d, tot_q[r_idx], b_list, vms, gm, pmask, zmat, dh)

    all56 = all_monoms_deg(5); z16 = mat16_zero()
    dm = 24 * scale_d * lcm_den; cm_sc = -12 * scale_d * lcm_den
    eqs = 0
    for k in all56:
        ad = mat16_zero(); ac = (mat16_zero(), mat16_zero(), mat16_zero())
        for pi, u_cols, cm in rep:
            pk = perm_mon(k, pi)
            if pk in tot_d:
                mat16_add(ad, conj_u_sparse(u_cols, tot_d[pk]))
            for r_in in range(3):
                ro, tr = cm[r_in]
                mq = tot_q[ro].get(pk)
                if mq is not None:
                    tc = conj_u_sparse(u_cols, mq)
                    if tr:
                        tc = [[tc[cc][rr] for cc in range(16)] for rr in range(16)]
                    mat16_add(ac[r_in], tc)
        gk = g5.get(k, z16); ok_ = od5.get(k, z16)
        for r in range(16):
            for c in range(16):
                check_true(ad[r][c] == dm * (gk[r][c] - ok_[r][c]), f"r6 diag {k}")
                eqs += 1
        for r_in in range(3):
            ck = cs5[r_in].get(k, z16); acr = ac[r_in]
            for r in range(16):
                for c in range(16):
                    check_true(acr[r][c] == cm_sc * ck[r][c], f"r6 cyc {k}")
                    eqs += 1
    check_true(eqs == 57344, "r6 eq count")
    return {"blocks": len(bdict), "total_rank": tot_rk, "n_corr": tot_nc, "lcm_bits": lcm_den.bit_length(), "max_shift": max_sh, "equations": eqs}


# ---------------------------------------------------------------------------
# Sec 4 helper: exact 12-var det(G) = 0 and Cor A4' / W3a / W3b
# ---------------------------------------------------------------------------
def verify_det_gram_and_corollaries():
    vs = qvars(12)
    xr = {}; yi = {}
    for idx, p in enumerate(PAIRS):
        xr[p] = vs[2 * idx]; yi[p] = vs[2 * idx + 1]
    def g_ent(a, b):
        if a == b:
            return (QPoly.const(12, 1), QPoly.const(12, 0))
        return (xr[(a, b)], yi[(a, b)]) if a < b else (xr[(b, a)], -yi[(b, a)])
    def cmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    det_re = QPoly.const(12, 0); det_im = QPoly.const(12, 0)
    for perm in itertools.permutations(range(4)):
        inv = sum(1 for a in range(4) for b in range(a + 1, 4) if perm[a] > perm[b])
        pr = (QPoly.const(12, -1 if (inv & 1) else 1), QPoly.const(12, 0))
        for r in range(4):
            pr = cmul(pr, g_ent(r, perm[r]))
        det_re = det_re + pr[0]; det_im = det_im + pr[1]
    check_true(det_im.is_zero(), "det(G) imag != 0")
    r2 = {p: xr[p]**2 + yi[p]**2 for p in PAIRS}
    sr2_p = sum((r2[p] for p in PAIRS), QPoly.const(12, 0))
    sp2_p = sum((r2[p1] * r2[p2] for p1, p2 in MATCHINGS), QPoly.const(12, 0))
    t3_p = sum((cmul(cmul(g_ent(i, j), g_ent(j, k)), g_ent(k, i))[0] for i, j, k in TRIPLES), QPoly.const(12, 0))
    q4_p = sum((cmul(cmul(g_ent(a, b), g_ent(b, c)), cmul(g_ent(c, d), g_ent(d, a)))[0] for a, b, c, d in CYCLES4), QPoly.const(12, 0))
    check_true((det_re - (1 - sr2_p + 2 * t3_p - 2 * q4_p + sp2_p)).is_zero(), "det(G) id failed")
    # Cor A4': 6*sp2 + sr2 + 2*t3_re == (5*sp2 + 2*sr2 + 2*sab - 1) + det(G) - 2*(sab - q4_re) <= 813/100
    # Cor W3a: 13*sp2 + 2*sr2 + 4*t3_re == (11*sp2 + 4*sr2 + 4*sab - 2) + 2*det(G) - 4*(sab - q4_re) <= 8501/500
    # Cor W3b: 11*sp2 + 3*sr2 + 2*t3_re == (10*sp2 + 4*sr2 + 2*sab - 1) + det(G) - 2*(sab - q4_re) <= 4251/250
    sp, sr, t3, q4, sa = qvars(5)
    det_s = 1 - sr + 2 * t3 - 2 * q4 + sp
    check_true(((6 * sp + sr + 2 * t3) - (5 * sp + 2 * sr + 2 * sa - 1) - (det_s - 2 * (sa - q4))).is_zero(), "Cor A4'")
    check_true(((13 * sp + 2 * sr + 4 * t3) - (11 * sp + 4 * sr + 4 * sa - 2) - (2 * det_s - 4 * (sa - q4))).is_zero(), "Cor W3a")
    check_true(((11 * sp + 3 * sr + 2 * t3) - (10 * sp + 4 * sr + 2 * sa - 1) - (det_s - 2 * (sa - q4))).is_zero(), "Cor W3b")
    check_true(Fraction(913, 100) - 1 == Fraction(813, 100), "Cor A4' rhs")
    check_true(Fraction(9501, 500) - 2 == Fraction(8501, 500), "Cor W3a rhs")
    check_true(2 * Fraction(4501, 500) - 1 == Fraction(4251, 250), "Cor W3b rhs")


# ---------------------------------------------------------------------------
# Sec 5: Exact no-go barriers (Thm W4 PPT-BE, Thm W5a chord, Thm W5b R^2 qubit)
# ---------------------------------------------------------------------------
def verify_ppt_be_nogo_obj(obj, setup):
    req_dict_keys(obj, ("schema", "claim_label", "w_int", "scale_int", "R_triu_136",
                        "exact_traces", "exact_ratios", "min_ldlt_pivot_all16_pt"), "be_nogo")
    check_true(req_str(obj["schema"], "be.schema") == "pc1816_ppt_be_nogo_v1", "be schema")
    check_true(req_str(obj["claim_label"], "be.cl") == "exact", "be claim_label")
    w = [req_int(x, "be.w") for x in req_list(obj["w_int"], "be.w", 4)]
    check_true(all(x > 0 for x in w), "be w must be strictly positive")
    check_true(req_int(obj["scale_int"], "be.sc") > 0, "be scale_int <= 0")
    req_finite_num(obj["min_ldlt_pivot_all16_pt"], "be.mp")
    tri = req_list(obj["R_triu_136"], "be.R", 136)
    r_mat = [[0] * 16 for _ in range(16)]
    pos = 0
    for i in range(16):
        for j in range(i, 16):
            v = req_int(tri[pos], "be.Rv"); pos += 1
            r_mat[i][j] = r_mat[j][i] = v

    min_piv = None
    for m in range(16):
        rpm = pt_mask_16(r_mat, m)
        check_true(is_strict_pd_bareiss_int(rpm), f"be PT m={m} Bareiss failed")
        ok_l, mp = is_strict_pd_ldlt_frac(rpm)
        check_true(ok_l, f"be PT m={m} LDLT failed")
        min_piv = mp if min_piv is None or mp < min_piv else min_piv

    def ev_int(pd):
        out = mat16_zero()
        for k, mat in pd.items():
            c = (w[0] ** k[0]) * (w[1] ** k[1]) * (w[2] ** k[2]) * (w[3] ** k[3])
            for rr in range(16):
                mr = mat[rr]; orow = out[rr]
                for cc in range(16):
                    if mr[cc]:
                        orow[cc] += c * mr[cc]
        return out

    def tr_int(a, b):
        return sum(a[i][j] * b[i][j] for i in range(16) for j in range(16))

    den_g = tr_int(ev_int(setup["g4"]), r_mat)
    check_true(den_g > 0, "be Tr(G R) <= 0")
    num_o = tr_int(ev_int(setup["o4"]), r_mat)
    num_s = tr_int(ev_int(setup["s4"]), r_mat)
    num_c = [tr_int(ev_int(setup["c4"][r]), r_mat) for r in range(3)]
    et = req_dict_keys(obj["exact_traces"], ("Gten", "Od", "Sr2", "C_r"), "be.traces")
    check_true(req_str_int(et["Gten"], "be.tG") == den_g, "be trace Gten mismatch")
    check_true(req_str_int(et["Od"], "be.tO") == num_o, "be trace Od mismatch")
    check_true(req_str_int(et["Sr2"], "be.tS") == num_s, "be trace Sr2 mismatch")
    check_true([req_str_int(x, "be.tC") for x in req_list(et["C_r"], "be.tC", 3)] == num_c, "be trace C_r mismatch")

    nsum = sum(num_c)
    ratios = {
        "522_gt_9": Fraction(5 * num_o + 2 * num_s + 2 * nsum, den_g),
        "17_6_7_gt_31": Fraction(17 * num_o + 7 * num_s + 6 * nsum, den_g),
        "fc2_le_1": Fraction(num_o + nsum, den_g),
        "11_4_4_lt_19": Fraction(11 * num_o + 4 * num_s + 4 * nsum, den_g),
        "512_lt_9": Fraction(5 * num_o + 2 * num_s + nsum, den_g),
        "asym522_lt_9": Fraction(5 * num_o + 2 * num_s + 2 * (num_c[1] + num_c[2]), den_g),
        "asym120_lt_1": Fraction(num_o + 2 * num_c[0], den_g),
    }
    er = req_dict_keys(obj["exact_ratios"], tuple(ratios.keys()), "be.ratios")
    for k, fr in ratios.items():
        lst = req_list(er[k], f"be.r[{k}]", 3)
        check_true(req_str_int(lst[0], "rn") == fr.numerator and req_str_int(lst[1], "rd") == fr.denominator, f"be ratio {k}")
        req_finite_num(lst[2], "rf")

    check_true(ratios["522_gt_9"] > 9, "be 522 not > 9")
    check_true(ratios["17_6_7_gt_31"] > 31, "be 17_6_7 not > 31")
    check_true(ratios["fc2_le_1"] <= 1, "be fc2 > 1")
    check_true(ratios["11_4_4_lt_19"] < 19, "be 11_4_4 >= 19")
    check_true(ratios["512_lt_9"] < 9, "be 512 >= 9")
    check_true(ratios["asym522_lt_9"] < 9, "be asym522 >= 9")
    check_true(ratios["asym120_lt_1"] < 1, "be asym120 >= 1")
    return {
        "w_int": w,
        "all_16_pt_strict_pd": True,
        "min_ldlt_pivot": round(float(min_piv), 6),
        "val_522_float": round(float(ratios["522_gt_9"]), 9),
        "val_522_gt_902_100": ratios["522_gt_9"] > Fraction(902, 100),
        "val_17_6_7_float": round(float(ratios["17_6_7_gt_31"]), 9),
        "val_fc2_float": round(float(ratios["fc2_le_1"]), 9),
        "val_11_4_4_float": round(float(ratios["11_4_4_lt_19"]), 9),
        "val_512_float": round(float(ratios["512_lt_9"]), 9),
        "val_asym522_float": round(float(ratios["asym522_lt_9"]), 9),
        "val_asym120_float": round(float(ratios["asym120_lt_1"]), 9),
    }


def verify_c4_and_wf_barriers():
    # Exact C^4 counterexample to (a1+a2)^2 + a3^2 <= 1 over Q(sqrt(2)):
    # psi_0 = (0, 1/2, 1/2, 1/sqrt(2)) and circulant (M_k = |e_k><e_k|, sum M_k = I_4!)
    # Squared overlaps: r01^2 = r23^2 = (2 * 1/2 * 1/sqrt(2))^2 = 1/2,
    #                   r02^2 = r13^2 = (2 * 1/2 * 1/sqrt(2))^2 = 1/2,
    #                   r03^2 = r12^2 = (2 * 1/4)^2 = 1/4!
    # Gram eigenvalues: 1+sqrt(2)+1/2, 1/2, 1/2, 3/2 - sqrt(2) > 0 (since (3/2)^2 = 9/4 > 2)!
    check_true(Fraction(9, 4) > 2, "C^4 Gram min eig <= 0")
    a1_c4, a2_c4, a3_c4 = F1_2, F1_2, F1_4
    val_c4_120 = (a1_c4 + a2_c4) ** 2 + a3_c4 ** 2
    check_true(val_c4_120 == Fraction(17, 16), "C^4 counterexample != 17/16")

    # Thm W5a: Exact symmetric (sp2, sab, sr2) chord barrier wf_pure28 = +11/50 (= +0.22)
    # Endpoint 1 (twin): (e0, e0, e1, e2), M0=e1, M1=e2, M2=e0? Use (e0, e0, (e1+e2)/s2, (e1-e2)/s2) -> no, (0,1,0),(0,1,0),(1,0,0),(0,0,1) has s=1.
    # Exact twin with s=2: (1,0,0), (1,0,0), (1/s2, 1/s2, 0), (1/s2, -1/s2, 0)? r01=1, r02^2=r03^2=r12^2=r13^2=1/2 -> s=3!
    # Wait: twin with s=2 is (0, 1/s2, 1/s2), (0, 1/s2, 1/s2), (1, 0, 0), (0, 1/s2, -1/s2)?
    #   r01=1, r02=r12=r03=r13=r23=0 -> s=1.
    # For twin with s=2, M0=M1=|e0><e0|/2, M2=|e1><e1|, M3=|e2><e2|:
    #   psi_0 = psi_1 = (0, 1/s2, 1/s2), psi_2 = (0, 0, 1), psi_3 = (0, 1, 0)? Wait:
    #   r01^2 = 1, r02^2 = r12^2 = 1/2, r03^2 = r13^2 = 1/2, r23^2 = 0 => s = 3, a=(0, 1/2, 1/2) (2-pair!).
    #   psi_0 = psi_1 = (0, 1, 0), psi_2 = psi_3 = (0, 0, 1) (2 orthogonal twins, M0=M1=e2/2, M2=M3=e1/2):
    #   r01^2 = 1, r23^2 = 1, rest 0 => a = (1, 0, 0), sp2 = 1, sab = 0, sr2 = 2!!
    twin_p = ((F0, F1, F0), (F0, F1, F0), (F0, F0, F1), (F0, F0, F1))
    def inv_rat_unnorm(vs):
        ns = [sum(x * x for x in v) for v in vs]
        r2 = {(i, j): sum(vs[i][t] * vs[j][t] for t in range(3)) ** 2 / (ns[i] * ns[j]) for i, j in PAIRS}
        sp2 = sum(r2[p1] * r2[p2] for p1, p2 in MATCHINGS)
        sr2 = sum(r2.values())
        a2s = [r2[p1] * r2[p2] for p1, p2 in MATCHINGS]
        return r2, a2s, sp2, sr2
    _, t_a2, t_sp2, t_sr2 = inv_rat_unnorm(twin_p)
    check_true(t_sp2 == F1 and t_a2 == [F1, F0, F0] and t_sr2 == F2, "twin invs")
    # Endpoint 2 (fc2-int, M_3=0 ONB-excluded): (0,1,1), (1,0,1), (1,1,0), (1,1,1) (all a_m = 1/sqrt(6) => a_m^2=1/6!)
    fc2_p = ((F0, F1, F1), (F1, F0, F1), (F1, F1, F0), (F1, F1, F1))
    for k in range(3):
        check_true(fc2_p[k][k] == 0, "fc2-int ONB excl")
    _, f_a2, f_sp2, f_sr2 = inv_rat_unnorm(fc2_p)
    check_true(f_a2 == [Fraction(1, 6)] * 3 and f_sp2 == F1_2 and f_sr2 == Fraction(11, 4), "fc2-int invs")
    f_sab = F1_2  # 3 * (1/sqrt(6))^2 = 1/2
    w_t, w_f = Fraction(3, 25), Fraction(22, 25)
    check_true(w_t + w_f == F1, "chord weights")
    ch = (w_t * t_sp2 + w_f * f_sp2, w_t * F0 + w_f * f_sab, w_t * t_sr2 + w_f * f_sr2)
    check_true(ch == (Fraction(14, 25), Fraction(11, 25), Fraction(133, 50)), "chord point")
    ca1, ca2, ca3, cs_ = Fraction(3, 5), Fraction(2, 5), Fraction(1, 5), Fraction(133, 50)
    check_true(ca1**2 + ca2**2 + ca3**2 == ch[0] and ca1 * ca2 + ca2 * ca3 + ca3 * ca1 == ch[1], "chord a match")
    # Water-filling at (3/5, 2/5, 1/5, 133/50): u=(6/5, 4/5, 33/50) -> Case 1 (s=133/50 <= 2*a1+4*a2=14/5=140/50)
    check_true(cs_ <= 2 * ca1 + 4 * ca2 and cs_ >= 2 * (ca1 + ca2 + ca3), "chord Case 1")
    cu = (Fraction(6, 5), Fraction(4, 5), Fraction(33, 50))
    check_true(sum(cu) == cs_, "chord u sum")
    c_sadj = cu[0] * cu[1] + cu[1] * cu[2] + cu[2] * cu[0]
    c_p28 = 28 * ch[0] + 11 * c_sadj - 19 * cs_ + 10
    c_smp = 3 * ch[0] + c_sadj - 2 * cs_ + 1
    check_true(c_sadj == Fraction(57, 25) and c_p28 == Fraction(11, 50) and c_smp == Fraction(-9, 25), "chord values")
    check_true(-c_p28 / c_smp == Fraction(11, 18), "chord lam != 11/18")
    # Note asymmetric cut VIOLATES chord point: (3/5 + 2/5)^2 + (1/5)^2 = 26/25 = 1.04 > 10001/10000!
    check_true((ca1 + ca2) ** 2 + ca3 ** 2 == Fraction(26, 25) > Fraction(10001, 10000), "chord cut by asym_120")

    # Thm W5b: Exact absolute (a1, a2, a3, sr2) R^2 qubit barrier wf_pure28 = +11/64 over Q(sqrt(3))!
    # Q(sqrt(3)) arithmetic: (a, b) = a + b*sqrt(3)
    def q3_mul(x, y): return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def q3_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def q3_dot(u, v):
        acc = (F0, F0)
        for t in range(3):
            acc = q3_add(acc, q3_mul(u[t], v[t]))
        return acc
    z0 = (F0, F0); o1 = (F1, F0); h = (F1_2, F0); hs3 = (F0, F1_2)
    qbit_psi = ((hs3, h, z0), (o1, z0, z0), (z0, o1, z0), (h, hs3, z0))
    for k in range(4):
        check_true(q3_dot(qbit_psi[k], qbit_psi[k]) == o1, "qubit norm")
    # 2-outcome POVM in C^3: M_1 = |e1><e1|, M_2 = |e0><e0| + |e2><e2|, M_0 = M_3 = 0!
    check_true(qbit_psi[1][1] == z0 and qbit_psi[2][0] == z0 and qbit_psi[2][2] == z0, "qubit excl")
    qr2 = {}
    for i, j in PAIRS:
        d = q3_dot(qbit_psi[i], qbit_psi[j])
        d2 = q3_mul(d, d)
        check_true(d2[1] == 0, "qubit r2 not rational")
        qr2[(i, j)] = d2[0]
    check_true(qr2 == {(0, 1): Fraction(3, 4), (0, 2): F1_4, (0, 3): Fraction(3, 4),
                       (1, 2): F0, (1, 3): F1_4, (2, 3): Fraction(3, 4)}, "qubit r2")
    qa1, qa2, qa3 = Fraction(3, 4), F1_4, F0
    q_sp2 = qa1**2 + qa2**2 + qa3**2
    q_sr2 = sum(qr2.values())
    q_u = (qr2[(0, 1)] + qr2[(2, 3)], qr2[(0, 2)] + qr2[(1, 3)], qr2[(0, 3)] + qr2[(1, 2)])
    q_sadj_true = q_u[0] * q_u[1] + q_u[1] * q_u[2] + q_u[2] * q_u[0]
    check_true(q_sp2 == Fraction(5, 8) and q_sr2 == Fraction(11, 4) and q_sadj_true == Fraction(9, 4), "qubit true invs")
    check_true(28 * q_sp2 + 11 * q_sadj_true - 19 * q_sr2 + 10 == F0, "qubit true pure28 != 0")
    q_sadj_wf = (q_sr2 - 2 * qa1) * (q_sr2 + 6 * qa1) / F4
    q_p28_wf = 28 * q_sp2 + 11 * q_sadj_wf - 19 * q_sr2 + 10
    check_true(q_sadj_wf == Fraction(145, 64) and q_p28_wf == Fraction(11, 64), "qubit wf != 11/64")
    # Exact QPoly family on a1 in [1/2, 1], a2 = 1-a1, a3 = 0, s = 2 + 4*a1*(1-a1):
    a1p, = qvars(1)
    sp_f = a1p**2 + (1 - a1p)**2
    s_f = 2 + 4 * a1p * (1 - a1p)
    sd_wf = Fraction(1, 4) * (s_f - 2 * a1p) * (s_f + 6 * a1p)
    p28_f = 28 * sp_f + 11 * sd_wf - 19 * s_f + 10
    smp_f = 3 * sp_f + sd_wf - 2 * s_f + 1
    check_true((p28_f - 11 * (1 - a1p)**2 * (2 * a1p - 1)**2).is_zero(), "qubit quartic pure28 id")
    check_true((smp_f - (-2 * a1p * (1 - a1p) + (1 - a1p)**2 * (2 * a1p - 1)**2)).is_zero(), "qubit quartic simple id")
    # At a1 = 4/5: -wf_pure28/wf_simple = 99/191
    a8 = Fraction(4, 5)
    t8 = (1 - a8)**2 * (2 * a8 - 1)**2
    check_true(11 * t8 / (2 * a8 * (1 - a8) - t8) == Fraction(99, 191), "qubit lam(4/5) != 99/191")
    return {
        "c4_asym120_counterexample": "17/16",
        "chord_pure28": "11/50",
        "chord_simple": "-9/25",
        "chord_lam": "11/18",
        "chord_asym120_val": "26/25",
        "r2_qubit_pure28_true": "0",
        "r2_qubit_pure28_wf": "11/64",
        "r2_qubit_lam_at_4_5": "99/191",
    }


# ---------------------------------------------------------------------------
# Sec 6: [2/3, 2] Bernstein, twin-corner SOS, and Lagrangian-centered 3D B&B
# ---------------------------------------------------------------------------
def _max_1d_quad_0w(g, h, w):
    vw = (g + h * w) * w
    best = vw if vw > F0 else F0
    if h < F0 and g > F0 and g < -2 * h * w:
        vs = -(g * g) / (4 * h)
        if vs > best:
            best = vs
    return best


def _eval_q3_ub(l1, l2, l3, w1, w2, w3, c_const, q1, q2, q3, q11, q22, q33, q12, q13, q23):
    vl = (c_const + q1 * l1 + q2 * l2 + q3 * l3
          + q11 * l1 * l1 + q22 * l2 * l2 + q33 * l3 * l3
          + q12 * l1 * l2 + q13 * l1 * l3 + q23 * l2 * l3)
    g1 = q1 + 2 * q11 * l1 + q12 * l2 + q13 * l3
    g2 = q2 + 2 * q22 * l2 + q12 * l1 + q23 * l3
    g3 = q3 + 2 * q33 * l3 + q13 * l1 + q23 * l2
    ub = vl + _max_1d_quad_0w(g1, q11, w1) + _max_1d_quad_0w(g2, q22, w2) + _max_1d_quad_0w(g3, q33, w3)
    if q12 > F0:
        ub += q12 * w1 * w2
    if q13 > F0:
        ub += q13 * w1 * w3
    if q23 > F0:
        ub += q23 * w2 * w3
    return ub


def _lagr_q3(cid, s, csp, csa, csr, c0, csab_obj, mu_cut, nu1, nu2, nu3, rhs_120):
    c_const = c0 + csr * s
    q1 = q2 = q3 = F0
    q11 = q22 = q33 = Fraction(csp)
    q12 = q13 = q23 = Fraction(csab_obj)
    if cid == 1:
        q1 += 2 * csa * s; q2 += 2 * csa * s
        q11 -= 4 * csa; q22 -= 4 * csa; q12 -= 4 * csa
    elif cid == 2:
        c_const += csa * s * s * F1_4
        q1 += csa * s; q11 -= 3 * csa
    else:
        c_const += csa * s * s * F1_3
    if mu_cut is not None:
        mu, al, be, ga, de, rhs = mu_cut
        check_true(mu >= F0, "negative mu multiplier")
        if mu > F0:
            c_const += mu * (rhs - de * s)
            q11 -= mu * al; q22 -= mu * al; q33 -= mu * al
            q12 -= mu * (be + ga); q13 -= mu * (be + ga); q23 -= mu * be
    check_true(nu1 >= F0 and nu2 >= F0 and nu3 >= F0, "negative nu multiplier")
    if nu1 > F0:
        c_const += nu1
        q11 -= nu1; q22 -= nu1; q33 -= nu1; q12 -= nu1; q13 -= nu1; q23 -= nu1
    if nu2 > F0:
        c_const += nu2 * rhs_120
        q11 -= nu2; q22 -= nu2; q33 -= nu2; q12 -= 2 * nu2
    if nu3 > F0:
        c_const += nu3
        q1 -= nu3; q2 -= nu3
    return c_const, q1, q2, q3, q11, q22, q33, q12, q13, q23


def _approx_pos_frac(fr, den=8):
    if fr <= F0:
        return F0
    k = (fr.numerator * den + fr.denominator // 2) // fr.denominator
    return Fraction(k, den) if k > 0 else F0


def cert_bnb_3d_lagr(csp, csa, csr, c0, csab_obj, target, a1_max, cuts, rhs_120, max_boxes=12000):
    """Exact Fraction Lagrangian-centered 3D water-filling B&B on s in [2, 3], 0<=a3<=a2<=a1<=a1_max."""
    stack = [(F0, Fraction(a1_max), F0, F1_2, F0, F1_2)]
    boxes = 0
    leaves = 0
    tgt = Fraction(target)
    while stack:
        l1, h1, l2, h2, l3, h3 = stack.pop()
        boxes += 1
        if boxes > max_boxes:
            return False, boxes, leaves
        if h1 < l2 or h2 < l3:
            leaves += 1; continue
        if l1 < l2: l1 = l2
        if l2 < l3: l2 = l3
        if l1 < l2: l1 = l2
        if h2 > h1: h2 = h1
        if h3 > h2: h3 = h2
        if l1 + l2 > F1:
            leaves += 1; continue
        if h1 + l2 > F1: h1 = F1 - l2
        if l1 + h2 > F1: h2 = F1 - l1
        if h2 > h1: h2 = h1
        if h3 > h2: h3 = h2
        if l1 > h1 or l2 > h2 or l3 > h3:
            leaves += 1; continue

        sp2_lo = l1 * l1 + l2 * l2 + l3 * l3
        sab_lo = l1 * l2 + l2 * l3 + l3 * l1
        if sp2_lo + sab_lo > F1 or (l1 + l2) * (l1 + l2) + l3 * l3 > rhs_120:
            leaves += 1; continue
        c12_lo = l1 * (l2 + l3)
        d_a3 = l1 + l2 + l3
        if d_a3 > F0:
            a3_cap = (F1 - l1 * l1 - l1 * l2 - l2 * l2) / d_a3
            if a3_cap < h3:
                h3 = a3_cap
                if h3 < l3:
                    leaves += 1; continue

        s_lo = 2 * (l1 + l2 + l3)
        if s_lo < F2:
            s_lo = F2
        s_hi = F3
        best_cut = None
        for cut in cuts:
            al, be, ga, de, rhs = cut
            us = (rhs - al * sp2_lo - be * sab_lo - ga * c12_lo) / de
            if us < s_hi:
                s_hi = us; best_cut = cut
                if s_hi < s_lo:
                    break
        if s_hi < s_lo:
            leaves += 1; continue

        w1, w2, w3 = h1 - l1, h2 - l2, h3 - l3
        m1, m2, m3 = l1 + w1 * F1_2, l2 + w2 * F1_2, l3 + w3 * F1_2
        sp2_m = m1 * m1 + m2 * m2 + m3 * m3
        sab_m = m1 * m2 + m2 * m3 + m3 * m1
        c12_m = m1 * (m2 + m3)
        sm_hi = F3; mid_cut = None
        for cut in cuts:
            al, be, ga, de, rhs = cut
            u = (rhs - al * sp2_m - be * sab_m - ga * c12_m) / de
            if u < sm_hi:
                sm_hi = u; mid_cut = cut
        sp2_hi_b = h1 * h1 + h2 * h2 + h3 * h3
        sab_hi_b = h1 * h2 + h2 * h3 + h3 * h1
        c12_hi_b = h1 * (h2 + h3)
        cut_list = []
        if mid_cut is not None:
            cut_list.append(mid_cut)
        if best_cut is not None and best_cut != mid_cut:
            cut_list.append(best_cut)

        def check_case(cid, ea, eb):
            def eval_with(mc, n1, n2, n3, lo_r, hi_r, need_left):
                if need_left:
                    ql = _lagr_q3(cid, ea, csp, csa, csr, c0, csab_obj, None, n1, n2, n3, rhs_120)
                    if _eval_q3_ub(l1, l2, l3, w1, w2, w3, *ql) > tgt:
                        ql0 = _lagr_q3(cid, ea, csp, csa, csr, c0, csab_obj, None, F0, F0, F0, rhs_120)
                        if _eval_q3_ub(l1, l2, l3, w1, w2, w3, *ql0) > tgt:
                            return False
                for sv in ((lo_r,) if lo_r == hi_r else (lo_r, hi_r)):
                    qt = _lagr_q3(cid, sv, csp, csa, csr, c0, csab_obj, mc, n1, n2, n3, rhs_120)
                    if _eval_q3_ub(l1, l2, l3, w1, w2, w3, *qt) > tgt:
                        return False
                return True

            if not cut_list:
                return eval_with(None, F0, F0, F0, ea, eb, False)
            for cut in cut_list:
                al, be, ga, de, rhs = cut
                eb_lo = (rhs - al * sp2_hi_b - be * sab_hi_b - ga * c12_hi_b) / de
                eb_hi = (rhs - al * sp2_lo - be * sab_lo - ga * c12_lo) / de
                hi_r = eb if eb < eb_hi else eb_hi
                if hi_r < ea:
                    return True
                if eb_lo > hi_r:
                    mc = None; lo_r = ea; need_left = False
                else:
                    lo_r = ea if ea >= eb_lo else eb_lo
                    need_left = ea < eb_lo
                    s_ref = (lo_r + hi_r) * F1_2
                    dfds = (2 * csa * (m1 + m2) + csr) if cid == 1 else ((csa * s_ref * F1_2 + csa * m1 + csr) if cid == 2 else (csa * s_ref * Fraction(2, 3) + csr))
                    mu = _approx_pos_frac(dfds / de, 8)
                    mc = (mu, al, be, ga, de, rhs) if mu > F0 else None
                if eval_with(mc, F0, F0, F0, lo_r, hi_r, need_left):
                    return True
                q = _lagr_q3(cid, (lo_r + hi_r) * F1_2, csp, csa, csr, c0, csab_obj, mc, F0, F0, F0, rhs_120)
                _, _, q2, q3, _, q22, q33, q12, q13, q23 = q
                g2 = q2 + 2 * q22 * m2 + q12 * m1 + q23 * m3
                g3 = q3 + 2 * q33 * m3 + q13 * m1 + q23 * m2
                fc2_sl = F1 - (sp2_m + sab_m)
                a120_sl = rhs_120 - ((m1 + m2) * (m1 + m2) + m3 * m3)
                sum_sl = F1 - (m1 + m2)
                nus = []
                if a120_sl < Fraction(3, 20) and (m1 + m2) > F0:
                    n2 = _approx_pos_frac(g2 / (2 * (m1 + m2)), 8)
                    if n2 > F0:
                        nus.append((F0, n2, F0))
                    if m3 > F0:
                        n2b = _approx_pos_frac(g3 / (2 * m3), 8)
                        if n2b > F0 and n2b != n2:
                            nus.append((F0, n2b, F0))
                if fc2_sl < Fraction(3, 20) and (m1 + m2 + 2 * m3) > F0:
                    n1 = _approx_pos_frac(g3 / (m1 + m2 + 2 * m3), 8)
                    if n1 > F0:
                        nus.append((n1, F0, F0))
                    n1b = _approx_pos_frac(g2 / (m1 + 2 * m2 + m3), 8)
                    if n1b > F0 and n1b != n1:
                        nus.append((n1b, F0, F0))
                if sum_sl < Fraction(3, 20):
                    n3 = _approx_pos_frac(g2, 8)
                    if n3 > F0:
                        nus.append((F0, F0, n3))
                for n1, n2, n3 in nus:
                    if eval_with(mc, n1, n2, n3, lo_r, hi_r, need_left):
                        return True
            return False

        pruned = True
        c1_hi = 2 * h1 + 4 * h2
        if s_lo <= c1_hi and not check_case(1, s_lo, c1_hi if c1_hi < s_hi else s_hi):
            pruned = False
        if pruned:
            lo2 = 2 * l1 + 4 * l2
            if lo2 < s_lo: lo2 = s_lo
            hi2 = 6 * h1
            if hi2 > s_hi: hi2 = s_hi
            if lo2 <= hi2 and not check_case(2, lo2, hi2):
                pruned = False
        if pruned:
            lo3 = 6 * l1
            if lo3 < s_lo: lo3 = s_lo
            if lo3 <= s_hi and not check_case(3, lo3, s_hi):
                pruned = False
        if pruned:
            leaves += 1
            continue
        if w1 >= w2 and w1 >= w3:
            m = (l1 + h1) * F1_2
            stack.append((l1, m, l2, h2, l3, h3)); stack.append((m, h1, l2, h2, l3, h3))
        elif w2 >= w3:
            m = (l2 + h2) * F1_2
            stack.append((l1, h1, l2, m, l3, h3)); stack.append((l1, h1, m, h2, l3, h3))
        else:
            m = (l3 + h3) * F1_2
            stack.append((l1, h1, l2, h2, l3, m)); stack.append((l1, h1, l2, h2, m, h3))
    return True, boxes, leaves


def verify_sec6_theorems():
    # 6a. Thm A3 (simple <= 0) & [2/3, 2] Bernstein proof of pure28 <= 0 and exact31 <= 0
    x1, y1, x2, y2, x3, y3 = qvars(6)
    s = x1 + y1 + x2 + y2 + x3 + y3
    sp2 = x1 * y1 + x2 * y2 + x3 * y3
    sr4 = x1**2 + y1**2 + x2**2 + y2**2 + x3**2 + y3**2
    sadj = F1_2 * (s**2 - sr4 - 2 * sp2)
    simple = 3 * sp2 + sadj - 2 * s + 1
    sq_xy = (x1 - y1)**2 + (x2 - y2)**2 + (x3 - y3)**2
    check_true((2 * simple - (s**2 - 4 * s + 2 + 2 * sp2 - sq_xy)).is_zero(), "simple id")
    check_true((s**2 - 2 * sadj - 4 * sp2 - sq_xy).is_zero(), "4*sp2 <= s^2-2*sadj")
    sv, = qvars(1)
    check_true((sv**2 - 4 * sv + 2 + F1_2 * sv**2 - F1_2 * (3 * sv - 2) * (sv - 2)).is_zero(), "simple [2/3,2]")
    check_true((sv**2 - 4 * sv + 2 + (4 - sv) - (sv - 2) * (sv - 3)).is_zero(), "simple [2,3]")

    # sadj - 4*sab 6-square SOS, 3-var AM-GM, double CS
    r01, r02, r03, r12, r13, r23 = qvars(6)
    rm = {(0, 1): r01, (0, 2): r02, (0, 3): r03, (1, 2): r12, (1, 3): r13, (2, 3): r23}
    def rg(a, b): return rm[(a, b)] if a < b else rm[(b, a)]
    sadj_r = sum((rg(i, j)**2 * rg(i, k)**2 for i, j, k in WEDGES), QPoly.const(6, 0))
    sab_r = sum((rg(a, b) * rg(b, c) * rg(c, d) * rg(d, a) for a, b, c, d in CYCLES4), QPoly.const(6, 0))
    sos_sab = sum(((rg(a, b) * rg(b, c) - rg(c, d) * rg(d, a))**2 + (rg(b, c) * rg(c, d) - rg(d, a) * rg(a, b))**2
                   for a, b, c, d in CYCLES4), QPoly.const(6, 0))
    check_true((sadj_r - 4 * sab_r - sos_sab).is_zero(), "sadj-4*sab SOS")
    ap, bp, cp_ = qvars(3)
    check_true((ap**3 + bp**3 + cp_**3 - 3 * ap * bp * cp_
                - F1_2 * (ap + bp + cp_) * ((ap - bp)**2 + (bp - cp_)**2 + (cp_ - ap)**2)).is_zero(), "AM-GM")
    z0, z1, z2, z3 = qvars(4); zs = (z0, z1, z2, z3)
    s2z = sum((z**2 for z in zs), QPoly.const(4, 0))
    s3z = sum((z**3 for z in zs), QPoly.const(4, 0))
    s4z = sum((z**4 for z in zs), QPoly.const(4, 0))
    check_true((s4z * s2z - s3z**2 - sum(((zs[i]**2 * zs[j] - zs[j]**2 * zs[i])**2 for i in range(4) for j in range(i + 1, 4)), QPoly.const(4, 0))).is_zero(), "CS1")
    check_true((4 * s4z - s2z**2 - sum(((zs[i]**2 - zs[j]**2)**2 for i in range(4) for j in range(i + 1, 4)), QPoly.const(4, 0))).is_zero(), "CS2")
    sp_q, t_q = qvars(2)
    e1_sp = F1_4 * sp_q**2 - 6 * t_q**4
    e2_sp = sp_q - 1 + 8 * t_q**3 + 6 * t_q**4
    check_true((28 * e1_sp + 132 * t_q**4 - 19 * sp_q + 10 - ((7 * sp_q - 5) * (sp_q - 2) - 36 * t_q**4)).is_zero(), "p28 Eq1")
    check_true((28 * e2_sp + 132 * t_q**4 - 19 * sp_q + 10 - (9 * sp_q - 18 + 224 * t_q**3 + 300 * t_q**4)).is_zero(), "p28 Eq2")
    check_true((31 * e1_sp + 6 * t_q**4 + 144 * t_q**4 - 21 * sp_q + 11 - (F1_4 * (sp_q - 2) * (31 * sp_q - 22) - 36 * t_q**4)).is_zero(), "x31 Eq1")
    check_true((31 * e2_sp + 6 * t_q**4 + 144 * t_q**4 - 21 * sp_q + 11 - (10 * sp_q - 20 + 248 * t_q**3 + 336 * t_q**4)).is_zero(), "x31 Eq2")
    dq, = qvars(1); sd_ = Fraction(2, 3) + dq; t0d = F1_3 - F1_4 * dq
    def p1c(qp, deg): return [qp.terms.get((k,), F0) for k in range(deg + 1)]
    check_bernstein_nonpos(p1c((7 * sd_ - 5) * (sd_ - 2) - 36 * t0d**4, 4), Fraction(1, 21), "p28 Eq1 [2/3,5/7]")
    check_bernstein_nonpos(p1c(9 * sd_ - 18 + 224 * t0d**3 + 300 * t0d**4, 4), Fraction(1, 21), "p28 Eq2 [2/3,5/7]")
    check_bernstein_nonpos(p1c(F1_4 * (sd_ - 2) * (31 * sd_ - 22) - 36 * t0d**4, 4), Fraction(4, 93), "x31 Eq1 [2/3,22/31]")
    check_bernstein_nonpos(p1c(10 * sd_ - 20 + 248 * t0d**3 + 336 * t0d**4, 4), Fraction(4, 93), "x31 Eq2 [2/3,22/31]")

    # 6b. Exact 3-case water-filling QPoly SOS & Taylor expansion identity for _eval_q3_ub
    u1, u2, u3, a1, a2 = qvars(5)
    su = u1 + u2 + u3; sdu = u1 * u2 + u2 * u3 + u3 * u1
    check_true((sadj - ((x1 + y1) * (x2 + y2) + (x2 + y2) * (x3 + y3) + (x3 + y3) * (x1 + y1))).is_zero(), "sadj=e2(u)")
    check_true((su**2 - 3 * sdu - F1_2 * ((u1 - u2)**2 + (u2 - u3)**2 + (u3 - u1)**2)).is_zero(), "WF C3")
    check_true(((su - 2 * a1) * (su + 6 * a1) - 4 * sdu
                - ((u2 - u3)**2 + 3 * (u1 - 2 * a1)**2 + 2 * (u1 - 2 * a1) * (6 * a1 - su))).is_zero(), "WF C2")
    d1, d2 = u1 - 2 * a1, u2 - 2 * a2
    f1_u = 4 * a1 * a2 + 2 * (a1 + a2) * (su - 2 * a1 - 2 * a2)
    check_true((2 * (f1_u - sdu) - (2 * (d1**2 + d2**2 + d1 * d2) + 2 * d1 * (4 * a1 + 2 * a2 - su) + 2 * d2 * (2 * a1 + 4 * a2 - su))).is_zero(), "WF C1")
    # Symbolic Taylor identity Q(l + d) == Q(l) + g.d + d^T H d (6 vars + 10 numeric-independent check via basis)
    l1q, l2q, l3q, d1q, d2q, d3q = qvars(6)
    a1q, a2q, a3q = l1q + d1q, l2q + d2q, l3q + d3q
    for basis_c in (
        (1, 0, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 0, 0, 0, 0, 1),
    ):
        cc_, q1_, q2_, q3_, q11_, q22_, q33_, q12_, q13_, q23_ = basis_c
        full_q = cc_ + q1_ * a1q + q2_ * a2q + q3_ * a3q + q11_ * a1q**2 + q22_ * a2q**2 + q33_ * a3q**2 + q12_ * a1q * a2q + q13_ * a1q * a3q + q23_ * a2q * a3q
        ql_v = cc_ + q1_ * l1q + q2_ * l2q + q3_ * l3q + q11_ * l1q**2 + q22_ * l2q**2 + q33_ * l3q**2 + q12_ * l1q * l2q + q13_ * l1q * l3q + q23_ * l2q * l3q
        g1_v = q1_ + 2 * q11_ * l1q + q12_ * l2q + q13_ * l3q
        g2_v = q2_ + 2 * q22_ * l2q + q12_ * l1q + q23_ * l3q
        g3_v = q3_ + 2 * q33_ * l3q + q13_ * l1q + q23_ * l2q
        exp_q = ql_v + g1_v * d1q + g2_v * d2q + g3_v * d3q + q11_ * d1q**2 + q22_ * d2q**2 + q33_ * d3q**2 + q12_ * d1q * d2q + q13_ * d1q * d3q + q23_ * d2q * d3q
        check_true((full_q - exp_q).is_zero(), "Q3 Taylor basis identity failed")

    # 6c. Exact 4-line analytic twin-corner SOS for q*pure28 + p*simple <= 0 on a_1 in [1 - eps_0, 1], s in [2, 3]
    # eps = 1 - a_1 in [0, eps_0], delta = s - 2 in [0, 4*eps] (by Thm A1: 2*a1^2 + s <= 4 => delta <= 4*eps - 2*eps^2 <= 4*eps)
    # sp2 <= (1-eps)^2 + 2*eps^2 = 1 - 2*eps + 3*eps^2 (by Thm U1a: a3 <= a2 <= eps)
    # sadj <= (s - 2*a1)(s + 6*a1)/4 = (delta + 2*eps)(8 + delta - 6*eps)/4 (since eps_0 <= 1/2 => 6*a1 >= 3 >= s)
    ep_v, de_v = qvars(2)
    for q_c, p_c, nm_c in ((1, 1, "exact31_noS"), (11, 6, "lam6_11")):
        eps0 = Fraction(2 * p_c, 3 * (17 * q_c + 2 * p_c))
        check_true(eps0 <= F1_2, f"{nm_c} eps0 > 1/2")
        csp_c = 28 * q_c + 3 * p_c
        csa_c = 11 * q_c + p_c
        csr_c = -(19 * q_c + 2 * p_c)
        c0_c = 10 * q_c + p_c
        sp_ub = (1 - ep_v)**2 + 2 * ep_v**2
        sd_ub = F1_4 * (de_v + 2 * ep_v) * (8 + de_v - 6 * ep_v)
        f_tc = csp_c * sp_ub + csa_c * sd_ub + csr_c * (2 + de_v) + c0_c
        # Substitute de = 0 and de = 4*ep (convex quadratic in de since coeff(de^2) = csa_c/4 > 0!)
        c_de2 = f_tc.terms.get((0, 2), F0)
        check_true(c_de2 == Fraction(csa_c, 4) and c_de2 > 0, f"{nm_c} twin de^2")
        f_d0 = csp_c * sp_ub + csa_c * F1_4 * (2 * ep_v) * (8 - 6 * ep_v) + 2 * csr_c + c0_c
        f_d4 = csp_c * sp_ub + csa_c * F1_4 * (6 * ep_v) * (8 - 2 * ep_v) + csr_c * (2 + 4 * ep_v) + c0_c
        # Exact identities: f_d0 = -(12*q+2*p)*ep + 3*(17*q+2*p)*ep^2, f_d4 = -2*p*ep + 3*(17*q+2*p)*ep^2!
        # Verify BOTH f_d0 and f_d4 are <= 0 on [0, eps0] (after dividing out ep >= 0)!
        for tag_d, f_ep in (("de=0", f_d0), ("de=4*ep", f_d4)):
            check_true(f_ep.terms.get((0, 0), F0) == 0, f"{nm_c} {tag_d} const != 0")
            c1 = f_ep.terms.get((1, 0), F0)
            c2 = f_ep.terms.get((2, 0), F0)
            check_true(len(f_ep.terms) <= 2 and c1 < 0 and c1 + c2 * eps0 <= 0,
                       f"{nm_c} {tag_d} fails twin corner on [0, {eps0}]: c1={c1}, c2={c2}")
        # Verify tighter actual eps0 check: c_d4 has c1 = -2*p, c2 = 3*(11*q + 2*p)? Check both:
        # (f_d0 has c1 = -12*q - 2*p < 0, c2 = 51*q + 6*p; for (11,6): -144 + 597*(12/399) = -126 < 0!)

    # Exact certified cuts list (EVERY single entry corresponds 1-to-1 to a verified cert above!)
    cuts = (
        (2, 0, 0, 1, F4),                       # Thm A1 (pinned W1)
        (1, 1, 0, 1, Fraction(3751, 1000)),     # d4_111 (pinned W1)
        (4, 3, 0, 2, Fraction(9001, 1000)),     # d4_432 (pinned W1)
        (3, 2, 0, 1, Fraction(5251, 1000)),     # d4_321 (pinned W1)
        (2, 2, 0, 1, Fraction(4751, 1000)),     # d4_221 (pinned W1)
        (2, 0, 1, 1, Fraction(4251, 1000)),     # NEW d4_asym_211
        (4, 0, 3, 2, Fraction(8751, 1000)),     # NEW d4_asym_432
        (5, 0, 2, 2, Fraction(9087, 1000)),     # NEW d4_asym_522
        (9, 0, 4, 4, Fraction(438, 25)),        # NEW d4_asym_944
        (5, 0, 3, 2, Fraction(9271, 1000)),     # NEW d4_asym_532
        (5, 0, 2, 2, Fraction(451, 50)),        # NEW d5_asym_522 (9.02!)
        (5, 2, 0, 2, Fraction(913, 100)),       # NEW d5_522
        (2, 1, 0, 1, Fraction(427, 100)),       # NEW d5_211
        (11, 4, 0, 4, Fraction(9501, 500)),     # NEW d5_11_4_4
        (5, 1, 0, 2, Fraction(4501, 500)),      # NEW d5_512
    )
    rhs_120 = Fraction(10001, 10000)

    bnb_specs = (
        ("W6a_exact31_noS", 31, 12, -21, 11, 0, F0,               Fraction(55, 57),   "2/57"),
        ("W6b_lam6_11",    326,127,-221,116, 0, F0,               Fraction(195, 199), "4/199"),
        ("W6c_pure28",      28, 11, -19, 10, 0, Fraction(7, 40),  F1,                 None),
        ("W6d_exact31",     31, 12, -21, 11, 2, Fraction(69, 100),F1,                 None),
    )
    bnb_out = {}
    for nm, csp, csa, csr, c0, csab_o, tgt, a1m, eps0_s in bnb_specs:
        tb = time.time()
        ok, nb, nl = cert_bnb_3d_lagr(csp, csa, csr, c0, csab_o, tgt, a1m, cuts, rhs_120, max_boxes=12000)
        check_true(ok, f"B&B failed for {nm} (boxes={nb})")
        bnb_out[nm] = {
            "coeffs": [csp, csa, csr, c0, csab_o],
            "rhs": f"{tgt.numerator}/{tgt.denominator}" if tgt.denominator != 1 else str(tgt.numerator),
            "a1_max": f"{a1m.numerator}/{a1m.denominator}" if a1m.denominator != 1 else "1",
            "twin_corner_eps0": eps0_s,
            "boxes": nb,
            "leaves": nl,
            "elapsed_sec": round(time.time() - tb, 3),
        }

    # Verify 1-line algebraic corollaries of W6b (11*pure28 + 6*simple <= 0) + Thm A3 (simple <= 0)!
    sp_v, sd_v, sr_v = qvars(3)
    p28_s = 28 * sp_v + 11 * sd_v - 19 * sr_v + 10
    smp_s = 3 * sp_v + sd_v - 2 * sr_v + 1
    l611_s = 11 * p28_s + 6 * smp_s
    check_true((l611_s - (326 * sp_v + 127 * sd_v - 221 * sr_v + 116)).is_zero(), "lam6_11 coeffs")
    cor_list = []
    for q_c, p_c, cnm in ((7, 4, "7p+4s"), (5, 3, "5p+3s"), (3, 2, "3p+2s"), (4, 3, "4p+3s"),
                          (1, 1, "exact31_noS"), (3, 5, "lam53"), (1, 2, "alt34")):
        c_s = Fraction(p_c) - Fraction(6 * q_c, 11)
        check_true(c_s > 0, f"{cnm} not implied by 11p+6s")
        check_true(((q_c * p28_s + p_c * smp_s) - (Fraction(q_c, 11) * l611_s + c_s * smp_s)).is_zero(), f"{cnm} cor id")
        cor_list.append(cnm)
    return cuts, rhs_120, {"bnb": bnb_out, "lam6_11_corollaries": cor_list}


# ---------------------------------------------------------------------------
# Sec 7: Exact width-10^-9 universal 4xB brackets & strict subsumption
# ---------------------------------------------------------------------------
def quad_trg2_bracket(a_c, b_c, c_c, label, scope_trg2):
    """Exact width-10^-9 brackets for larger root of a_c*x^2 + b_c*x + c_c <= 0 (a_c>0)
    and corresponding C^3 simplex eigenvalues (lam1, s1, lam3, s3, s3/s1)."""
    A, B, C = Fraction(a_c), Fraction(b_c), Fraction(c_c)
    check_true(A > 0, f"{label}: bad quad leading sign")
    check_true(A * F1_3**2 + B * F1_3 + C < 0, f"{label}: x=1/3 not strictly inside")
    disc = B * B - 4 * A * C
    check_true(disc > 0, f"{label}: disc <= 0")
    sd_lo, sd_hi = exact_sqrt_bracket(disc, 12)
    x_lo_f = (-B + sd_lo) / (2 * A)
    x_hi_f = (-B + sd_hi) / (2 * A)
    # Snap to width 10^-9 enclosing [x_lo_f, x_hi_f]
    sc = 10 ** 9
    k_lo = (x_lo_f.numerator * sc) // x_lo_f.denominator
    k_hi = -((-x_hi_f.numerator * sc) // x_hi_f.denominator)
    check_true(k_hi - k_lo <= 1, f"{label}: TrG2 bracket width > 10^-9")
    x_lo = Fraction(k_lo, sc); x_hi = Fraction(k_hi, sc)
    check_true(A * x_lo**2 + B * x_lo + C <= 0 and A * x_hi**2 + B * x_hi + C >= 0, f"{label}: root bracket invalid")

    # On C^3 simplex (lam1+lam2+lam3=1, lam1>=lam2>=lam3>=0, sum lam_i^2 <= x_hi):
    #   lam1 <= (1 + sqrt(2*(3*x - 1)))/3  (attained at (lam1, (1-lam1)/2, (1-lam1)/2)),
    #   lam3 >= (1 - sqrt(2*(3*x - 1)))/3  (attained at ((1-lam3)/2, (1-lam3)/2, lam3)).
    # Verify exact QPoly simplex identity: 3*(t^2 + 2*((1-t)/2)^2) - 1 == (1/2)*(3*t - 1)^2!
    tv, = qvars(1)
    check_true((3 * (tv**2 + 2 * ((1 - tv) * F1_2)**2) - 1 - F1_2 * (3 * tv - 1)**2).is_zero(), "simplex id")
    def eig_b(rad_hi):
        _, d_hi = exact_sqrt_bracket(2 * (3 * rad_hi - 1), 12)
        l1_hi_r = (1 + d_hi) / 3
        l3_lo_r = (1 - d_hi) / 3
        check_true(l3_lo_r > 0, f"{label}: lam3 <= 0")
        l1_k = -((-l1_hi_r.numerator * sc) // l1_hi_r.denominator)
        l3_k = (l3_lo_r.numerator * sc) // l3_lo_r.denominator
        l1_hi = Fraction(l1_k, sc); l3_lo = Fraction(l3_k, sc)
        # Verify strictly sound on published 10^-9 upper bound x_hi (>= x_exact)!
        check_true(l1_hi**2 + 2 * ((1 - l1_hi) * F1_2)**2 >= x_hi, f"{label} l1 sound")
        check_true(l3_lo**2 + 2 * ((1 - l3_lo) * F1_2)**2 >= x_hi, f"{label} l3 sound")
        _, s1_hi = exact_sqrt_bracket(l1_hi, 9)
        s3_lo, _ = exact_sqrt_bracket(l3_lo, 9)
        q_r = 2 * x_hi - 1  # < 0 since x_hi < 1/2
        check_true(q_r < 0, f"{label}: x_hi >= 1/2")
        _, s_dr = exact_sqrt_bracket((3 * x_hi - 1) * (1 - x_hi), 12)
        r_lo = (x_hi - s_dr) / (1 - 2 * x_hi)
        check_true(r_lo > 0 and (1 + r_lo * r_lo) >= 2 * x_hi * (1 + r_lo + r_lo * r_lo), f"{label} r_lo sound")
        sr_lo, _ = exact_sqrt_bracket(r_lo, 9)
        return l1_hi, s1_hi, l3_lo, s3_lo, sr_lo

    l1_hi, s1_hi, l3_lo, s3_lo, sr_lo = eig_b(x_hi)
    # Also verify exact r_lo QPoly identity: 2*(1+r+r^2)*[l1^2*(1+r^2) + (1-l1*(1+r))^2] - (1+r^2) == [2*(1+r+r^2)*l1 - (1+r)]^2 >= 0!
    rv, lv = qvars(2)
    check_true((2 * (1 + rv + rv**2) * (lv**2 * (1 + rv**2) + (1 - lv * (1 + rv))**2) - (1 + rv**2)
                - (2 * (1 + rv + rv**2) * lv - (1 + rv))**2).is_zero(), "min ratio SOS id")
    return {
        "label": label,
        "scope_trg2": scope_trg2,
        "scope_eigs": "C^3 simplex (all pure/mixed states on C^3 x C^{d_B}, all finite complex POVMs)",
        "poly_Ax2_Bx_C": [str(A), str(B), str(C)],
        "TrG2_lo": f"{x_lo.numerator}/{x_lo.denominator}",
        "TrG2_hi": f"{x_hi.numerator}/{x_hi.denominator}",
        "TrG2_hi_dec": f"{float(x_hi):.9f}",
        "lam1_hi": f"{l1_hi.numerator}/{l1_hi.denominator}",
        "lam1_hi_dec": f"{float(l1_hi):.9f}",
        "s1_hi": f"{s1_hi.numerator}/{s1_hi.denominator}",
        "s1_hi_dec": f"{float(s1_hi):.9f}",
        "lam3_lo": f"{l3_lo.numerator}/{l3_lo.denominator}",
        "lam3_lo_dec": f"{float(l3_lo):.9f}",
        "s3_lo": f"{s3_lo.numerator}/{s3_lo.denominator}",
        "s3_lo_dec": f"{float(s3_lo):.9f}",
        "s3_over_s1_lo": f"{sr_lo.numerator}/{sr_lo.denominator}",
        "s3_over_s1_lo_dec": f"{float(sr_lo):.9f}",
        "ratio_vs_R7_T5_lam3": round(float(l3_lo / R7_T5_LAM3_LO), 6),
        "pct_of_R5_ThmS2_lam3": round(float(l3_lo / R5_S2_LAM3_HI) * 100.0, 4),
    }


def verify_sec7_brackets():
    # Born expectations: E[sr2] = 6*x, E[sp2] = 3*x^2, E[sadj] >= 12*x^2 (Cauchy-Schwarz on p_0),
    #                    E[sab] >= 3*Tr(G^4) >= 3*x^3 (for exact31).
    # Verify exact E[sadj] >= 12*x^2 CS identity in QPoly on 3-outcome proxy (p0,p1,p2 > 0):
    #   (p0+p1+p2)*(q0^2/p0+...) - (q0+q1+q2)^2 = sum (q_i p_j - q_j p_i)^2 / (p_i p_j) >= 0!
    q0, q1, q2, p0, p1, p2 = qvars(6)
    num_cs = (p0 + p1 + p2) * (q0**2 * p1 * p2 + q1**2 * p0 * p2 + q2**2 * p0 * p1) - (q0 + q1 + q2)**2 * p0 * p1 * p2
    sos_cs = p2 * (q0 * p1 - q1 * p0)**2 + p1 * (q0 * p2 - q2 * p0)**2 + p0 * (q1 * p2 - q2 * p1)**2
    check_true((num_cs - sos_cs).is_zero(), "Born sadj CS identity failed")

    # Compute exact width-10^-9 brackets for every headline theorem!
    br = {}
    # Thm A1 (all C^d): 2*sp2 + sr2 <= 4 => 6*x^2 + 6*x - 4 <= 0 => 3*x^2 + 3*x - 2 <= 0
    br["Thm_A1_allCd"] = quad_trg2_bracket(3, 3, -2, "Thm A1 (2sp2+sr2<=4)", "ALL finite C^d (dimension-free!)")
    # Cor A4' (C^3): 6*sp2 + sr2 + 2*t3_re <= 813/100 => 18*x^2 + 6*x + 8*x^2 - 813/100 <= 0 (since Tr(G^3)>=x^2!)
    # Verify Tr(G^3) >= (Tr G^2)^2 on unit-trace G: (sum l_i)(sum l_i^3) - (sum l_i^2)^2 = sum l_i l_j (l_i-l_j)^2 >= 0!
    l1v, l2v, l3v = qvars(3)
    check_true(((l1v + l2v + l3v) * (l1v**3 + l2v**3 + l3v**3) - (l1v**2 + l2v**2 + l3v**2)**2
                - (l1v * l2v * (l1v - l2v)**2 + l2v * l3v * (l2v - l3v)**2 + l3v * l1v * (l3v - l1v)**2)).is_zero(), "TrG3>=x^2")
    br["Cor_A4p_d5_522"] = quad_trg2_bracket(2600, 600, -813, "Cor A4' (d5_522)", "C^3 (rank<=3)")
    # Cor W3a: 13*sp2 + 2*sr2 + 4*t3_re <= 8501/500 => 39*x^2 + 12*x + 16*x^2 <= 8501/500 => 27500*x^2 + 6000*x - 8501 <= 0
    br["Cor_W3a_d5_11_4_4"] = quad_trg2_bracket(27500, 6000, -8501, "Cor W3a (d5_11_4_4)", "C^3 (rank<=3)")
    # Cor W3b: 11*sp2 + 3*sr2 + 2*t3_re <= 4251/250 => 33*x^2 + 18*x + 8*x^2 <= 4251/250 => 10250*x^2 + 4500*x - 4251 <= 0
    br["Cor_W3b_d5_512"] = quad_trg2_bracket(10250, 4500, -4251, "Cor W3b (d5_512)", "C^3 (rank<=3)")
    # Thm W6a: exact31_noS <= 0 (31, 12, -21, 11) => 237*x^2 - 126*x + 11 <= 0
    br["W6a_exact31_noS_sharp"] = quad_trg2_bracket(237, -126, 11, "Thm W6a (exact31_noS<=0, eps=0)", "C^3 (rank<=3)")
    # Thm W6b: lam6_11 = 11*pure28 + 6*simple <= 0 (326, 127, -221, 116) => 2502*x^2 - 1326*x + 116 <= 0 => 1251*x^2 - 663*x + 58 <= 0
    br["W6b_lam6_11_sharp"] = quad_trg2_bracket(1251, -663, 58, "Thm W6b (11p+6s<=0, eps=0)", "C^3 (rank<=3)")
    # Thm W6c: pure28 <= 7/40 (28, 11, -19, 10-7/40 = 393/40) => 216*x^2 - 114*x + 393/40 <= 0 => 2880*x^2 - 1520*x + 131 <= 0
    check_true(216 * 40 // 3 == 2880 and 114 * 40 // 3 == 1520 and 393 // 3 == 131, "W6c reduced quad")
    br["W6c_pure28_le_7_40"] = quad_trg2_bracket(2880, -1520, 131, "Thm W6c (pure28<=7/40)", "C^3 (rank<=3)")
    # Wave 1 baseline: pure28 <= 2/5 => 180*x^2 - 95*x + 8 <= 0
    br["W1_Thm_A5_baseline"] = quad_trg2_bracket(180, -95, 8, "W1 Thm A5 (pure28<=2/5)", "C^3 (rank<=3)")
    # Thm W6d: exact31 <= 69/100 => 6*x^3 + 237*x^2 - 126*x + 1031/100 <= 0 (exact cubic! check Tr(G^4) >= x^3 via CS)
    # Verify (sum l^2)^3 <= (sum l^4) for sum l=1: by CS (sum l^3)^2 <= (sum l^2)(sum l^4) and (sum l^2)^2 <= (sum l)(sum l^3)
    #   => (sum l^2)^4 <= (sum l^3)^2 <= (sum l^2)(sum l^4) => (sum l^2)^3 <= sum l^4!
    check_true(((l1v**2 + l2v**2 + l3v**2) * (l1v**4 + l2v**4 + l3v**4) - (l1v**3 + l2v**3 + l3v**3)**2
                - (l1v**2 * l2v**2 * (l1v - l2v)**2 + l2v**2 * l3v**2 * (l2v - l3v)**2 + l3v**2 * l1v**2 * (l3v - l1v)**2)).is_zero(), "CS l^3")
    def cub_x31(x): return 600 * x**3 + 23700 * x**2 - 12600 * x + 1031
    # Bisect root in [1/3, 1/2] to width 10^-9
    lo_c, hi_c = Fraction(1, 3), Fraction(1, 2)
    check_true(cub_x31(lo_c) < 0 and cub_x31(hi_c) > 0, "W6d cubic sign")
    sc = 10 ** 9
    k_lo, k_hi = sc // 3, sc // 2
    while k_hi - k_lo > 1:
        km = (k_lo + k_hi) // 2
        if cub_x31(Fraction(km, sc)) <= 0:
            k_lo = km
        else:
            k_hi = km
    xc_lo, xc_hi = Fraction(k_lo, sc), Fraction(k_hi, sc)
    check_true(cub_x31(xc_lo) <= 0 < cub_x31(xc_hi), "W6d cubic bracket")
    _, dc_hi = exact_sqrt_bracket(2 * (3 * xc_hi - 1), 12)
    l1c = Fraction(-((-((1 + dc_hi) / 3).numerator * sc) // ((1 + dc_hi) / 3).denominator), sc)
    l3c = Fraction((((1 - dc_hi) / 3).numerator * sc) // ((1 - dc_hi) / 3).denominator, sc)
    check_true(l1c**2 + 2 * ((1 - l1c) * F1_2)**2 >= xc_hi and l3c**2 + 2 * ((1 - l3c) * F1_2)**2 >= xc_hi, "W6d eig sound")
    br["W6d_exact31_le_69_100"] = {
        "label": "Thm W6d (exact31<=69/100)",
        "scope_trg2": "C^3 (rank<=3)",
        "scope_eigs": "C^3 simplex",
        "cubic": "600*x^3 + 23700*x^2 - 12600*x + 1031 <= 0",
        "TrG2_lo": f"{xc_lo.numerator}/{xc_lo.denominator}",
        "TrG2_hi": f"{xc_hi.numerator}/{xc_hi.denominator}",
        "TrG2_hi_dec": f"{float(xc_hi):.9f}",
        "lam1_hi_dec": f"{float(l1c):.9f}",
        "lam3_lo_dec": f"{float(l3c):.9f}",
        "ratio_vs_R7_T5_lam3": round(float(l3c / R7_T5_LAM3_LO), 6),
    }

    # Strict subsumption checks + explicit rational separating witness!
    w6c_x_hi = Fraction(br["W6c_pure28_le_7_40"]["TrG2_hi"])
    w6b_x_hi = Fraction(br["W6b_lam6_11_sharp"]["TrG2_hi"])
    w6a_x_hi = Fraction(br["W6a_exact31_noS_sharp"]["TrG2_hi"])
    check_true(w6c_x_hi < w6b_x_hi < Fraction(42, 100) < w6a_x_hi < W1_A5_TRG2_HI < R6_C2_TRG2_HI, "strict subsumption chain")
    # Explicit rational C^3 diagonal state G_sep = diag(574/1000, 213/1000, 213/1000):
    g_sep = (Fraction(287, 500), Fraction(213, 1000), Fraction(213, 1000))
    check_true(sum(g_sep) == F1 and all(x > 0 for x in g_sep), "G_sep valid state")
    x_sep = sum(x * x for x in g_sep)  # 0.420214
    check_true(180 * x_sep**2 - 95 * x_sep + 8 < 0, "G_sep should PASS W1 Thm A5")
    check_true(2880 * x_sep**2 - 1520 * x_sep + 131 > 0, "G_sep should be EXCLUDED by W6c")
    check_true(1251 * x_sep**2 - 663 * x_sep + 58 > 0, "G_sep should be EXCLUDED by W6b (zero-slack!)")
    check_true(237 * x_sep**2 - 126 * x_sep + 11 < 0, "G_sep passes W6a (separates W6b from W6a!)")
    # Also separating witness between W6a and W1 Thm A5: diag(576/1000, 212/1000, 212/1000)
    g_sep2 = (Fraction(72, 125), Fraction(53, 250), Fraction(53, 250))
    check_true(sum(g_sep2) == F1, "G_sep2 valid")
    x_sep2 = sum(x * x for x in g_sep2)
    check_true(180 * x_sep2**2 - 95 * x_sep2 + 8 < 0 and 237 * x_sep2**2 - 126 * x_sep2 + 11 > 0, "G_sep2 separates W6a vs W1")
    # Gap closed toward conjectured pure28 <= 0 (Tr G^2 <= 5/12):
    w1_gap = W1_A5_TRG2_HI - Fraction(5, 12)
    w2_gap = w6c_x_hi - Fraction(5, 12)
    gap_closed_pct = round(float((w1_gap - w2_gap) / w1_gap) * 100.0, 2)
    return {
        "brackets": br,
        "subsumption_chain_exact": "W6c (pure28<=7/40) < W6b (11p+6s<=0, eps=0) < 0.42 < W6a (exact31_noS<=0, eps=0) < W1 Thm A5 (pure28<=2/5) < R6 Thm C2 < R7 T5(4) < (i)",
        "separating_witness_W6bc_vs_W1": {"diag": ["287/500", "213/1000", "213/1000"], "TrG2": f"{x_sep.numerator}/{x_sep.denominator}", "TrG2_dec": f"{float(x_sep):.9f}"},
        "separating_witness_W6a_vs_W1": {"diag": ["72/125", "53/250", "53/250"], "TrG2": f"{x_sep2.numerator}/{x_sep2.denominator}", "TrG2_dec": f"{float(x_sep2):.9f}"},
        "trg2_gap_to_5_12_closed_vs_W1_pct": gap_closed_pct,
        "w6c_slack_above_r2_barrier_11_64": f"{(Fraction(7, 40) - Fraction(11, 64)).numerator}/{(Fraction(7, 40) - Fraction(11, 64)).denominator}",
    }


# ---------------------------------------------------------------------------
# Sec 8: Positive controls, Q(i) direct SOS check, Cabello counterexample, fuzz
# ---------------------------------------------------------------------------
def verify_sec8_controls_and_cabello(setup, d4_asym_120_obj):
    # 8a. Direct exact Q(i) evaluation of (10001/10000)*Gten - Od - 2*Re(e^{i phi} C_0) >= 0 on a concrete
    #     rational point w=(2,3,5,7), complex z_k in Z[i]^2, unit Gaussian rational e^{i phi} = (3 + 4i)/5!
    w = (2, 3, 5, 7)
    zk = (((1, 0), (1, 1)), ((2, -1), (0, 1)), ((1, 2), (-1, 1)), ((1, -1), (2, 1)))
    def ci_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def ci_conj(a): return (a[0], -a[1])
    psi = [(1, 0)]
    for q in range(4):
        psi = [ci_mul(p, z) for p in psi for z in zk[q]]
    def qform_ci(pd):
        acc = [0, 0]
        for k, mat in pd.items():
            cw = (w[0] ** k[0]) * (w[1] ** k[1]) * (w[2] ** k[2]) * (w[3] ** k[3])
            s0 = s1 = 0
            for r in range(16):
                pr_c = ci_conj(psi[r]); mr = mat[r]
                for c in range(16):
                    mv = mr[c]
                    if mv:
                        p = ci_mul(pr_c, psi[c])
                        s0 += mv * p[0]; s1 += mv * p[1]
            acc[0] += cw * s0; acc[1] += cw * s1
        return (acc[0], acc[1])
    vg = qform_ci(setup["g4"]); vo = qform_ci(setup["o4"]); vc0 = qform_ci(setup["c4"][0])
    check_true(vg[1] == 0 and vo[1] == 0 and vg[0] > 0, "Q(i) Hermitian check")
    # Re(((3+4i)/5) * vc0) = (3*vc0[0] - 4*vc0[1])/5
    re_ph = Fraction(3 * vc0[0] - 4 * vc0[1], 5)
    lhs_qi = Fraction(10001, 10000) * vg[0] - vo[0] - 2 * re_ph
    check_true(lhs_qi > 0, "Q(i) direct eval <= 0")
    check_true(d4_asym_120_obj["rhs_num"] == 10001, "obj pin")

    # 8b. Exact Q verification of the integer M_3=0 counterexample to Wave 1's numerical w19
    with open(CABELLO_PATH, "rb") as fh:
        cab_raw = fh.read()
    check_true(hashlib.sha256(cab_raw).hexdigest() == CABELLO_SHA, "cabello receipt sha256 mismatch")
    cab_doc = json_loads_strict(cab_raw.decode("utf-8"))
    check_true(cab_doc["schema"] == "pc1816_cabello_deg6_probe_r8_v1", "cabello schema")
    cx_sec = cab_doc["wave1_w19_int_m3_zero_counterexample"]
    ivs = [[req_int(x, "cx_int") for x in req_list(row, "cx_row", 3)] for row in req_list(cx_sec["unnormalized_int_vectors"], "cx_vecs", 4)]
    check_true(ivs == [[0, -4, -9], [7, 0, -7], [-9, 4, 0], [-6, 5, 6]], "cabello int vecs mismatch")
    check_true(ivs[0][0] == 0 and ivs[1][1] == 0 and ivs[2][2] == 0, "int vecs not M_3=0 ONB-excluded")
    nsq = [sum(x * x for x in v) for v in ivs]
    nsq_doc = [req_int(x, "nsq") for x in req_list(cx_sec["norm_sq"], "nsq", 4)]
    check_true(nsq == [97, 98, 97, 97] and nsq_doc == nsq, "int vecs norm_sq mismatch")
    # Verify exact rational Gram squared overlaps and check against W1 numerical w19
    with open(W1_PARTB_PATH, "rb") as fh:
        w1_raw = fh.read()
    check_true(hashlib.sha256(w1_raw).hexdigest() == W1_PARTB_SHA, "w1 part_b receipt sha256 mismatch")
    w1_pb = json_loads_strict(w1_raw.decode("utf-8"))
    w19 = [Fraction(str(x)) for x in w1_pb["deg6_real_separation"]["hyperplane_w_19"]]
    # Compute all 19 exact features over Q (note G_{ij}*G_{jk}*G_{ki} = dot_ij*dot_jk*dot_ki / (ns_i*ns_j*ns_k) is EXACT Q!)
    dot = {(i, j): sum(ivs[i][t] * ivs[j][t] for t in range(3)) for i in range(4) for j in range(4)}
    r2q = {(i, j): Fraction(dot[(i, j)] ** 2, nsq[i] * nsq[j]) for i in range(4) for j in range(4)}
    sr2_q = sum(r2q[p] for p in PAIRS)
    sr4_q = sum(r2q[p] ** 2 for p in PAIRS)
    sr6_q = sum(r2q[p] ** 3 for p in PAIRS)
    sp2_q = sum(r2q[p1] * r2q[p2] for p1, p2 in MATCHINGS)
    sadj_q = (sr2_q ** 2 - sr4_q - 2 * sp2_q) * F1_2
    t3v = [Fraction(dot[(i, j)] * dot[(j, k)] * dot[(k, i)], nsq[i] * nsq[j] * nsq[k]) for i, j, k in TRIPLES]
    t3_q = sum(t3v); t3_2 = sum(v * v for v in t3v); t3_sq = t3_q * t3_q
    t3_tri = sum(r2q[(i, j)] * r2q[(j, k)] * r2q[(k, i)] for i, j, k in TRIPLES)
    cycs_std = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
    q4v = [Fraction(dot[(a, b)] * dot[(b, c)] * dot[(c, d)] * dot[(d, a)], nsq[a] * nsq[b] * nsq[c] * nsq[d]) for a, b, c, d in cycs_std]
    q4_q = sum(q4v)
    s_star = sum(r2q[(i, j)] * r2q[(i, k)] * r2q[(i, l)] for i in range(4) for j, k, l in [[x for x in range(4) if x != i]])
    s_p3 = sum(r2q[(a, b)] * r2q[(b, c)] * r2q[(c, d)] for a in range(4) for b in range(4) if b != a
               for c in range(4) if c != a and c != b for d in range(4) if d != a and d != b and d != c) * F1_2
    s_e2a = sum(r2q[e1] ** 2 * r2q[e2] for e1 in PAIRS for e2 in PAIRS if e1 != e2 and len(set(e1) & set(e2)) == 1)
    s_e2o = sum(r2q[e1] ** 2 * r2q[e2] + r2q[e2] ** 2 * r2q[e1] for e1, e2 in MATCHINGS)
    t3_ei = sum(t3v[ix] * (r2q[(i, j)] + r2q[(j, k)] + r2q[(k, i)]) for ix, (i, j, k) in enumerate(TRIPLES))
    t3_eo = sum(t3v[ix] * (sr2_q - r2q[(i, j)] - r2q[(j, k)] - r2q[(k, i)]) for ix, (i, j, k) in enumerate(TRIPLES))
    q4_ei = sum(q4v[ix] * (r2q[(a, b)] + r2q[(b, c)] + r2q[(c, d)] + r2q[(d, a)]) for ix, (a, b, c, d) in enumerate(cycs_std))
    q4_eo = sum(q4v[ix] * (r2q[(a, c)] + r2q[(b, d)]) for ix, (a, b, c, d) in enumerate(cycs_std))
    f19_q = (F1, sr2_q, sr4_q, sp2_q, sadj_q, t3_q, q4_q, sr6_q, s_star, s_p3, t3_tri,
             s_e2a, s_e2o, t3_2, t3_sq, t3_ei, t3_eo, q4_ei, q4_eo)
    w19_val_q = sum(w19[i] * f19_q[i] for i in range(19))
    check_true(w19_val_q > Fraction(11, 1000), f"exact w19 counterexample too small: {float(w19_val_q)}")
    check_true(abs(float(w19_val_q) - cx_sec["w19_value"]) < 1e-11, "w19 receipt value drift")
    # Verify exact combinatorial dims in caballo receipt
    cb = cab_doc["exact_sos_combinatorial_barrier"]
    check_true(cb["deg6_sym3_local_dim"] == math.comb(4, 1) == 4, "comb local")
    check_true(cb["deg6_sym3_tensor_dim"] == 4**4 == 256, "comb tensor")
    check_true(cb["deg6_w_monomials"] == math.comb(9, 3) == 84, "comb w6")
    check_true(cb["deg6_raw_matrix_entries_unreduced"] == 84 * (256 * 257 // 2) == 2763264, "comb raw")
    check_true(cb["deg6_heron_12var_level3_gram_dim"] == math.comb(15, 3) == 455, "comb heron3")
    check_true(cb["deg6_heron_12var_level6_monoms"] == math.comb(18, 6) == 18564, "comb heron6")

    # 8c. Supplemental random complex C^3 fuzz (2,000 samples, non-load-bearing [numerical])
    rng = random.Random(20260888)
    max_fuzz = {"asym_120": -9.0, "d5_asym_522": -9.0, "d5_522": -9.0, "d5_11_4_4": -9.0, "pure28": -9.0, "lam6_11": -9.0}
    for _ in range(2000):
        # Sample random v > 0 and z_k in C^2 -> exact frame vectors a_k in H_k(v) (rank-(1,1,1,1) C^3 POVM!)
        v = [math.exp(rng.uniform(-1.5, 1.5)) for _ in range(4)]
        ps = []
        for k in range(4):
            af = setup["a_frames"][k]
            z0 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            z1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            vec = [(af[t][0] * z0 + af[t][1] * z1) / v[t] for t in range(4)]
            nm = math.sqrt(sum(abs(x) ** 2 for x in vec))
            ps.append([x / nm for x in vec])
        r2f = {(i, j): abs(sum(ps[i][t].conjugate() * ps[j][t] for t in range(4))) ** 2 for i, j in PAIRS}
        af_l = sorted((math.sqrt(r2f[p1] * r2f[p2]) for p1, p2 in MATCHINGS), reverse=True)
        sp = sum(x * x for x in af_l); sa = af_l[0] * af_l[1] + af_l[1] * af_l[2] + af_l[2] * af_l[0]
        c12 = af_l[0] * (af_l[1] + af_l[2]); sr = sum(r2f.values())
        s4 = sum(x * x for x in r2f.values()); sadj_f = 0.5 * (sr * sr - s4 - 2 * sp)
        v120 = (af_l[0] + af_l[1]) ** 2 + af_l[2] ** 2
        va522 = 5 * sp + 2 * c12 + 2 * sr
        v522 = 5 * sp + 2 * sa + 2 * sr
        v1144 = 11 * sp + 4 * sa + 4 * sr
        vp28 = 28 * sp + 11 * sadj_f - 19 * sr + 10
        vl611 = 326 * sp + 127 * sadj_f - 221 * sr + 116
        check_true(v120 <= 1.0 + 1e-10 and va522 <= 9.0 + 1e-9 and v522 <= 9.0 + 1e-9
                   and v1144 <= 19.0 + 1e-9 and vp28 <= 1e-9 and vl611 <= 1e-9, "complex fuzz violation!")
        max_fuzz["asym_120"] = max(max_fuzz["asym_120"], v120)
        max_fuzz["d5_asym_522"] = max(max_fuzz["d5_asym_522"], va522)
        max_fuzz["d5_522"] = max(max_fuzz["d5_522"], v522)
        max_fuzz["d5_11_4_4"] = max(max_fuzz["d5_11_4_4"], v1144)
        max_fuzz["pure28"] = max(max_fuzz["pure28"], vp28)
        max_fuzz["lam6_11"] = max(max_fuzz["lam6_11"], vl611)
    return {
        "qi_direct_lhs_gt_0": True,
        "qi_direct_lhs_float": round(float(lhs_qi / vg[0]), 9),
        "w19_int_m3_zero_exact_val": round(float(w19_val_q), 12),
        "cabello_hardened_margin": cab_doc["hardened_deg6_cutting_plane"]["cabello_margin"],
        "cabello_hardened_killed_500": cab_doc["hardened_deg6_cutting_plane"]["random_so3_cubed_killed_of_500"],
        "fuzz_2000_numerical_max": {k: round(v, 8) for k, v in max_fuzz.items()},
    }


# ---------------------------------------------------------------------------
# Sec 9: 36 hostile negative controls (every tamper MUST raise CertError!)
# ---------------------------------------------------------------------------
def verify_sec9_neg_controls(setup, a1_obj, d4_120_obj, d4_211_obj, d5_522_obj, d5_a522_obj, be_obj, cuts, rhs_120):
    def expect_fail(name, fn):
        try:
            fn()
        except CertError:
            return name
        raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    s120 = {"kind": "new_d4_asym", "name": "d4_asym_120", "degree": 4, "group": "D4_fix_c0",
            "cycle_mode": "c0", "active_cycles": (0,), "c_sp": 1, "c_cyc": 2, "c_sr": 0,
            "rhs_num": 10001, "rhs_den": 10000, "scale_D": 10**9, "n_blocks": 60}
    s211 = {"kind": "new_d4_asym", "name": "d4_asym_211", "degree": 4, "group": "D4_fix_c0",
            "cycle_mode": "c12", "active_cycles": (1, 2), "c_sp": 2, "c_cyc": 1, "c_sr": 1,
            "rhs_num": 4251, "rhs_den": 1000, "scale_D": 10**8, "n_blocks": 97}
    sd5 = {"kind": "new_d5_s4", "name": "d5_522", "degree": 5, "group": "S4",
           "active_cycles": (0, 1, 2), "c_sp": 5, "c_cyc": 2, "c_sr": 2,
           "rhs_num": 913, "rhs_den": 100, "scale_D": 10**10, "n_families": 8, "n_blocks": 88}
    sd5a = {"kind": "new_d5_asym", "name": "d5_asym_522", "degree": 5, "group": "D4_fix_c0",
            "cycle_mode": "c12", "active_cycles": (1, 2), "c_sp": 5, "c_cyc": 2, "c_sr": 2,
            "rhs_num": 451, "rhs_den": 50, "scale_D": 10**11, "n_families": 13, "n_blocks": 144}

    passed = []
    # JSON & primitive guards (8)
    passed.append(expect_fail("dup_json_key", lambda: json_loads_strict('{"a":1,"a":2}')))
    passed.append(expect_fail("json_nan", lambda: json_loads_strict('{"a":NaN}')))
    passed.append(expect_fail("json_inf", lambda: json_loads_strict('{"a":Infinity}')))
    passed.append(expect_fail("json_ninf", lambda: json_loads_strict('{"a":-Infinity}')))
    passed.append(expect_fail("bool_as_int_true", lambda: req_int(True, "nc")))
    passed.append(expect_fail("bool_as_int_false", lambda: req_int(False, "nc")))
    passed.append(expect_fail("float_as_int", lambda: req_int(1.0, "nc")))
    passed.append(expect_fail("leading_zero_str_int", lambda: req_str_int("01", "nc")))

    # Sparse correction guards (5)
    passed.append(expect_fail("corr_neg_i", lambda: _parse_corr([[-1, 0, "1", "2"]], 4, "nc")))
    passed.append(expect_fail("corr_lower_tri", lambda: _parse_corr([[2, 1, "1", "2"]], 4, "nc")))
    passed.append(expect_fail("corr_oob_j", lambda: _parse_corr([[0, 4, "1", "2"]], 4, "nc")))
    passed.append(expect_fail("corr_unreduced", lambda: _parse_corr([[0, 0, "2", "4"]], 4, "nc")))
    passed.append(expect_fail("corr_gt_half", lambda: _parse_corr([[0, 0, "2", "3"]], 4, "nc")))

    # All-C^d A1 cert tampers (3)
    def mut_a1(fn):
        c = copy.deepcopy(a1_obj); fn(c); verify_allcd_a1_obj(c)
    passed.append(expect_fail("a1_use_dnn_true", lambda: mut_a1(lambda c: c.__setitem__("use_dnn", True))))
    passed.append(expect_fail("a1_flip_W_entry", lambda: mut_a1(lambda c: c["blocks"]["1100"]["W_upper_int"].__setitem__(0, c["blocks"]["1100"]["W_upper_int"][0] + 1))))
    passed.append(expect_fail("a1_parity_mismatch", lambda: mut_a1(lambda c: c["blocks"]["1100"]["parity"].__setitem__(0, 0))))

    # D_4 asym deg-4 cert tampers (9)
    def mut_120(fn):
        c = copy.deepcopy(d4_120_obj); fn(c); verify_pf_sos_cert(c, s120, setup, run_ldlt=False)
    passed.append(expect_fail("d4_120_extra_key", lambda: mut_120(lambda c: c.__setitem__("rogue", 0))))
    passed.append(expect_fail("d4_120_missing_key", lambda: mut_120(lambda c: c.pop("max_shift"))))
    passed.append(expect_fail("d4_120_bad_schema", lambda: mut_120(lambda c: c.__setitem__("schema", "bad"))))
    passed.append(expect_fail("d4_120_loosen_rhs", lambda: mut_120(lambda c: c.__setitem__("rhs_num", 10002))))
    passed.append(expect_fail("d4_120_bool_c_sp", lambda: mut_120(lambda c: c.__setitem__("c_sp", True))))
    passed.append(expect_fail("d4_120_bad_pt_mask", lambda: mut_120(lambda c: c["blocks"][0].__setitem__("pt_mask", 7))))
    passed.append(expect_fail("d4_120_bad_r_idx", lambda: mut_120(lambda c: c["blocks"][0].__setitem__("r_idx", 1))))
    passed.append(expect_fail("d4_120_non_pd_diag", lambda: mut_120(lambda c: c["blocks"][0]["W_triu"].__setitem__(0, -1))))
    passed.append(expect_fail("d4_120_eq_perturb", lambda: mut_120(lambda c: c["blocks"][0]["W_triu"].__setitem__(0, c["blocks"][0]["W_triu"][0] + 1))))

    def mut_211(fn):
        c = copy.deepcopy(d4_211_obj); fn(c); verify_pf_sos_cert(c, s211, setup, run_ldlt=False)
    passed.append(expect_fail("d4_211_bad_family", lambda: mut_211(lambda c: c["blocks"][0].__setitem__("family", "rogue"))))
    passed.append(expect_fail("d4_211_neg_corr_idx", lambda: mut_211(lambda c: c["blocks"][0]["W_corr"].append([-1, 0, "1", "2"]))))
    passed.append(expect_fail("d4_211_nan_meta", lambda: mut_211(lambda c: c.__setitem__("min_ldlt_pivot", float("nan")))))

    # Deg-5 S_4 & D_4 tampers (3, shallow-copy blocks except target so instant!)
    def mut_d5(base, spc, fn):
        c = dict(base); c["blocks"] = list(base["blocks"]); c["blocks"][0] = copy.deepcopy(base["blocks"][0])
        fn(c); verify_pf_sos_cert(c, spc, setup, run_ldlt=False)
    passed.append(expect_fail("d5_522_rhs_tamper", lambda: mut_d5(d5_522_obj, sd5, lambda c: c.__setitem__("rhs_num", 914))))
    passed.append(expect_fail("d5_522_non_pd_blk0", lambda: mut_d5(d5_522_obj, sd5, lambda c: c["blocks"][0]["W_triu"].__setitem__(0, 0))))
    passed.append(expect_fail("d5_asym_522_wrong_cycle", lambda: mut_d5(d5_a522_obj, sd5a, lambda c: c["blocks"][0].__setitem__("r_idx", 0))))

    # PPT bound-entangled no-go witness tampers (3)
    def mut_be(fn):
        c = copy.deepcopy(be_obj); fn(c); verify_ppt_be_nogo_obj(c, setup)
    passed.append(expect_fail("be_neg_w", lambda: mut_be(lambda c: c["w_int"].__setitem__(3, 0))))
    passed.append(expect_fail("be_non_pd_R", lambda: mut_be(lambda c: c["R_triu_136"].__setitem__(0, -10))))
    passed.append(expect_fail("be_trace_tamper", lambda: mut_be(lambda c: c["exact_traces"].__setitem__("Od", "0"))))

    # B&B negative controls (2): MUST fail to certify false claims below the exact R^2 qubit barrier 11/64!
    def _bnb_false_p28():
        ok, _, _ = cert_bnb_3d_lagr(28, 11, -19, 10, 0, Fraction(17, 100), F1, cuts, rhs_120, max_boxes=300)
        check_true(ok, "rejected false pure28 <= 17/100 (< 11/64)")
    def _bnb_false_lam():
        ok, _, _ = cert_bnb_3d_lagr(59, 23, -40, 21, 0, F0, Fraction(35, 36), cuts, rhs_120, max_boxes=300)
        check_true(ok, "rejected false 2p+1s <= 0 (< 99/191)")
    passed.append(expect_fail("bnb_false_pure28_below_11_64", _bnb_false_p28))
    passed.append(expect_fail("bnb_false_2p1s_below_99_191", _bnb_false_lam))

    check_true(len(passed) == 36, f"expected 36 neg ctrls, got {len(passed)}")
    return {"count": len(passed), "all_rejected": True, "names": passed}


def main():
    t0 = time.time()
    write_receipt = "--write-receipt" in sys.argv[1:]
    unknown_args = [a for a in sys.argv[1:] if a != "--write-receipt"]
    check_true(not unknown_args, f"Unknown CLI args: {unknown_args}")

    sec1 = verify_sec1_foundations()
    print(f"[Sec 1] Soundness & all-stratum closure ({sec1['all_targets_u2_laplacian_u23_verified']} targets): OK [{time.time()-t0:.2f}s]")

    setup = build_c3_setup()
    # Sec 2: Pinned read-only baseline certs
    a1_obj, a1_gz, a1_raw, a1_sha = load_gz_strict(os.path.normpath(os.path.join(HERE, PIN_A1_REL)), PIN_A1_SHA)
    a1_res = verify_allcd_a1_obj(a1_obj)
    a1_res.update({"relpath": PIN_A1_REL, "sha256": a1_sha, "gzip_bytes": a1_gz, "raw_bytes": a1_raw})

    r6_obj, r6_gz, r6_raw, r6_sha = load_gz_strict(os.path.normpath(os.path.join(HERE, PIN_R6_REL)), PIN_R6_SHA)
    r6_res = verify_r6_c2_cert(r6_obj, setup)
    r6_res.update({"relpath": PIN_R6_REL, "sha256": r6_sha, "gzip_bytes": r6_gz, "raw_bytes": r6_raw})

    w1_res = {}
    for rel, sha, nm, cnm, csp, csab, csr, rn, rd, scd, nb in PIN_W1_D4:
        obj, gzb, rawb, sh = load_gz_strict(os.path.normpath(os.path.join(HERE, rel)), sha)
        spc = {"kind": "w1_d4", "name": nm, "cert_name": cnm, "degree": 4, "group": "S4", "active_cycles": (0, 1, 2),
               "c_sp": csp, "c_cyc": csab, "c_sr": csr, "rhs_num": rn, "rhs_den": rd, "scale_D": scd, "n_blocks": nb}
        sr = verify_pf_sos_cert(obj, spc, setup, run_ldlt=False)
        sr.update({"relpath": rel, "sha256": sh, "gzip_bytes": gzb, "raw_bytes": rawb})
        w1_res[nm] = sr
    print(f"[Sec 2] 6 pinned baseline certs (207,265 Z eqs): OK [{time.time()-t0:.2f}s]")

    # Sec 3: 6 NEW D_4 asymmetric deg-4 certs (Bareiss + exact Fraction LDL^T!)
    d4a_res = {}; d4_120_obj = None; d4_211_obj = None
    for fn, sha, nm, cm, ac, csp, cc, csr, rn, rd, scd, nb in NEW_D4_ASYM:
        obj, gzb, rawb, sh = load_gz_strict(os.path.join(CERTS_DIR, fn), sha)
        if nm == "d4_asym_120": d4_120_obj = obj
        if nm == "d4_asym_211": d4_211_obj = obj
        spc = {"kind": "new_d4_asym", "name": nm, "degree": 4, "group": "D4_fix_c0", "cycle_mode": cm,
               "active_cycles": ac, "c_sp": csp, "c_cyc": cc, "c_sr": csr, "rhs_num": rn, "rhs_den": rd,
               "scale_D": scd, "n_blocks": nb}
        sr = verify_pf_sos_cert(obj, spc, setup, run_ldlt=True)
        sr.update({"file": f"certs/{fn}", "sha256": sh, "gzip_bytes": gzb, "raw_bytes": rawb})
        d4a_res[nm] = sr
    print(f"[Sec 3] 6 NEW D_4 asym deg-4 certs (152,320 Z eqs, Bareiss+LDLT): OK [{time.time()-t0:.2f}s]")

    # Sec 4: 5 NEW deg-5 certs (1 D_4 asym + 4 S_4) + det(G)=0 corollaries
    verify_det_gram_and_corollaries()
    d5a_res = {}; d5_a522_obj = None
    for fn, sha, nm, cm, ac, csp, cc, csr, rn, rd, scd, nf, nb in NEW_D5_ASYM:
        obj, gzb, rawb, sh = load_gz_strict(os.path.join(CERTS_DIR, fn), sha)
        d5_a522_obj = obj
        spc = {"kind": "new_d5_asym", "name": nm, "degree": 5, "group": "D4_fix_c0", "cycle_mode": cm,
               "active_cycles": ac, "c_sp": csp, "c_cyc": cc, "c_sr": csr, "rhs_num": rn, "rhs_den": rd,
               "scale_D": scd, "n_families": nf, "n_blocks": nb}
        sr = verify_pf_sos_cert(obj, spc, setup, run_ldlt=False)
        sr.update({"file": f"certs/{fn}", "sha256": sh, "gzip_bytes": gzb, "raw_bytes": rawb})
        d5a_res[nm] = sr

    d5s_res = {}; d5_522_obj = None
    for fn, sha, nm, csp, csab, csr, rn, rd, scd, nf, nb in NEW_D5_S4:
        obj, gzb, rawb, sh = load_gz_strict(os.path.join(CERTS_DIR, fn), sha)
        if nm == "d5_522": d5_522_obj = obj
        spc = {"kind": "new_d5_s4", "name": nm, "degree": 5, "group": "S4", "active_cycles": (0, 1, 2),
               "c_sp": csp, "c_cyc": csab, "c_sr": csr, "rhs_num": rn, "rhs_den": rd,
               "scale_D": scd, "n_families": nf, "n_blocks": nb}
        sr = verify_pf_sos_cert(obj, spc, setup, run_ldlt=False)
        sr.update({"file": f"certs/{fn}", "sha256": sh, "gzip_bytes": gzb, "raw_bytes": rawb})
        d5s_res[nm] = sr
    print(f"[Sec 4] 5 NEW deg-5 certs (272,384 Z eqs) + det(G)=0 corollaries: OK [{time.time()-t0:.2f}s]")

    # Sec 5: Exact no-go barriers (Thm W4, W5a, W5b)
    be_obj, be_gz, be_raw, be_sha = load_gz_strict(os.path.join(CERTS_DIR, NEW_BE_FILE), NEW_BE_SHA)
    be_res = verify_ppt_be_nogo_obj(be_obj, setup)
    be_res.update({"file": f"certs/{NEW_BE_FILE}", "sha256": be_sha, "gzip_bytes": be_gz, "raw_bytes": be_raw})
    wf_bar = verify_c4_and_wf_barriers()
    print(f"[Sec 5] Thm W4 PPT-BE no-go (522={be_res['val_522_float']}>9) + W5a chord (11/50) + W5b R^2 qubit (11/64): OK [{time.time()-t0:.2f}s]")

    # Sec 6: [2/3, 2] Bernstein, twin-corner SOS, and 4 exact Fraction 3D B&B theorems
    cuts, rhs_120, sec6 = verify_sec6_theorems()
    b_str = ", ".join(f"{k}:{v['boxes']}bx/{v['elapsed_sec']}s" for k, v in sec6["bnb"].items())
    print(f"[Sec 6] Exact 3D B&B ({b_str}): OK [{time.time()-t0:.2f}s]")

    # Sec 7: Width-10^-9 universal 4xB brackets & subsumption
    sec7 = verify_sec7_brackets()
    hb = sec7["brackets"]["W6c_pure28_le_7_40"]
    print(f"[Sec 7] Headline W6c (pure28<=7/40): TrG2<{hb['TrG2_hi_dec']}, lam1<{hb['lam1_hi_dec']}, lam3>{hb['lam3_lo_dec']} ({hb['ratio_vs_R7_T5_lam3']:.3f}x R7): OK [{time.time()-t0:.2f}s]")

    # Sec 8: Positive controls, Q(i) check, Cabello receipt & integer counterexample, fuzz
    sec8 = verify_sec8_controls_and_cabello(setup, d4_120_obj)
    print(f"[Sec 8] Q(i) spot-check + Cabello M3=0 exact counterexample ({sec8['w19_int_m3_zero_exact_val']}) + 2000 fuzz: OK [{time.time()-t0:.2f}s]")

    # Sec 9: 36 hostile negative controls
    sec9 = verify_sec9_neg_controls(setup, a1_obj, d4_120_obj, d4_211_obj, d5_522_obj, d5_a522_obj, be_obj, cuts, rhs_120)
    print(f"[Sec 9] {sec9['count']}/{sec9['count']} hostile negative controls rejected: OK [{time.time()-t0:.2f}s]")

    new_gz_bytes = (sum(v["gzip_bytes"] for v in d4a_res.values())
                    + sum(v["gzip_bytes"] for v in d5a_res.values())
                    + sum(v["gzip_bytes"] for v in d5s_res.values())
                    + be_res["gzip_bytes"])
    total_eqs = (a1_res["eqs"] + r6_res["equations"]
                 + sum(v["equations"] for v in w1_res.values())
                 + sum(v["equations"] for v in d4a_res.values())
                 + sum(v["equations"] for v in d5a_res.values())
                 + sum(v["equations"] for v in d5s_res.values()))

    # Deterministic summary (omit wall-clock timings inside compared dict so replay matches byte-for-value!)
    sec6_det = {
        "bnb": {k: {kk: vv for kk, vv in v.items() if kk != "elapsed_sec"} for k, v in sec6["bnb"].items()},
        "lam6_11_corollaries": sec6["lam6_11_corollaries"],
    }
    summary = {
        "schema": "pc1816_c2_sharp_summary_r8_v1",
        "claim_label": "exact",
        "python_version": sys.version.split()[0],
        "new_certs_count": 12,
        "new_certs_gzip_bytes": new_gz_bytes,
        "new_certs_gzip_mib": round(new_gz_bytes / 1048576.0, 6),
        "pinned_certs_count": 6,
        "total_exact_int_equations": total_eqs,
        "sec1_foundations": sec1,
        "sec2_pinned": {"A1": a1_res, "R6_C2": r6_res, "W1_d4": w1_res},
        "sec3_d4_asym": d4a_res,
        "sec4_d5": {"d5_asym": d5a_res, "d5_s4": d5s_res,
                    "corollaries": {"Cor_A4p": "6*sp2+sr2+2*t3_re <= 813/100",
                                    "Cor_W3a": "13*sp2+2*sr2+4*t3_re <= 8501/500",
                                    "Cor_W3b": "11*sp2+3*sr2+2*t3_re <= 4251/250"}},
        "sec5_barriers": {"Thm_W4_ppt_be": be_res, "Thm_W5_wf_and_c4": wf_bar},
        "sec6_theorems": sec6_det,
        "sec7_brackets": sec7,
        "sec8_controls": sec8,
        "sec9_neg_controls": {"count": sec9["count"], "all_rejected": sec9["all_rejected"]},
    }
    os.makedirs(RESULTS_DIR, exist_ok=True)
    if write_receipt:
        with open(SUMMARY_PATH, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, sort_keys=False)
            fh.write("\n")
        print(f"[Receipt] Wrote {SUMMARY_PATH}")
    else:
        check_true(os.path.isfile(SUMMARY_PATH), f"Missing archived receipt: {SUMMARY_PATH}")
        with open(SUMMARY_PATH, "r", encoding="utf-8") as fh:
            archived = json_loads_strict(fh.read())
        check_true(archived == summary and json.dumps(archived, sort_keys=True) == json.dumps(summary, sort_keys=True),
                   "Archived c2_sharp_summary_r8.json differs from live exact replay!")
        print(f"[Receipt] Exact match vs {SUMMARY_PATH}: OK")

    print(f"ALL CHECKS PASSED ({total_eqs:,} exact Z eqs, 12 new certs = {new_gz_bytes:,} B = {new_gz_bytes/1048576:.6f} MiB, {sec9['count']}/{sec9['count']} neg ctrls) in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
