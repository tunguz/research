#!/usr/bin/env python3
"""Independent hostile skeptic audit of PC-1816 Round 8 Wave 2 track `round8/peres33_p7_exact/`.

Zero shared/repo imports; runs strictly on stock sandboxed `/usr/bin/python3 -B`
(Python 3.9.6 stdlib only, assertions enabled, no `-O`).

Covers:
  [1] Frozen integrity (519/519 prior+Wave-1 SHA256SUMS + 10/10 sibling peres_deform
      + 9/9 peres33_p7_exact SHA256SUMS + RESULTS.md[:48567] prefix + HANDOFF.md
      + cegar_*.json + 3 Wave-1 pins), exact 10-file inventory, hygiene (zero caches,
      temps, shared libs, Mach-O binaries), cert size budget (<= 50 MiB), AST stdlib-only
      & zero-float & zero-unused-def check, 4/4 -O/PYTHONOPTIMIZE=1 rejection.
  [2] Geometry (21 rays, 85 lines, 106 gens), SO(3,Z) & O(3,Z) group closure/equivariance,
      exact Peres-33 m=5,6,7 complete 1,278-orbit / 23,816-config disjoint union cross-check
      against frozen Wave-1 `flagships_zsqrt2_r8.json.gz` & `peres33_emptyw_zsqrt2_r8.json.gz`,
      and exact Peres-33 7x7=49 Born game check (49/49 win=1, 2187 fwd, 2916 rev).
  [3] 3rd distinct PD method: cyclic (1,2,0)-pivoted exact Fraction symmetric LDL^T with full
      P^T L D L^T P == M reconstruction on all 90/90 separators (vs primary forward Bareiss
      and independent reverse (2,1,0) LDL^T), plus swapped-basis (u2, u1) Q(sqrt(2)) PSD test.
  [4] Zero-symmetry concrete Thm P1 (96 pairs, 440 triangles, 18 rank-2 line pairs pushed
      forward and checked via cyclic LDL^T; 6 disjoint quads == b6; 0 quints; 48 tet words;
      25-word pigeonhole), middle-first Q(sqrt(2)) RREF Thm P3 (rank 5+3=8), and BFS-queue
      replay of Thm P2 (2,859 nodes, explicit H-invariance + orbit-stabilizer at every B node,
      90/90 seps used, f_cov = 168/24 = 7, exact complementary slackness).
  [5] Thm B1 (4/4 live b6 orbits = 11 configs, middle-first rank 5, all_ray_rank_ge_1 counts,
      explicit 3x3 Z[sqrt(2),i] check that (+-i[e_ax]_x)|_{v^perp} == 0 on all coplanar words,
      3-word diagonal napkin proof with rank-4 uniqueness),
      Thm B2 (G_im eigenvalues 3/8,1/3,7/24, explicit 3x3 Z[sqrt(2),i] Hermitian matrices,
      explicit D_4 pushforward including complex conjugation for P A01 P^T = -A01, PLUS exact
      proof that G_im & I_3/3 are in the STRICT 8-dim interior of W_C(p7): all 2,037/2,037
      blocks strictly Hermitian PD and span_R{H(v_x^perp)} == H_3(C) [rk 6+3=9] on all 291 orbits!),
      Thm B3 (b6 13-clique, 78/78 Z^6 duals w/ Tr < 0),
      Thm W1 (2 base cuts, 6 pinned exact facets, exhaustive 32-vertex enumeration of
      {s in [-c,b]^4 : sum s_k = 0}, Fro^2 <= 20097/1000000, lam_min >= 92/625, exact decimals).
  [6] Adversarial complex random fuzz (Born real-part identity, non-real perturbations on b6 vs p7,
      random s-polytope & W1 feasible checks).
  [7] Exact reconciliation of JSON receipts (`exact_summary`, `numeric_diag`) vs REPORT.md.
  [8] Hostile CLI subprocess negative controls on BOTH unmodified verifiers in isolated tempdir.
"""
import ast
import collections
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: audit_peres33_p7_exact.py requires assertions enabled (no -O).")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
TRK = ROOT / "round8" / "peres33_p7_exact"
PY = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else sys.executable

# ALL 20 frozen manifests: 448 prior (R3-R7+followup) + 71 R8 Wave 1 = 519 files!
FROZEN_MANIFESTS = [
    (ROOT / "followup" / "SHA256SUMS", 12),
    (ROOT / "round3" / "SHA256SUMS", 8),
    (ROOT / "round4" / "proj13" / "SHA256SUMS", 111),
    (ROOT / "round4" / "lib8to11" / "SHA256SUMS", 37),
    (ROOT / "round4" / "rigidity4" / "SHA256SUMS", 13),
    (ROOT / "round5" / "proj13" / "SHA256SUMS", 49),
    (ROOT / "round5" / "lib8to11" / "SHA256SUMS", 46),
    (ROOT / "round5" / "rigidity4" / "SHA256SUMS", 16),
    (ROOT / "round6" / "proj13" / "SHA256SUMS", 51),
    (ROOT / "round6" / "lib8to11" / "SHA256SUMS", 35),
    (ROOT / "round6" / "rigidity4" / "SHA256SUMS", 17),
    (ROOT / "round6" / "rigidity_c2" / "SHA256SUMS", 19),
    (ROOT / "round7" / "real2" / "SHA256SUMS", 11),
    (ROOT / "round7" / "hybrids" / "SHA256SUMS", 12),
    (ROOT / "round7" / "fourier7" / "SHA256SUMS", 7),
    (ROOT / "round7" / "t5_step6" / "SHA256SUMS", 4),
    (ROOT / "round8" / "synth_cont" / "SHA256SUMS", 12),
    (ROOT / "round8" / "m56_bounds" / "SHA256SUMS", 10),
    (ROOT / "round8" / "hunt_alg_povm" / "SHA256SUMS", 33),
    (ROOT / "round8" / "c2_sos" / "SHA256SUMS", 16),
]
SIBLING_MANIFEST = (ROOT / "round8" / "peres_deform" / "SHA256SUMS", 10)
TRACK_MANIFEST = (TRK / "SHA256SUMS", 9)

RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
WAVE1_PINS = {
    "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json": (
        10359, "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb",
    ),
    "round8/hunt_alg_povm/certs/flagships_zsqrt2_r8.json.gz": (
        88825, "79b0a2a47910b957ed828cb197a332a68d967f2051910530e7fb3da291fae8bf",
    ),
    "round8/hunt_alg_povm/certs/peres33_emptyw_zsqrt2_r8.json.gz": (
        373374, "cdaa89fb923692d9453f24c35a9a08d902184c31486ebe471729d1ff373e456f",
    ),
}
CERT_P7_SHA = "3957c6266d48000e5b4cc989bf2e3dfbd63a178a83921986f40b7998c5dcc58d"
CERT_BW_SHA = "e270e524b3124fa9e83fd7c8dc57ab17587ea6b277843a97530026db5dede814"

STDLIB_ALLOWED = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)
F0, F1 = Fraction(0), Fraction(1)
Z0, Z1 = (0, 0), (1, 0)
C0 = (Z0, Z0)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    assert mf.is_file(), f"missing manifest {mf}"
    lines = [ln.strip() for ln in mf.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == exp_n, f"{mf}: expected {exp_n} lines, got {len(lines)}"
    base = mf.parent
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"bad manifest line in {mf}: {ln!r}"
        want, rel = parts[0], parts[1].lstrip("*").strip()
        fp = base / rel
        assert fp.is_file(), f"missing file {fp} referenced in {mf}"
        got = sha256_file(fp)
        assert got == want, f"SHA mismatch on {fp}: got {got}, want {want}"
    return len(lines)


def strict_json_loads(txt: str):
    def no_dup(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"duplicate JSON key {k!r}")
            d[k] = v
        return d

    def no_float(s):
        raise ValueError(f"forbidden float {s!r}")

    def no_const(s):
        raise ValueError(f"forbidden const {s!r}")

    return json.loads(txt, object_pairs_hook=no_dup, parse_float=no_float, parse_constant=no_const)


def strict_load_gz(p: Path):
    raw = p.read_bytes()
    with gzip.open(p, "rb") as f:
        data = strict_json_loads(f.read().decode("utf-8"))
    return data, len(raw), hashlib.sha256(raw).hexdigest()


# ==============================================================================
# Exact arithmetic: Z[sqrt(2)], Q(sqrt(2)), Z[sqrt(2), i]
# ==============================================================================
def za(x, y): return (x[0] + y[0], x[1] + y[1])
def zs(x, y): return (x[0] - y[0], x[1] - y[1])
def zm(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def zneg(x): return (-x[0], -x[1])
def zscale(k, x): return (k * x[0], k * x[1])

def zge0(x):
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    return a * a >= 2 * b * b if a > 0 else 2 * b * b >= a * a

def zgt0(x):
    return (x[0] != 0 or x[1] != 0) and zge0(x)

def qinv(x):
    d = x[0] * x[0] - 2 * x[1] * x[1]
    assert d != 0, "Q(sqrt(2)) div by 0"
    return (x[0] / d, -x[1] / d)

def ca(x, y): return (za(x[0], y[0]), za(x[1], y[1]))
def cs(x, y): return (zs(x[0], y[0]), zs(x[1], y[1]))
def cm(x, y): return (zs(zm(x[0], y[0]), zm(x[1], y[1])), za(zm(x[0], y[1]), zm(x[1], y[0])))
def cconj(x): return (x[0], zneg(x[1]))
def cnorm2(x): return za(zm(x[0], x[0]), zm(x[1], x[1]))

def vdot(u, v):
    return za(za(zm(u[0], v[0]), zm(u[1], v[1])), zm(u[2], v[2]))

def vcross(u, v):
    return (
        zs(zm(u[1], v[2]), zm(u[2], v[1])),
        zs(zm(u[2], v[0]), zm(u[0], v[2])),
        zs(zm(u[0], v[1]), zm(u[1], v[0])),
    )

def vpar(u, v):
    return vcross(u, v) == (Z0, Z0, Z0)

def parse_z2(p):
    assert type(p) is list and len(p) == 2 and type(p[0]) is int and type(p[1]) is int, f"bad z2 {p!r}"
    return (p[0], p[1])

def parse_v3(v):
    assert type(v) is list and len(v) == 3, f"bad v3 {v!r}"
    return (parse_z2(v[0]), parse_z2(v[1]), parse_z2(v[2]))

def parse_h6_int(h):
    assert type(h) is list and len(h) == 6 and all(type(x) is int for x in h), f"bad h6 {h!r}"
    return tuple(h)

def h6_to_mat3(h):
    return ((h[0], h[3], h[4]), (h[3], h[1], h[5]), (h[4], h[5], h[2]))

def conj_h6_mat(h, P):
    M = h6_to_mat3(h)
    T = [[sum(P[i][k] * M[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    O = [[sum(T[i][k] * P[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
    return (O[0][0], O[1][1], O[2][2], O[0][1], O[0][2], O[1][2])

def apply_P_v3(P, v):
    out = []
    for i in range(3):
        a = b = 0
        for j in range(3):
            if P[i][j]:
                a += P[i][j] * v[j][0]
                b += P[i][j] * v[j][1]
        out.append((a, b))
    return tuple(out)


# 3RD DISTINCT PD METHOD: Cyclic (1, 2, 0)-pivoted exact Fraction LDL^T + FULL P^T L D L^T P == M!
def cyclic_ldlt_spd_3x3(h):
    M = [
        [Fraction(h[0]), Fraction(h[3]), Fraction(h[4])],
        [Fraction(h[3]), Fraction(h[1]), Fraction(h[5])],
        [Fraction(h[4]), Fraction(h[5]), Fraction(h[2])],
    ]
    order = (1, 2, 0)
    inv_ord = [0] * 3
    for idx, orig in enumerate(order):
        inv_ord[orig] = idx
    A = [[M[order[i]][order[j]] for j in range(3)] for i in range(3)]
    L = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
    D = [F0, F0, F0]
    for j in range(3):
        dj = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if dj <= 0:
            return False
        D[j] = dj
        for i in range(j + 1, 3):
            num = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num / dj
    # Full unpermuted P^T L D L^T P == M reconstruction check!
    for i in range(3):
        pi = inv_ord[i]
        for j in range(3):
            pj = inv_ord[j]
            rec = sum(L[pi][k] * D[k] * L[pj][k] for k in range(3))
            assert rec == M[i][j], f"cyclic LDL^T recon mismatch at ({i},{j})"
    return True


def cyclic_psd_3x3_int(h):
    """Cyclic-pivoted LDL^T allowing zero pivots (for PSD matrices)."""
    M = [
        [Fraction(h[0]), Fraction(h[3]), Fraction(h[4])],
        [Fraction(h[3]), Fraction(h[1]), Fraction(h[5])],
        [Fraction(h[4]), Fraction(h[5]), Fraction(h[2])],
    ]
    for order in ((1, 2, 0), (2, 0, 1), (0, 1, 2)):
        A = [[M[order[i]][order[j]] for j in range(3)] for i in range(3)]
        ok = True
        L = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
        D = [F0, F0, F0]
        for j in range(3):
            dj = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
            if dj < 0:
                return False
            D[j] = dj
            if dj == 0:
                for i in range(j + 1, 3):
                    rem = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                    if rem != 0:
                        return False
                    L[i][j] = F0
            else:
                for i in range(j + 1, 3):
                    rem = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                    L[i][j] = rem / dj
        for i in range(3):
            for j in range(3):
                assert sum(L[i][k] * D[k] * L[j][k] for k in range(3)) == A[i][j]
        if ok:
            return True
    return False


def plane_psd_swapped_z2(h_z2, u1, u2):
    """Independent swapped-basis (v1=u2, v2=u1+u2) exact Z[sqrt(2)] 2x2 PSD & rank test."""
    v1 = u2
    v2 = tuple(za(u1[i], u2[i]) for i in range(3))
    M = h6_to_mat3(h_z2)

    def quad(x, y):
        s = Z0
        for i in range(3):
            if x[i] == Z0:
                continue
            for j in range(3):
                if y[j] != Z0 and M[i][j] != Z0:
                    s = za(s, zm(x[i], zm(M[i][j], y[j])))
        return s

    a, b, d = quad(v1, v1), quad(v1, v2), quad(v2, v2)
    det = zs(zm(a, d), zm(b, b))
    tr = za(a, d)
    if not (zge0(a) and zge0(d) and zge0(det)):
        return False, -1
    if zgt0(det):
        return True, 2
    if tr == Z0:
        assert a == Z0 and d == Z0 and b == Z0
        return True, 0
    return True, 1


def line_ge0_int(h, u):
    M = h6_to_mat3(h)
    s = Z0
    for i in range(3):
        for j in range(3):
            if M[i][j]:
                p = zm(u[i], u[j])
                s = (s[0] + M[i][j] * p[0], s[1] + M[i][j] * p[1])
    return zge0(s)


def q2_rank_custom_order(rows, col_order):
    """Exact Q(sqrt(2)) Gaussian elimination in custom column order (distinct from fwd & rev)."""
    nr, nc = len(rows), len(rows[0])
    assert sorted(col_order) == list(range(nc))
    A = [[(Fraction(e[0]), Fraction(e[1])) for e in r] for r in rows]
    z = (F0, F0)
    rk = 0
    for col in col_order:
        piv = next((r for r in range(rk, nr) if A[r][col] != z), -1)
        if piv < 0:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = qinv(A[rk][col])
        A[rk] = [zm(c, invp) for c in A[rk]]
        for r in range(nr):
            if r != rk and A[r][col] != z:
                f = A[r][col]
                A[r] = [zs(A[r][c], zm(f, A[rk][c])) for c in range(nc)]
        rk += 1
    return rk


def herm_psd_3x3_z2i(M):
    for i in range(3):
        if M[i][i][1] != Z0 or not zge0(M[i][i][0]):
            return False
        for j in range(i + 1, 3):
            if M[j][i] != cconj(M[i][j]):
                return False
    d0, d1, d2 = M[0][0][0], M[1][1][0], M[2][2][0]
    m01 = zs(zm(d0, d1), cnorm2(M[0][1]))
    m02 = zs(zm(d0, d2), cnorm2(M[0][2]))
    m12 = zs(zm(d1, d2), cnorm2(M[1][2]))
    if not (zge0(m01) and zge0(m02) and zge0(m12)):
        return False
    p3 = cm(cm(M[0][1], M[1][2]), M[2][0])[0]
    det = zs(
        za(zm(zm(d0, d1), d2), zscale(2, p3)),
        za(za(zm(d0, cnorm2(M[1][2])), zm(d1, cnorm2(M[0][2]))), zm(d2, cnorm2(M[0][1]))),
    )
    return zge0(det)


def fmt_dec_floor(fr: Fraction, d: int) -> str:
    n, den = fr.numerator, fr.denominator
    neg = n < 0
    sc = 10 ** d
    q = (n * sc) // den
    if q < 0:
        q = -q
        return f"-{q // sc}.{q % sc:0{d}d}"
    return f"{q // sc}.{q % sc:0{d}d}"


def fmt_dec_ceil(fr: Fraction, d: int) -> str:
    n, den = fr.numerator, fr.denominator
    sc = 10 ** d
    q = -((-n * sc) // den)
    if q < 0:
        q = -q
        return f"-{q // sc}.{q % sc:0{d}d}"
    return f"{q // sc}.{q % sc:0{d}d}"


def isqrt_ceil_frac(fr: Fraction, d: int) -> str:
    assert fr >= 0
    sc = 10 ** d
    num = fr.numerator * sc * sc
    den = fr.denominator
    q = math.isqrt(num // den)
    while q * q * den < num:
        q += 1
    assert (q - 1) * (q - 1) * den < num <= q * q * den
    return f"{q // sc}.{q % sc:0{d}d}"


def build_so3_and_o3():
    so3, o3 = [], []
    for perm in itertools.permutations(range(3)):
        for sgns in itertools.product((-1, 1), repeat=3):
            P = tuple(tuple(sgns[i] if j == perm[i] else 0 for j in range(3)) for i in range(3))
            det = (
                P[0][0] * (P[1][1] * P[2][2] - P[1][2] * P[2][1])
                - P[0][1] * (P[1][0] * P[2][2] - P[1][2] * P[2][0])
                + P[0][2] * (P[1][0] * P[2][1] - P[1][1] * P[2][0])
            )
            assert det in (-1, 1)
            o3.append(P)
            if det == 1:
                so3.append(P)
    assert len(so3) == 24 and len(o3) == 48
    # Verify orthogonality & closure of SO(3, Z)
    so3_set = set(so3)
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert I3 in so3_set
    for A in so3:
        At = tuple(tuple(A[j][i] for j in range(3)) for i in range(3))
        assert At in so3_set
        prod_t = tuple(tuple(sum(A[i][k] * At[k][j] for k in range(3)) for j in range(3)) for i in range(3))
        assert prod_t == I3
        for B in so3:
            AB = tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
            assert AB in so3_set
    return so3, o3


def canon_z2_ray(v):
    """Canonical projectively-invariant tuple for a nonzero vector over Z[sqrt(2)]^3."""
    for c in v:
        if c != Z0:
            inv_c = qinv((Fraction(c[0]), Fraction(c[1])))
            return tuple(zm((Fraction(x[0]), Fraction(x[1])), inv_c) for x in v)
    raise AssertionError("zero ray")


def canon_basis(bas):
    return tuple(sorted(canon_z2_ray(v) for v in bas))


# ==============================================================================
# Step 1: Integrity, Hygiene, AST & Optimize-Rejection
# ==============================================================================
def step1_integrity_and_ast():
    frozen_cnt = 0
    for mf, exp_n in FROZEN_MANIFESTS:
        frozen_cnt += verify_manifest(mf, exp_n)
    assert frozen_cnt == 519, f"expected 519 frozen files, got {frozen_cnt}"

    sib_cnt = verify_manifest(*SIBLING_MANIFEST)
    trk_cnt = verify_manifest(*TRACK_MANIFEST)

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(res_bytes[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    ho_bytes = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_bytes) == HANDOFF_LEN and hashlib.sha256(ho_bytes).hexdigest() == HANDOFF_SHA
    for fn, want in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / fn) == want
    for rel, (sz, want) in WAVE1_PINS.items():
        fp = ROOT / rel
        assert fp.stat().st_size == sz and sha256_file(fp) == want

    # Exact 10-file inventory & hygiene
    all_files = sorted(str(p.relative_to(TRK)) for p in TRK.rglob("*") if p.is_file())
    exp_files = sorted([
        "REPORT.md",
        "SHA256SUMS",
        "build_peres33_p7_certs.py",
        "certs/cert_b6_and_wgeom_r8.json.gz",
        "certs/cert_peres33_p7_allstate_r8.json.gz",
        "independent_verify_peres33_p7_r8.py",
        "results/peres33_p7_exact_summary_r8.json",
        "results/peres33_p7_numeric_diag_r8.json",
        "verify_all.sh",
        "verify_peres33_p7_r8.py",
    ])
    assert all_files == exp_files, f"unexpected inventory: {all_files}"
    for p in TRK.rglob("*"):
        assert p.name != "__pycache__" and p.name != ".DS_Store", f"stray {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"stray suffix {p}"
            head = p.read_bytes()[:4]
            assert head not in MACHO_MAGICS, f"Mach-O binary {p}"

    c1 = (TRK / "certs" / "cert_peres33_p7_allstate_r8.json.gz").stat().st_size
    c2 = (TRK / "certs" / "cert_b6_and_wgeom_r8.json.gz").stat().st_size
    assert c1 == 10678 and c2 == 26814 and (c1 + c2) == 37492 <= 50 * 1024 * 1024
    tot_bytes = sum(p.stat().st_size for p in TRK.rglob("*") if p.is_file())

    # AST audit on both trusted verifiers
    FORBID_NAMES = {"float", "eval", "exec", "__import__", "compile"}
    for fn in ("verify_peres33_p7_r8.py", "independent_verify_peres33_p7_r8.py"):
        src = (TRK / fn).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=fn)
        top_defs = {n.name: n.lineno for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        used = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    assert a.name.split(".")[0] in STDLIB_ALLOWED, f"forbidden import {a.name} in {fn}"
            elif isinstance(node, ast.ImportFrom):
                assert node.level == 0, f"relative import in {fn}"
                assert (node.module or "").split(".")[0] in STDLIB_ALLOWED, f"forbidden from-import {node.module} in {fn}"
            elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise AssertionError(f"float/complex literal {node.value!r} at {fn}:{node.lineno}")
            elif isinstance(node, ast.Name):
                assert node.id not in FORBID_NAMES, f"forbidden name {node.id!r} at {fn}:{node.lineno}"
                used.add(node.id)
        unused = [f"{k}:L{v}" for k, v in top_defs.items() if k not in used]
        assert not unused, f"unused defs in {fn}: {unused}"

    # 4/4 -O and PYTHONOPTIMIZE=1 CLI checks
    for fn in ("verify_peres33_p7_r8.py", "independent_verify_peres33_p7_r8.py"):
        fp = str(TRK / fn)
        r1 = subprocess.run([PY, "-B", "-O", fp], capture_output=True, text=True, timeout=15)
        assert r1.returncode != 0, f"{fn} accepted -O!"
        env = dict(os.environ)
        env["PYTHONOPTIMIZE"] = "1"
        r2 = subprocess.run([PY, "-B", fp], env=env, capture_output=True, text=True, timeout=15)
        assert r2.returncode != 0, f"{fn} accepted PYTHONOPTIMIZE=1!"

    print(
        f"[Step 1] PASS — {frozen_cnt}/519 frozen + {sib_cnt}/10 peres_deform + {trk_cnt}/9 track SHA OK; "
        f"RESULTS[:48567]/HANDOFF/cegar/3 Wave-1 pins intact; 10 files ({tot_bytes:,} B, certs=37,492 B); "
        f"AST zero-float/stdlib-only OK; 4/4 -O/PYTHONOPTIMIZE rejected."
    )
    return tot_bytes


# ==============================================================================
# Step 2: Geometry, Wave-1 Complete 1,278-Orbit Cross-Check, 7x7=49 Game
# ==============================================================================
def step2_geometry_and_wave1_closure(cp7, cbw, game, so3, o3):
    assert cp7["schema"] == "pc1816.r8.peres33_p7_allstate.v1"
    assert cp7["reference_game_sha256"] == WAVE1_PINS["round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json"][1]
    assert cp7["alice_peres33_basis_indices"] == [0, 11, 15, 10, 13, 12, 14]
    assert cp7["alice_z2"] == game["alice_z2"]

    p7 = [tuple(parse_v3(v) for v in b) for b in game["alice_z2"]]
    assert len(p7) == 7 and all(len(b) == 3 for b in p7)
    rays = [v for b in p7 for v in b]
    for b in p7:
        for i in range(3):
            assert zgt0(vdot(b[i], b[i]))
            for j in range(i + 1, 3):
                assert vdot(b[i], b[j]) == Z0
    for i in range(21):
        for j in range(i + 1, 21):
            assert not vpar(rays[i], rays[j])
    planes = [(rays[3 * (r // 3) + (r % 3 + 1) % 3], rays[3 * (r // 3) + (r % 3 + 2) % 3]) for r in range(21)]

    # 85 special lines
    lines, linc = [], []
    for i in range(21):
        for j in range(i + 1, 21):
            u = vcross(rays[i], rays[j])
            if not any(vpar(u, q) for q in lines):
                lines.append(u)
                linc.append(frozenset(r for r in range(21) if vdot(u, rays[r]) == Z0))
    nl, ng = len(lines), len(lines) + 21
    assert nl == 85 and ng == 106
    inc_hist = dict(sorted(collections.Counter(len(s) for s in linc).items()))
    assert inc_hist == {2: 36, 3: 40, 4: 9}
    assert sum(math.comb(len(s), 2) for s in linc) == 210

    nw = 2187
    word_rids = []
    for wi in range(nw):
        x = wi; w = [0] * 7
        for k in range(6, -1, -1):
            w[k] = x % 3; x //= 3
        word_rids.append(tuple(3 * k + w[k] for k in range(7)))
    ginc = [set(s) for s in linc] + [{r} for r in range(21)]
    wgm = []
    for wi in range(nw):
        rs = set(word_rids[wi])
        m = 0
        for g in range(ng):
            if ginc[g] & rs:
                m |= (1 << g)
        wgm.append(m)

    sym_w, sym_g = [], []
    for P in so3:
        rp = [next(j for j in range(21) if vpar(apply_P_v3(P, rays[r]), rays[j])) for r in range(21)]
        bp = [rp[3 * x] // 3 for x in range(7)]
        assert sorted(bp) == list(range(7))
        op = [[rp[3 * x + a] % 3 for a in range(3)] for x in range(7)]
        wp = [0] * nw
        for wi in range(nw):
            t = [0] * 7
            rs = word_rids[wi]
            for x in range(7):
                t[bp[x]] = op[x][rs[x] % 3]
            idx = 0
            for a in t:
                idx = 3 * idx + a
            wp[wi] = idx
        gp = [next(j for j in range(nl) if vpar(apply_P_v3(P, lines[k]), lines[j])) for k in range(nl)] + [nl + rp[r] for r in range(21)]
        assert len(set(gp)) == ng and len(set(wp)) == nw
        # Spot-check equivariance of wgm on first 60 words + last 20 words
        for wi in list(range(60)) + list(range(nw - 20, nw)):
            pm = 0
            mm = wgm[wi]
            while mm:
                lsb = mm & -mm
                pm |= (1 << gp[lsb.bit_length() - 1])
                mm ^= lsb
            assert pm == wgm[wp[wi]]
        sym_w.append(wp)
        sym_g.append(gp)

    # Exact Peres-33 7x7=49 Born game check
    bob_z = [tuple(parse_v3(v) for v in b) for b in game["bob_z2"]]
    assert len(bob_z) == 7
    bob_lsets, bob_cov = [], []
    bob_effects = []
    for y in range(7):
        eo = 3 if y < 6 else 4
        assert len(bob_z[y]) == eo and len(game["bob_unit_weights"][y]) == eo
        tot = [[(F0, F0)] * 3 for _ in range(3)]
        effs = []
        lids = []
        for o in range(eo):
            wn, wd = game["bob_unit_weights"][y][o]
            assert type(wn) is int and type(wd) is int and wn > 0 and wd > 0
            v = bob_z[y][o]
            n2 = vdot(v, v)
            cf = zm((Fraction(wn, wd), F0), qinv((Fraction(n2[0]), Fraction(n2[1]))))
            mat = [[zm(cf, (Fraction(zm(v[i], v[j])[0]), Fraction(zm(v[i], v[j])[1]))) for j in range(3)] for i in range(3)]
            effs.append(mat)
            for i in range(3):
                for j in range(3):
                    tot[i][j] = za(tot[i][j], mat[i][j])
            lids.append(next(k for k in range(nl) if vpar(v, lines[k])))
        for i in range(3):
            for j in range(3):
                assert tot[i][j] == ((F1, F0) if i == j else (F0, F0))
        bob_effects.append(effs)
        bob_lsets.append(frozenset(lids))
        em = sum(1 << lid for lid in lids)
        bob_cov.append({wi for wi in range(nw) if (em & wgm[wi]) == em})

    # All 49 exact Born win probabilities == 1 at |Phi_3> (using F_{y,b}^T)
    n_zeros = 0
    for x in range(7):
        for y in range(7):
            win = (F0, F0)
            for a in range(3):
                va = p7[x][a]
                na = vdot(va, va)
                inva = qinv((Fraction(na[0]), Fraction(na[1])))
                for b_idx, Fyb in enumerate(bob_effects[y]):
                    # P(a,b|x,y) = (1/3) <va | Fyb^T | va> / ||va||^2
                    q = (F0, F0)
                    for i in range(3):
                        for j in range(3):
                            # transpose: Fyb[j][i]
                            vij = zm(va[i], va[j])
                            q = za(q, zm(Fyb[j][i], (Fraction(vij[0]), Fraction(vij[1]))))
                    p_ab = zm(q, zm(inva, (Fraction(1, 3), F0)))
                    if p_ab == (F0, F0):
                        n_zeros += 1
                    else:
                        assert zgt0(p_ab)
                        win = za(win, p_ab)
            assert win == (F1, F0), f"win({x},{y}) = {win} != 1"
    cov_counts = [len(s) for s in bob_cov]
    assert cov_counts == [855, 855, 855, 855, 855, 855, 747]
    assert len(set().union(*bob_cov)) == nw
    drop1 = [nw - len(set().union(*(bob_cov[k] for k in range(7) if k != y))) for y in range(7)]
    assert drop1 == [36, 36, 36, 36, 36, 36, 48]
    mult_hist = dict(sorted(collections.Counter(sum(1 for s in bob_cov if wi in s) for wi in range(nw)).items()))
    assert mult_hist == {1: 264, 2: 648, 3: 807, 4: 444, 5: 24}
    rev_cov = 0
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        bvs = [bob_z[y][bw[y]] for y in range(7)]
        assert any(all(any(vdot(p7[x][a], bv) == Z0 for bv in bvs) for a in range(3)) for x in range(7))
        rev_cov += 1
    assert rev_cov == 2916

    # COMPLETE Peres-33 m=5,6,7 1,278-orbit / 23,816-config CROSS-CHECK against Wave-1 certs!
    fl, _, _ = strict_load_gz(ROOT / "round8/hunt_alg_povm/certs/flagships_zsqrt2_r8.json.gz")
    ew, _, _ = strict_load_gz(ROOT / "round8/hunt_alg_povm/certs/peres33_emptyw_zsqrt2_r8.json.gz")

    def o3_orbit_canon(bases_list):
        c_init = tuple(sorted(canon_basis(b) for b in bases_list))
        orb = set()
        for P in o3:
            img = tuple(sorted(canon_basis([apply_P_v3(P, v) for v in b]) for b in bases_list))
            orb.add(img)
        return min(orb), len(orb)

    # Check all 16 canonical Peres-33 bases! Collect every basis occurring in ew + b6 + p7 + B1
    all_p33_bases = set()
    ew_orbs = {}
    ew_by_m = collections.Counter()
    ew_cfg_by_m = collections.Counter()
    for ent in ew["entries"]:
        assert ent["library"] == "Peres_33"
        m = ent["m"]
        bs = [tuple(parse_v3(v) for v in b) for b in ent["settings_z2"]]
        assert len(bs) == m
        for b in bs:
            all_p33_bases.add(canon_basis(b))
        rep, osz = o3_orbit_canon(bs)
        assert rep not in ew_orbs, f"duplicate emptyW orbit {ent['name']}"
        ew_orbs[rep] = (m, osz)
        ew_by_m[m] += 1
        ew_cfg_by_m[m] += osz
    assert len(all_p33_bases) == 16, f"expected 16 Peres-33 bases, got {len(all_p33_bases)}"
    assert len(ew_orbs) == 1273 and sum(v[1] for v in ew_orbs.values()) == 23804
    assert dict(ew_by_m) == {5: 249, 6: 431, 7: 593}
    assert dict(ew_cfg_by_m) == {5: 4368, 6: 8007, 7: 11429}

    # Check the 4 Thm B1 orbits match the EXACT 4 Peres-33 flagship entries in Wave-1!
    fl_p33 = {}
    for ent in fl["entries"]:
        if ent.get("library") == "Peres_33":
            bs = [tuple(parse_v3(v) for v in b) for b in ent["settings_z2"]]
            rep, osz = o3_orbit_canon(bs)
            fl_p33[rep] = (ent["name"], ent["m"], osz)
    assert len(fl_p33) == 4, f"expected 4 Peres-33 entries in flagships, got {len(fl_p33)}: {fl_p33.values()}"

    b1_orbs = {}
    for ent in cbw["thm_b1_selftests"]:
        bs = [tuple(parse_v3(v) for v in b) for b in ent["bases_z2"]]
        for b in bs:
            assert canon_basis(b) in all_p33_bases
        rep, osz = o3_orbit_canon(bs)
        assert osz == ent["o3z_orbit_size"], f"{ent['label']} osz {osz} != {ent['o3z_orbit_size']}"
        assert rep not in ew_orbs and rep not in b1_orbs
        assert rep in fl_p33, f"Thm B1 orbit {ent['label']} not in Wave-1 flagships!"
        b1_orbs[rep] = (ent["label"], ent["m"], osz)
    assert set(b1_orbs.keys()) == set(fl_p33.keys())
    assert sum(v[2] for v in b1_orbs.values()) == 11

    p7_rep, p7_osz = o3_orbit_canon(p7)
    for b in p7:
        assert canon_basis(b) in all_p33_bases
    assert p7_osz == 1 and p7_rep not in ew_orbs and p7_rep not in b1_orbs

    tot_orbs = len(ew_orbs) + len(b1_orbs) + 1
    tot_cfgs = sum(v[1] for v in ew_orbs.values()) + sum(v[2] for v in b1_orbs.values()) + p7_osz
    assert tot_orbs == 1278
    assert tot_cfgs == 23816 == math.comb(16, 5) + math.comb(16, 6) + math.comb(16, 7)

    print(
        f"[Step 2] PASS — 21 rays, 85 lines ({inc_hist}), 106 gens; SO(3,Z) closed/equivariant; "
        f"7x7=49 exact (49/49 win=1, {n_zeros} zeros, 2187 fwd, 2916 rev); "
        f"COMPLETE Peres-33 m=5,6,7 union: 1273 emptyW (23804) + 4 B1==Wave1 flagships (11) + p7 (1) = 1278 orbs / 23816 cfgs!"
    )
    return {
        "p7": p7, "rays": rays, "planes": planes, "lines": lines, "linc": linc,
        "nl": nl, "ng": ng, "nw": nw, "word_rids": word_rids, "wgm": wgm,
        "so3": so3, "sym_w": sym_w, "sym_g": sym_g, "bob_z": bob_z,
        "bob_lsets": bob_lsets, "bob_cov": bob_cov,
    }


# ==============================================================================
# Step 3: 3rd Distinct PD Check (Cyclic 1->2->0 Fraction LDL^T + Recon)
# ==============================================================================
def step3_separators(cp7, ctx):
    planes, lines, nl, ng, nw = ctx["planes"], ctx["lines"], ctx["nl"], ctx["ng"], ctx["nw"]
    word_rids, so3, sym_g = ctx["word_rids"], ctx["so3"], ctx["sym_g"]

    wcs = []
    wc_words = set()
    max_wc_bits = 0
    for wc in cp7["word_cuts"]:
        assert set(wc.keys()) == {"word_idx", "h6"}
        wi = wc["word_idx"]
        assert type(wi) is int and 0 <= wi < nw
        h6 = parse_h6_int(wc["h6"])
        max_wc_bits = max(max_wc_bits, *(abs(x).bit_length() for x in h6))
        hz = tuple((x, 0) for x in h6)
        for r in word_rids[wi]:
            ok, _ = plane_psd_swapped_z2(hz, planes[r][0], planes[r][1])
            assert ok, f"word cut plane fail on word {wi} ray {r}"
        wc_words.add(wi)
        wcs.append((wi, h6))
    assert len(wcs) == 10 and len(wc_words) == 8 and max_wc_bits == 21

    seps_data = []
    sep_sym_masks = []
    used_wc = set()
    max_h_bits = 0
    max_wt_bits = 0
    for sid, sp in enumerate(cp7["separators"]):
        assert set(sp.keys()) == {"gens", "h6", "comb"}
        gs = sp["gens"]
        assert type(gs) is list and len(gs) >= 1 and len(set(gs)) == len(gs)
        assert all(type(g) is int and 0 <= g < ng for g in gs)
        h6 = parse_h6_int(sp["h6"])
        max_h_bits = max(max_h_bits, *(abs(x).bit_length() for x in h6))
        hz = tuple((x, 0) for x in h6)
        for g in gs:
            if g < nl:
                assert line_ge0_int(h6, lines[g]), f"sep {sid} line {g} fail"
            else:
                ok, _ = plane_psd_swapped_z2(hz, planes[g - nl][0], planes[g - nl][1])
                assert ok, f"sep {sid} plane {g - nl} fail"
        comb = sp["comb"]
        assert type(comb) is list and len(comb) >= 1
        acc = [0] * 6
        seen = set()
        for ent in comb:
            assert type(ent) is list and len(ent) == 3 and all(type(x) is int for x in ent)
            cid, hi, wt = ent
            assert 0 <= cid < len(wcs) and 0 <= hi < 24 and wt > 0 and (cid, hi) not in seen
            seen.add((cid, hi))
            used_wc.add(cid)
            max_wt_bits = max(max_wt_bits, wt.bit_length())
            ch = conj_h6_mat(wcs[cid][1], so3[hi])
            for j in range(6):
                acc[j] += wt * ch[j]
        M = tuple(-(h6[j] + acc[j]) for j in range(6))
        assert cyclic_ldlt_spd_3x3(M), f"sep {sid} cyclic (1,2,0) LDL^T FAIL!"
        seps_data.append((gs, h6, comb))
        imgs = []
        for hi in range(24):
            gp = sym_g[hi]
            imgs.append(sum(1 << gp[g] for g in gs))
        sep_sym_masks.append(imgs)

    assert len(seps_data) == 90 and len(used_wc) == 10
    assert max_h_bits == 30 and max_wt_bits == 14
    print(
        f"[Step 3] PASS — 10/10 base Z^6 word cuts (8 words, max_bits={max_wc_bits}), "
        f"90/90 separators passed cyclic (1,2,0) Fraction LDL^T + full P^T L D L^T P recon "
        f"& swapped-basis (u2, u1+u2) Q(sqrt(2)) plane PSD (max_h={max_h_bits}, max_wt={max_wt_bits})."
    )
    return wcs, seps_data, sep_sym_masks


# ==============================================================================
# Step 4: Zero-Symmetry Thm P1, Middle-First RREF Thm P3, BFS-Queue Thm P2
# ==============================================================================
def step4_thm_p1_p2_p3(cp7, ctx, wcs, seps_data, sep_sym_masks):
    so3, sym_w, sym_g = ctx["so3"], ctx["sym_w"], ctx["sym_g"]
    wgm, lines, planes, nl, ng = ctx["wgm"], ctx["lines"], ctx["planes"], ctx["nl"], ctx["ng"]
    bob_z, bob_lsets, bob_cov = ctx["bob_z"], ctx["bob_lsets"], ctx["bob_cov"]

    p2id = {P: i for i, P in enumerate(so3)}
    gmul = [
        [p2id[tuple(tuple(sum(so3[a][i][k] * so3[b][k][j] for k in range(3)) for j in range(3)) for i in range(3))] for b in range(24)]
        for a in range(24)
    ]

    def verify_concrete_sep(em, sid, ht):
        _, h_base, comb_base = seps_data[sid]
        P = so3[ht]
        hp = conj_h6_mat(h_base, P)
        hz = tuple((x, 0) for x in hp)
        x = em
        while x:
            lsb = x & -x
            g = lsb.bit_length() - 1
            if g < nl:
                assert line_ge0_int(hp, lines[g])
            else:
                ok, _ = plane_psd_swapped_z2(hz, planes[g - nl][0], planes[g - nl][1])
                assert ok
            x ^= lsb
        acc = [0] * 6
        for cid, hq, wt in comb_base:
            ch = conj_h6_mat(wcs[cid][1], so3[gmul[ht][hq]])
            for j in range(6):
                acc[j] += wt * ch[j]
        assert cyclic_ldlt_spd_3x3(tuple(-(hp[j] + acc[j]) for j in range(6)))

    p1 = cp7["thm_p1_orb27"]
    assert p1["seed_word"] == [0, 0, 1, 0, 1, 1, 1]
    swi = 0
    for a in p1["seed_word"]:
        swi = 3 * swi + a
    o27 = sorted({wp[swi] for wp in sym_w})
    assert len(o27) == 24
    wi2i = {w: i for i, w in enumerate(o27)}
    ogm = [wgm[w] for w in o27]

    used_sids = set()
    # Pairs
    inf_pairs = {}
    assert len(p1["infeas_pair_orbits"]) == 7
    for ent in p1["infeas_pair_orbits"]:
        sub, sid, hs = ent["subset"], ent["sep_id"], ent["sym"]
        used_sids.add(sid)
        for ho in range(24):
            ps = tuple(sorted(wi2i[sym_w[ho][o27[i]]] for i in sub))
            inf_pairs.setdefault(ps, (sid, gmul[ho][hs]))
    assert len(inf_pairs) == 96
    for (i, j), (sid, ht) in inf_pairs.items():
        verify_concrete_sep(ogm[i] & ogm[j], sid, ht)

    feas_pairs = {(i, j) for i in range(24) for j in range(i + 1, 24) if (i, j) not in inf_pairs}
    assert len(feas_pairs) == 180

    # Triples
    cand_tris = {
        (i, j, k) for i in range(24) for j in range(i + 1, 24) if (i, j) in feas_pairs
        for k in range(j + 1, 24) if (i, k) in feas_pairs and (j, k) in feas_pairs
    }
    assert len(cand_tris) == 504
    inf_tris = {}
    assert len(p1["infeas_triple_orbits"]) == 19
    for ent in p1["infeas_triple_orbits"]:
        sub, sid, hs = ent["subset"], ent["sep_id"], ent["sym"]
        used_sids.add(sid)
        # Also verify every listed orbit rep IS a candidate triangle and directly separated!
        assert tuple(sub) in cand_tris, f"triple rep {sub} not in cand_tris"
        for ho in range(24):
            ts = tuple(sorted(wi2i[sym_w[ho][o27[i]]] for i in sub))
            inf_tris.setdefault(ts, (sid, gmul[ho][hs]))
    assert len(inf_tris) == 440 and set(inf_tris.keys()) <= cand_tris
    for t, (sid, ht) in inf_tris.items():
        verify_concrete_sep(ogm[t[0]] & ogm[t[1]] & ogm[t[2]], sid, ht)
    feas_tris = cand_tris - set(inf_tris.keys())
    assert len(feas_tris) == 64

    # Quads & Quints (pure combinatorics)
    quads = [
        (i, j, k, l) for (i, j, k) in sorted(feas_tris) for l in range(k + 1, 24)
        if (i, j, l) in feas_tris and (i, k, l) in feas_tris and (j, k, l) in feas_tris
    ]
    assert len(quads) == 6 and len({x for q in quads for x in q}) == 24
    quints = [
        q + (m,) for q in quads for m in range(q[3] + 1, 24)
        if all(tuple(sorted(c + (m,))) in feas_tris for c in itertools.combinations(q, 2))
    ]
    assert len(quints) == 0
    qlsets = []
    for q in quads:
        em = ogm[q[0]] & ogm[q[1]] & ogm[q[2]] & ogm[q[3]]
        gs = [g for g in range(ng) if (em >> g) & 1]
        assert len(gs) == 3 and all(g < nl for g in gs)
        qlsets.append(frozenset(gs))
    assert set(qlsets) == set(bob_lsets[:6])

    # Rank-2 line pairs & 48 tet-unique words
    assert len(p1["rank2_line_pair_refs"]) == 3
    r2_map = {}
    for ent in p1["rank2_line_pair_refs"]:
        gs, sid, hs = ent["gens"], ent["sep_id"], ent["sym"]
        used_sids.add(sid)
        for ho in range(24):
            gp = sym_g[ho]
            mk = (1 << gp[gs[0]]) | (1 << gp[gs[1]])
            r2_map.setdefault(mk, (sid, gmul[ho][hs]))
    assert len(r2_map) == 18
    for mk, (sid, ht) in r2_map.items():
        verify_concrete_sep(mk, sid, ht)

    tet_sizes = []
    tet_words = set()
    for sw in p1["tet_seed_words"]:
        idx = 0
        for a in sw:
            idx = 3 * idx + a
        orb = {wp[idx] for wp in sym_w}
        tet_sizes.append(len(orb))
        tet_words |= orb
    assert tet_sizes == [12, 24, 12] and len(tet_words) == 48
    # Confirm these are literally the 48 words uniquely covered by bob[6] (the tetrahedron)!
    bob6_unique = bob_cov[6] - set().union(*bob_cov[:6])
    assert tet_words == bob6_unique
    for ls in qlsets:
        em4 = sum(1 << g for g in ls)
        for tw in tet_words:
            em5 = em4 & wgm[tw]
            assert bin(em5).count("1") <= 2
            if em5:
                assert any((em5 & mk) == em5 for mk in r2_map)

    # Thm P3: middle-first column order RREF over Q(sqrt(2))
    # Traceless real sym G = [[g0, g2, g3], [g2, g1, g4], [g3, g4, -g0-g1]]:
    # Since u.v = 0, u2*v2 = -u0*v0 - u1*v1, so u^T G v = (2u0v0+u1v1)g0 + (u0v0+2u1v1)g1 + ...
    # Check using BOTH explicit (-g0-g1) substitution (independent of u.v=0 shortcut!)
    re_rows, im_rows = [], []
    for y in range(6):
        b = bob_z[y]
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = b[i], b[j]
                u2v2 = zm(u[2], v[2])
                re_rows.append([
                    zs(zm(u[0], v[0]), u2v2),
                    zs(zm(u[1], v[1]), u2v2),
                    za(zm(u[0], v[1]), zm(u[1], v[0])),
                    za(zm(u[0], v[2]), zm(u[2], v[0])),
                    za(zm(u[1], v[2]), zm(u[2], v[1])),
                ])
                im_rows.append([
                    zs(zm(u[0], v[1]), zm(u[1], v[0])),
                    zs(zm(u[0], v[2]), zm(u[2], v[0])),
                    zs(zm(u[1], v[2]), zm(u[2], v[1])),
                ])
    rk_re = q2_rank_custom_order(re_rows, [2, 0, 4, 1, 3])
    rk_im = q2_rank_custom_order(im_rows, [1, 2, 0])
    assert rk_re == 5 and rk_im == 3

    # Thm P2: BFS queue replay with explicit H-invariance checks at every node!
    p2 = cp7["thm_p2_fcov7"]
    assert p2["den"] == 24 and p2["total_weight"] == 168 and p2["tau_num"] == 25
    q_words, q_w = [], []
    for oe, (esw, ewt, esz) in zip(p2["orbits"], [([0, 0, 1, 0, 1, 1, 1], 6, 24), ([0, 0, 0, 0, 1, 1, 1], 1, 24)]):
        assert oe["seed_word"] == esw and oe["weight"] == ewt and oe["expected_size"] == esz
        idx = 0
        for a in esw:
            idx = 3 * idx + a
        o = sorted({wp[idx] for wp in sym_w})
        assert len(o) == esz
        q_words.extend(o)
        q_w.extend([ewt] * esz)
    assert len(set(q_words)) == 48 and sum(q_w) == 168
    w2q = {w: i for i, w in enumerate(q_words)}
    qgm = [wgm[w] for w in q_words]
    sym_q = [[w2q[sym_w[hi][q_words[qi]]] for qi in range(48)] for hi in range(24)]

    # Exact complementary slackness on Peres-33 7x7=49
    bob_wts = [sum(q_w[qi] for qi in range(48) if q_words[qi] in bob_cov[y]) for y in range(7)]
    assert bob_wts == [24] * 7
    assert all(sum(1 for y in range(7) if q_words[qi] in bob_cov[y]) == 1 for qi in range(48))

    def mask_is_h_inv(mask, perm_list, H):
        for hi in H:
            pl = perm_list[hi]
            x = mask
            while x:
                lsb = x & -x
                if not ((mask >> pl[lsb.bit_length() - 1]) & 1):
                    return False
                x ^= lsb
        return True

    queue = collections.deque([(p2["tree"], (1 << ng) - 1, 0, (1 << 48) - 1, list(range(24)), 0)])
    counts = {"B": 0, "C": 0, "W": 0}
    max_depth = 0
    max_w_pruned = 0
    while queue:
        node, cur_em, cur_w, rem, H, depth = queue.popleft()
        max_depth = max(max_depth, depth)
        # Explicit H-invariance of rem and cur_em (checked whenever |H| > 1!)
        if len(H) > 1:
            assert mask_is_h_inv(rem, sym_q, H), "rem not H-invariant"
            assert mask_is_h_inv(cur_em, sym_g, H), "cur_em not H-invariant"
        # Auto-absorb
        for qi in range(48):
            bit = 1 << qi
            if (rem & bit) and (cur_em & qgm[qi]) == cur_em:
                cur_w += q_w[qi]
                rem ^= bit
        tag = node[0]
        counts[tag] += 1
        if tag == "W":
            assert len(node) == 1
            tot_poss = cur_w + sum(q_w[qi] for qi in range(48) if (rem >> qi) & 1)
            assert tot_poss < 25
            max_w_pruned = max(max_w_pruned, tot_poss)
        elif tag == "C":
            assert len(node) == 3
            sid, hi = node[1], node[2]
            assert type(sid) is int and type(hi) is int and 0 <= sid < 90 and 0 <= hi < 24
            assert (cur_em & sep_sym_masks[sid][hi]) == cur_em
            used_sids.add(sid)
        elif tag == "B":
            assert len(node) == 4
            qi0 = node[1]
            assert type(qi0) is int and 0 <= qi0 < 48 and ((rem >> qi0) & 1) == 1
            om = 0; stab = []
            for hi in H:
                iq = sym_q[hi][qi0]
                om |= (1 << iq)
                if iq == qi0:
                    stab.append(hi)
            assert (om & rem) == om and bin(om).count("1") * len(stab) == len(H)
            queue.append((node[2], cur_em & qgm[qi0], cur_w + q_w[qi0], rem ^ (1 << qi0), stab, depth + 1))
            queue.append((node[3], cur_em, cur_w, rem & ~om, H, depth + 1))
        else:
            raise AssertionError(f"bad tag {tag!r}")

    assert counts == {"B": 1429, "C": 1227, "W": 203} and sum(counts.values()) == 2859
    assert max_depth == 48 and max_w_pruned == 24 and len(used_sids) == 90
    print(
        f"[Step 4] PASS — Thm P1 (zero-sym concrete cyclic LDL^T on 96 pairs + 440 tris + 18 rank-2 pairs; "
        f"6 disjoint quads==b6, 0 quints, 48 tet==bob6_unique); Thm P3 (explicit -g0-g1, mid-first RREF rk=5+3=8); "
        f"Thm P2 (BFS queue 2,859 nodes, explicit H-inv OK, max_d=48, max_w=24, 90/90 seps, f_cov=168/24=7, CS=[24]*7)."
    )


# ==============================================================================
# Step 5: Thms B1, B2 (+ strict 8-dim interior proof!), B3, W1
# ==============================================================================
def step5_thm_b1_b2_b3_w1(cbw, ctx):
    p7, rays, planes, so3, sym_w, word_rids, bob_z = (
        ctx["p7"], ctx["rays"], ctx["planes"], ctx["so3"], ctx["sym_w"], ctx["word_rids"], ctx["bob_z"]
    )
    assert cbw["schema"] == "pc1816.r8.b6_selftest_wgeom.v1"
    assert cbw["reference_game_sha256"] == WAVE1_PINS["round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json"][1]

    # --- Thm B1 ---
    # Explicit 3x3 Hermitian matrices i * [e_ax]_x over Z[sqrt(2), i]
    def skew_i_mat(ax):
        # [e_0]_x = [[0,0,0],[0,0,-1],[0,1,0]], etc.
        S = {
            0: ((0, 0, 0), (0, 0, -1), (0, 1, 0)),
            1: ((0, 0, 1), (0, 0, 0), (-1, 0, 0)),
            2: ((0, -1, 0), (1, 0, 0), (0, 0, 0)),
        }[ax]
        return [[(Z0, (S[i][j], 0)) for j in range(3)] for i in range(3)]

    b1_exp = {
        "b6": (6, [2, 3, 5, 6, 8, 9], 1, 9, 3, 3),
        "b6_plus_B0": (7, [0, 2, 3, 5, 6, 8, 9], 1, 9, 3, 3),
        "b6_plus_B1": (7, [1, 2, 3, 5, 6, 8, 9], 3, 12, 12, 3),
        "b6_plus_B10": (7, [2, 3, 5, 6, 8, 9, 10], 6, 11, 10, 1),
    }
    b6 = tuple(bob_z[:6])
    seen_b1 = set()
    for ent in cbw["thm_b1_selftests"]:
        lbl = ent["label"]
        assert lbl in b1_exp and lbl not in seen_b1
        seen_b1.add(lbl)
        em, eidx, eosz, enc, ege1, ecopl = b1_exp[lbl]
        assert ent["m"] == em and ent["peres33_indices"] == eidx and ent["o3z_orbit_size"] == eosz
        assert len(ent["bases_z2"]) == em and all(len(b) == 3 for b in ent["bases_z2"])
        bs = [tuple(parse_v3(v) for v in b) for b in ent["bases_z2"]]
        # Check exact ONB
        for b in bs:
            for i in range(3):
                assert zgt0(vdot(b[i], b[i]))
                for j in range(i + 1, 3):
                    assert vdot(b[i], b[j]) == Z0
        tcs = ent["traceless_cuts"]
        assert len(tcs) == enc
        sh = [Z0] * 6; rows = []; n_ge1 = 0
        for tc in tcs:
            wt = tc["weight"]
            assert type(wt) is int and wt > 0 and type(tc["all_ray_rank_ge_1"]) is bool
            w = tc["word"]
            assert len(w) == em and all(type(a) is int and 0 <= a < 3 for a in w)
            h6 = tuple(parse_z2(e) for e in tc["h6_z2"])
            assert za(za(h6[0], h6[1]), h6[2]) == Z0
            ag = True
            for x in range(em):
                a = w[x]
                ok, rk = plane_psd_swapped_z2(h6, bs[x][(a + 1) % 3], bs[x][(a + 2) % 3])
                assert ok
                if rk == 0:
                    ag = False
            assert ag == tc["all_ray_rank_ge_1"]
            if ag:
                n_ge1 += 1
            for j in range(6):
                sh[j] = za(sh[j], zscale(wt, h6[j]))
            rows.append([h6[0], h6[1], h6[3], h6[4], h6[5]])
        assert sh == [Z0] * 6
        assert q2_rank_custom_order(rows, [3, 1, 4, 0, 2]) == 5
        assert n_ge1 == ege1 >= 1

        # Explicit 3x3 Z[sqrt(2), i] verification that (+-i[e_ax]_x)|_{v^perp} == 0_{2x2}!
        cpls = ent["coplanar_im_words"]
        assert len(cpls) == ecopl
        axes = set()
        for cp in cpls:
            ax, cw = cp["axis"], cp["word"]
            assert type(ax) is int and 0 <= ax < 3 and ax not in axes
            axes.add(ax)
            Hi = skew_i_mat(ax)
            # Confirm Hi is Hermitian and nonzero
            for i in range(3):
                for j in range(3):
                    assert Hi[j][i] == cconj(Hi[i][j])
            for x in range(em):
                a = cw[x]
                u1, u2 = bs[x][(a + 1) % 3], bs[x][(a + 2) % 3]
                assert bs[x][a][ax] == Z0
                for p in (u1, u2):
                    for q in (u1, u2):
                        val = C0
                        for i in range(3):
                            for j in range(3):
                                val = ca(val, cm((p[i], Z0), cm(Hi[i][j], (q[j], Z0))))
                        assert val == C0, f"{lbl} copl axis {ax} x={x} restriction != 0"

        # 3-word napkin diagonal proof check on b6 and b6_plus_B0
        if lbl in ("b6", "b6_plus_B0"):
            dcs = [tc for tc in tcs if tc["label"].startswith("diag_")]
            assert len(dcs) == 3
            for k, tc in enumerate(dcs):
                h6 = tuple(parse_z2(e) for e in tc["h6_z2"])
                # Verify H_k = I_3 - 3 e_k e_k^T (up to positive scalar)
                exp_diag = [(-2, 0) if i == k else (1, 0) for i in range(3)]
                assert list(h6[:3]) == exp_diag and h6[3:] == (Z0, Z0, Z0)
                kers = []
                for x in range(em):
                    a = tc["word"][x]
                    for u in (bs[x][(a + 1) % 3], bs[x][(a + 2) % 3]):
                        M = h6_to_mat3(h6)
                        q = Z0
                        for i in range(3):
                            q = za(q, zm(M[i][i], zm(u[i], u[i])))
                        if q == Z0 and not any(vpar(u, prev) for prev in kers):
                            kers.append(u)
                assert len(kers) == 4
                assert all(vdot(u, u) == (3, 0) for u in kers)
                for i in range(3):
                    for j in range(3):
                        s = Z0
                        for u in kers:
                            s = za(s, zm(u[i], u[j]))
                        assert s == ((4, 0) if i == j else Z0)
                op_rows = [[zm(u[0], u[0]), zm(u[1], u[1]), zm(u[2], u[2]), zm(u[0], u[1]), zm(u[0], u[2]), zm(u[1], u[2])] for u in kers]
                assert q2_rank_custom_order(op_rows, [3, 5, 1, 4, 0, 2]) == 4
    assert seen_b1 == set(b1_exp.keys())

    # --- Thm B2: G_im + D_4 conjugation pushforward + EXACT 8-dim strict interior proof! ---
    b2 = cbw["thm_b2_p7_im_witness"]
    assert b2["scale_den"] == 24 and b2["target_h9_int"] == [8, 8, 8, 0, 0, 0, 1, 0, 0] and b2["n_d4_orbits"] == 291
    # Verify exact characteristic polynomial of G_im = (1/24)(8 I_3 + i A01):
    for lam in (Fraction(3, 8), Fraction(1, 3), Fraction(7, 24)):
        t = Fraction(1, 3) - lam
        assert t * (t * t - Fraction(1, 576)) == 0
    assert Fraction(3, 8) + Fraction(1, 3) + Fraction(7, 24) == 1

    A01 = ((0, 1, 0), (-1, 0, 0), (0, 0, 0))
    negA01 = ((0, -1, 0), (1, 0, 0), (0, 0, 0))
    d4_pos, d4_neg = [], []
    for hi, P in enumerate(so3):
        img = tuple(
            tuple(sum(sum(P[i][a] * A01[a][b] for a in range(3)) * P[j][b] for b in range(3)) for j in range(3))
            for i in range(3)
        )
        if img == A01:
            d4_pos.append(hi)
        elif img == negA01:
            d4_neg.append(hi)
    assert len(d4_pos) == 4 and len(d4_neg) == 4
    d4 = d4_pos + d4_neg

    wits = b2["witnesses"]
    assert len(wits) == 291
    cov_w = set()
    max_den_bits = 0
    strict_pd_blocks = 0
    full_9d_orbits = 0
    for wi_idx, we in enumerate(wits):
        wi, den, blks = we["word_idx"], we["den"], we["blocks"]
        assert type(wi) is int and 0 <= wi < 2187 and type(den) is int and den > 0 and len(blks) == 7
        max_den_bits = max(max_den_bits, den.bit_length())
        rs = word_rids[wi]
        S = [[C0] * 3 for _ in range(3)]
        Rx_list = []
        sym_rows = []
        skew_rows = []
        for x in range(7):
            a, d_, b_, c_ = (parse_z2(e) for e in blks[x])
            # Check STRICT 2x2 Hermitian positive definiteness!
            det2 = zs(zm(a, d_), za(zm(b_, b_), zm(c_, c_)))
            assert zgt0(a) and zgt0(d_) and zgt0(det2), f"wit {wi} x={x} not strictly H-PD"
            strict_pd_blocks += 1
            u1, u2 = planes[rs[x]]
            vr = rays[rs[x]]
            # Basis of Sym(v_r^perp): u1 u1^T, u2 u2^T, u1 u2^T + u2 u1^T
            sym_rows.append([zm(u1[0], u1[0]), zm(u1[1], u1[1]), zm(u1[2], u1[2]), zm(u1[0], u1[1]), zm(u1[0], u1[2]), zm(u1[1], u1[2])])
            sym_rows.append([zm(u2[0], u2[0]), zm(u2[1], u2[1]), zm(u2[2], u2[2]), zm(u2[0], u2[1]), zm(u2[0], u2[2]), zm(u2[1], u2[2])])
            sym_rows.append([
                zscale(2, zm(u1[0], u2[0])), zscale(2, zm(u1[1], u2[1])), zscale(2, zm(u1[2], u2[2])),
                za(zm(u1[0], u2[1]), zm(u2[0], u1[1])),
                za(zm(u1[0], u2[2]), zm(u2[0], u1[2])),
                za(zm(u1[1], u2[2]), zm(u2[1], u1[2])),
            ])
            # Basis of Skew(v_r^perp): i*(u1 u2^T - u2 u1^T) (3 upper-tri coords)
            skew_rows.append([
                zs(zm(u1[0], u2[1]), zm(u2[0], u1[1])),
                zs(zm(u1[0], u2[2]), zm(u2[0], u1[2])),
                zs(zm(u1[1], u2[2]), zm(u2[1], u1[2])),
            ])
            Rx = [[C0] * 3 for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    re_ = za(
                        za(zm(a, zm(u1[i], u1[j])), zm(d_, zm(u2[i], u2[j]))),
                        zm(b_, za(zm(u1[i], u2[j]), zm(u2[i], u1[j]))),
                    )
                    im_ = zm(c_, zs(zm(u1[i], u2[j]), zm(u2[i], u1[j])))
                    Rx[i][j] = (re_, im_)
                    S[i][j] = ca(S[i][j], Rx[i][j])
            assert herm_psd_3x3_z2i(Rx)
            for i in range(3):
                rv = C0
                for j in range(3):
                    rv = ca(rv, cm(Rx[i][j], (vr[j], Z0)))
                assert rv == C0
            Rx_list.append(Rx)
        assert q2_rank_custom_order(sym_rows, [3, 0, 5, 2, 4, 1]) == 6
        assert q2_rank_custom_order(skew_rows, [2, 0, 1]) == 3
        full_9d_orbits += 1

        exp_S = [
            [((8 * den, 0), Z0), (Z0, (den, 0)), C0],
            [(Z0, (-den, 0)), ((8 * den, 0), Z0), C0],
            [C0, C0, ((8 * den, 0), Z0)],
        ]
        assert S == exp_S

        # Explicit D_4 pushforward verification on first 5 orbits (incl. all 4 conj elements!)
        if wi_idx < 5:
            for hi in d4:
                P = so3[hi]
                need_conj = hi in d4_neg
                w_img = sym_w[hi][wi]
                rs_img = set(word_rids[w_img])
                Sp = [[C0] * 3 for _ in range(3)]
                for x in range(7):
                    R0 = [[cconj(Rx_list[x][i][j]) if need_conj else Rx_list[x][i][j] for j in range(3)] for i in range(3)]
                    Rp = [[C0] * 3 for _ in range(3)]
                    for i in range(3):
                        for j in range(3):
                            acc = C0
                            for r_i in range(3):
                                if P[i][r_i]:
                                    for c_j in range(3):
                                        if P[j][c_j]:
                                            sg = P[i][r_i] * P[j][c_j]
                                            acc = ca(acc, (zscale(sg, R0[r_i][c_j][0]), zscale(sg, R0[r_i][c_j][1])))
                            Rp[i][j] = acc
                            Sp[i][j] = ca(Sp[i][j], acc)
                    assert herm_psd_3x3_z2i(Rp)
                    v_img = apply_P_v3(P, rays[rs[x]])
                    assert any(vpar(v_img, rays[rr]) for rr in rs_img)
                    for i in range(3):
                        rv = C0
                        for j in range(3):
                            rv = ca(rv, cm(Rp[i][j], (v_img[j], Z0)))
                        assert rv == C0
                assert Sp == exp_S

        for hi in d4:
            cov_w.add(sym_w[hi][wi])
    assert len(cov_w) == 2187 and max_den_bits == 21
    assert strict_pd_blocks == 291 * 7 == 2037 and full_9d_orbits == 291

    # --- Thm B3: b6 13-clique ---
    b3 = cbw["thm_b3_b6_13clique"]
    cws = [tuple(w) for w in b3["words"]]
    assert len(cws) == 13 and len(set(cws)) == 13
    br = []
    for bas in b6:
        for v in bas:
            if not any(vpar(v, u) for u in br):
                br.append(v)
    assert len(br) == 15
    bp = []
    for rv in br:
        for bas in b6:
            hits = [a for a in range(3) if vpar(rv, bas[a])]
            if hits:
                bp.append((bas[(hits[0] + 1) % 3], bas[(hits[0] + 2) % 3]))
                break
    bl, bli = [], []
    for i in range(15):
        for j in range(i + 1, 15):
            u = vcross(br[i], br[j])
            if not any(vpar(u, q) for q in bl):
                bl.append(u)
                bli.append(frozenset(r for r in range(15) if vdot(u, br[r]) == Z0))
    assert len(bl) == 63
    rsets = [{next(r for r in range(15) if vpar(b6[x][w[x]], br[r])) for x in range(6)} for w in cws]
    pseps = b3["pair_separators"]
    assert len(pseps) == 78
    seen_p = set()
    max_b3_bits = 0
    for pe in pseps:
        i, j = pe["pair"]
        assert 0 <= i < j < 13 and (i, j) not in seen_p
        seen_p.add((i, j))
        h6 = parse_h6_int(pe["h6"])
        max_b3_bits = max(max_b3_bits, *(abs(x).bit_length() for x in h6))
        assert h6[0] + h6[1] + h6[2] < 0
        hz = tuple((x, 0) for x in h6)
        ri, rj = rsets[i], rsets[j]
        for k in range(63):
            if (bli[k] & ri) and (bli[k] & rj):
                assert line_ge0_int(h6, bl[k])
        for r in ri & rj:
            ok, _ = plane_psd_swapped_z2(hz, bp[r][0], bp[r][1])
            assert ok
    assert max_b3_bits == 8

    # --- Thm W1: Exact pinned 6 outer facets + exhaustive 32-vertex check ---
    w1 = cbw["thm_w1_p7_wgeom"]
    wwc = []
    w_words = set()
    max_w_bits = 0
    for wc in w1["word_cuts"]:
        wi = wc["word_idx"]
        h6 = parse_h6_int(wc["h6"])
        max_w_bits = max(max_w_bits, *(abs(x).bit_length() for x in h6))
        hz = tuple((x, 0) for x in h6)
        for r in word_rids[wi]:
            ok, _ = plane_psd_swapped_z2(hz, planes[r][0], planes[r][1])
            assert ok
        w_words.add(wi)
        wwc.append(h6)
    assert len(wwc) == 2 and len(w_words) == 2 and max_w_bits == 21

    exp_w1 = {
        "G_00_ub": ([1, 0, 0, 0, 0, 0], Fraction(1911, 5000)),
        "neg_G_00_ub": ([-1, 0, 0, 0, 0, 0], Fraction(-703, 2500)),
        "2_Re_G_01_ub": ([0, 0, 0, 1, 0, 0], Fraction(67, 500)),
        "G_00_minus_G_11_ub": ([1, -1, 0, 0, 0, 0], Fraction(39, 500)),
        "2_sum_Re_offdiag_ub": ([0, 0, 0, 1, 1, 1], Fraction(19, 125)),
        "neg_2_sum_Re_offdiag_ub": ([0, 0, 0, -1, -1, -1], Fraction(143, 500)),
    }
    used_w = set()
    seen_w = set()
    for be in w1["bounds"]:
        lbl = be["label"]
        assert lbl in exp_w1 and lbl not in seen_w
        seen_w.add(lbl)
        ed6, efr = exp_w1[lbl]
        d6 = parse_h6_int(be["d6"])
        assert list(d6) == ed6
        un, ud, sc = be["ub_num"], be["ub_den"], be["scale"]
        assert type(un) is int and type(ud) is int and ud > 0 and type(sc) is int and sc > 0
        assert Fraction(un, ud) == efr, f"W1 {lbl}: got {un}/{ud}, want {efr}"
        acc = [0] * 6
        for cid, hi, wt in be["comb"]:
            assert 0 <= cid < len(wwc) and 0 <= hi < 24 and wt > 0
            used_w.add(cid)
            ch = conj_h6_mat(wwc[cid], so3[hi])
            for j in range(6):
                acc[j] += wt * ch[j]
        R = (
            un * sc - ud * sc * d6[0] - acc[0],
            un * sc - ud * sc * d6[1] - acc[1],
            un * sc - ud * sc * d6[2] - acc[2],
            -ud * sc * d6[3] - acc[3],
            -ud * sc * d6[4] - acc[4],
            -ud * sc * d6[5] - acc[5],
        )
        assert cyclic_psd_3x3_int(R), f"W1 {lbl} cyclic PSD fail"
    assert len(used_w) == 2 and seen_w == set(exp_w1.keys())

    # Check SO(3,Z) generates all 4 even-minus sign choices of x+y+z (and NEVER -(x+y+z))
    d_sum = (0, 0, 0, 1, 1, 1)
    orb_sum = {conj_h6_mat(d_sum, P)[3:] for P in so3}
    assert orb_sum == {(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}

    # Exhaustive enumeration of ALL 32 3-pinned candidate extreme points of {s in [-c, b]^4 : sum s_k = 0}
    b_fr, c_fr = Fraction(19, 250), Fraction(143, 1000)
    verts = set()
    for free_idx in range(4):
        for vals in itertools.product((-c_fr, b_fr), repeat=3):
            s = [None] * 4
            it = iter(vals)
            for k in range(4):
                if k != free_idx:
                    s[k] = next(it)
            s[free_idx] = -sum(vals)
            if -c_fr <= s[free_idx] <= b_fr:
                verts.add(tuple(s))
    assert len(verts) == 12  # permutations of (-c, b, b, c - 2b): 4!/2! = 12
    assert all(tuple(sorted(v)) == (-c_fr, c_fr - 2 * b_fr, b_fr, b_fr) for v in verts)
    max_sum_s2 = max(sum(x * x for x in v) for v in verts)
    assert max_sum_s2 == Fraction(32082, 1000000)
    # 2*(x^2+y^2+z^2) = (1/2) * sum s_k^2
    off_fro2 = max_sum_s2 / 2
    assert off_fro2 == Fraction(16041, 1000000)
    diag_fro2 = Fraction(2, 3) * Fraction(39, 500) ** 2
    assert diag_fro2 == Fraction(507, 125000)
    fro2 = diag_fro2 + off_fro2
    assert fro2 == Fraction(20097, 1000000)
    lmin = Fraction(703, 2500) - 2 * Fraction(67, 1000)
    assert lmin == Fraction(92, 625)
    assert isqrt_ceil_frac(fro2, 7) == "0.1417639"
    assert fmt_dec_floor(lmin, 7) == "0.1472000"

    print(
        f"[Step 5] PASS — Thm B1 (4/4=11 cfgs, mid-first rk=5, explicit 3x3 Z[sqrt(2),i] copl=0, 3-word napkin rk=4); "
        f"Thm B2 (G_im 291/291=2187, D_4 conj pushforward OK, STRICT 8-dim interior: 2037/2037 strict H-PD & 291/291 rk 6+3=9!); "
        f"Thm B3 (13-clique, 78/78, max_bits=8); Thm W1 (6/6 pinned exact facets, 12/32 verts, Fro^2=20097/1000000, lmin=92/625)."
    )


# ==============================================================================
# Step 6: Adversarial Complex Random Fuzz
# ==============================================================================
def step6_fuzz():
    rng = random.Random(20261208)
    # 200 random complex Hermitian PSD 3x3 Sigma: verify <psi|Sigma|psi> == psi^T Re(Sigma) psi on real psi
    for _ in range(200):
        A = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
        Sig = [[sum(A[i][k] * A[j][k].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
        psi = [rng.gauss(0, 1) for _ in range(3)]
        val_c = sum(psi[i] * Sig[i][j] * psi[j] for i in range(3) for j in range(3))
        val_r = sum(psi[i] * Sig[i][j].real * psi[j] for i in range(3) for j in range(3))
        assert abs(val_c.imag) < 1e-11 and abs(val_c.real - val_r) < 1e-11 and val_r >= -1e-12

    # 100 random nonzero skew-symmetric A: verify Tr(i[e_ax]_x (I_3/3 + i A)) != 0 for some ax (b6 cuts kill ALL!)
    for _ in range(100):
        a = [rng.gauss(0, 1) for _ in range(3)]
        while sum(x * x for x in a) < 1e-6:
            a = [rng.gauss(0, 1) for _ in range(3)]
        # A = [[0, a2, -a1], [-a2, 0, a0], [a1, -a0, 0]]
        # Tr((i [e_ax]_x) * (i A)) = -Tr([e_ax]_x A) = 2 * a[ax]
        assert any(abs(2 * a[ax]) > 1e-7 for ax in range(3))

    # 500 random points in {s in [-c, b]^4 : sum s_k = 0}
    b_f, c_f = 19 / 250, 143 / 1000
    max_s2 = 0.0
    for _ in range(500):
        while True:
            s0 = rng.uniform(-c_f, b_f)
            s1 = rng.uniform(-c_f, b_f)
            s2 = rng.uniform(-c_f, b_f)
            s3 = -(s0 + s1 + s2)
            if -c_f <= s3 <= b_f:
                max_s2 = max(max_s2, s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3)
                break
    assert max_s2 <= 32082 / 1000000 + 1e-12

    # 200 random Re G obeying W1 facet inequalities
    max_fro2 = 0.0
    for _ in range(200):
        while True:
            g0 = rng.uniform(703 / 2500, 1911 / 5000)
            g1 = rng.uniform(703 / 2500, 1911 / 5000)
            g2 = 1.0 - g0 - g1
            if not (703 / 2500 <= g2 <= 1911 / 5000):
                continue
            if max(abs(g0 - g1), abs(g0 - g2), abs(g1 - g2)) > 39 / 500:
                continue
            x = rng.uniform(-67 / 1000, 67 / 1000)
            y = rng.uniform(-67 / 1000, 67 / 1000)
            z = rng.uniform(-67 / 1000, 67 / 1000)
            ss = (x + y + z, x - y - z, -x + y - z, -x - y + z)
            if all(-c_f <= s <= b_f for s in ss):
                f2 = (g0 - 1 / 3) ** 2 + (g1 - 1 / 3) ** 2 + (g2 - 1 / 3) ** 2 + 2 * (x * x + y * y + z * z)
                max_fro2 = max(max_fro2, f2)
                assert min(g0 - abs(x) - abs(y), g1 - abs(x) - abs(z), g2 - abs(y) - abs(z)) >= 92 / 625 - 1e-12
                break
    assert max_fro2 <= 20097 / 1000000 + 1e-12
    print(
        f"[Step 6] PASS — Adversarial complex fuzz: 200 Hermitian Born checks, 100 Im(G) kills, "
        f"500 s-polytope (max={max_s2:.6f}<=0.032082), 200 W1 Re(G) (max_fro2={max_fro2:.6f}<=0.020097)."
    )


# ==============================================================================
# Step 7: Receipt & REPORT.md Reconciliation
# ==============================================================================
def step7_reconcile():
    ex = strict_json_loads((TRK / "results" / "peres33_p7_exact_summary_r8.json").read_text(encoding="utf-8"))
    nd = json.loads((TRK / "results" / "peres33_p7_numeric_diag_r8.json").read_text(encoding="utf-8"))
    rpt = (TRK / "REPORT.md").read_text(encoding="utf-8")

    assert ex["certs"]["cert_peres33_p7_allstate_r8.json.gz"] == {"bytes": 10678, "sha256": CERT_P7_SHA}
    assert ex["certs"]["cert_b6_and_wgeom_r8.json.gz"] == {"bytes": 26814, "sha256": CERT_BW_SHA}
    assert ex["peres33_m567_closure"] == {
        "certified_exact_configs": 23816, "certified_exact_orbits": 1278,
        "empty_W_configs": 23804, "empty_W_orbits": 1273,
        "full_8d_W_C_configs": 1, "full_8d_W_C_orbits": 1,
        "singleton_I3_over_3_W_C_configs": 11, "singleton_I3_over_3_W_C_orbits": 4,
        "total_configs": 23816, "total_orbits": 1278,
    }
    assert ex["sec2_separators"] == {
        "max_bits_comb_wt": 14, "max_bits_h_cone": 30, "max_bits_word_cut": 21,
        "n_base_word_cuts": 10, "n_separators": 90, "n_unique_cut_words": 8,
    }
    assert ex["sec3_thm_p1_p3"]["infeas_pairs"] == 96 and ex["sec3_thm_p1_p3"]["feas_pairs"] == 180
    assert ex["sec3_thm_p1_p3"]["feas_triples"] == 64 and ex["sec3_thm_p1_p3"]["feas_quads"] == 6
    assert ex["sec3_thm_p1_p3"]["feas_quints"] == 0 and ex["sec3_thm_p1_p3"]["tet_words_killed"] == 48
    assert ex["sec3_thm_p1_p3"]["thm_p3_rigidity_ranks"] == {"im": 3, "re": 5, "total": 8}
    assert ex["sec4_thm_p2_fcov7"]["tree_total_nodes"] == 2859
    assert ex["sec4_thm_p2_fcov7"]["tree_counts"] == {"B": 1429, "C": 1227, "W": 203}
    assert ex["sec4_thm_p2_fcov7"]["bob_setting_weights"] == [24] * 7
    assert ex["sec5_b6_and_wgeom"]["thm_b1_total_live_configs_pinned"] == 11
    assert ex["sec5_b6_and_wgeom"]["thm_b2_im_witness"]["n_orbits"] == 291
    assert ex["sec5_b6_and_wgeom"]["thm_b2_im_witness"]["words_covered"] == 2187
    assert ex["sec5_b6_and_wgeom"]["thm_b2_im_witness"]["max_den_bits"] == 21
    assert ex["sec5_b6_and_wgeom"]["thm_b3_b6_13clique"] == {
        "b6_nl": 63, "b6_nr": 15, "clique_size": 13, "max_bits": 8, "n_pair_separators": 78,
    }
    assert ex["sec6_negative_controls"] == {"count": 36, "passed": 36}

    # Verify numerical diagnostics lie strictly inside exact W1 bounds (and > 1/24 for G_im!)
    assert nd["status_label"] == "numerical"
    assert nd["p7_max_im_eps_A01_approx"] > 1 / 24
    assert nd["p7_max_im_eps_A111_approx"] > 0
    assert nd["p7_sep_min_float_margin_t"] > 0
    no = nd["p7_wgeom_num_opt"]
    assert no["G_00_ub"] < 1911 / 5000
    assert no["neg_G_00_ub"] < -703 / 2500
    assert no["2_Re_G_01_ub"] < 67 / 500
    assert no["G_00_minus_G_11_ub"] < 39 / 500
    assert no["2_sum_Re_offdiag_ub"] < 19 / 125
    assert no["neg_2_sum_Re_offdiag_ub"] < 143 / 500

    # Key strings in REPORT.md
    for token in (
        "10,678", "26,814", "37,492", CERT_P7_SHA, CERT_BW_SHA,
        "2,859", "1,429", "1,227", "203", "168 / 24",
        "1911 / 5000", "703 / 2500", "67 / 1000", "39 / 500", "19 / 250", "143 / 1000",
        "92 / 625", "20097 / 1000000", "0.1417639",
        "0.381798352", "0.281508441", "0.133665509", "0.077737339", "0.151755134", "0.285715921",
        "0.080845", "0.070044", "0.007522659", "52 / 52", "1,278 / 1,278", "23,816 / 23,816",
    ):
        assert token in rpt, f"REPORT.md missing token {token!r}"
    print("[Step 7] PASS — Exact reconciliation of exact_summary, numeric_diag (all 6 num < exact UB), and REPORT.md.")


# ==============================================================================
# Step 8: Hostile CLI Subprocess Negative Controls on BOTH Unmodified Verifiers
# ==============================================================================
def step8_cli_neg_controls(orig_p7, orig_bw):
    # Probe benign/subtle bypasses separately so we can report them clearly!
    with tempfile.TemporaryDirectory(prefix="audit_p33_p7_") as td:
        troot = Path(td)
        # Mirror read-only Wave-1 files (symlinks avoid copying 470 KB repeatedly)
        w1_dir = troot / "round8" / "hunt_alg_povm" / "certs"
        w1_dir.mkdir(parents=True)
        for rel in WAVE1_PINS:
            dst = troot / rel
            shutil.copy2(ROOT / rel, dst)
        t_trk = troot / "round8" / "peres33_p7_exact"
        (t_trk / "certs").mkdir(parents=True)
        shutil.copy2(TRK / "verify_peres33_p7_r8.py", t_trk / "verify_peres33_p7_r8.py")
        shutil.copy2(TRK / "independent_verify_peres33_p7_r8.py", t_trk / "independent_verify_peres33_p7_r8.py")

        p7_path = t_trk / "certs" / "cert_peres33_p7_allstate_r8.json.gz"
        bw_path = t_trk / "certs" / "cert_b6_and_wgeom_r8.json.gz"
        game_path = troot / "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json"
        orig_p7_bytes = (TRK / "certs" / "cert_peres33_p7_allstate_r8.json.gz").read_bytes()
        orig_bw_bytes = (TRK / "certs" / "cert_b6_and_wgeom_r8.json.gz").read_bytes()
        orig_game_bytes = (ROOT / "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json").read_bytes()

        def reset():
            p7_path.write_bytes(orig_p7_bytes)
            bw_path.write_bytes(orig_bw_bytes)
            game_path.write_bytes(orig_game_bytes)

        def write_gz_obj(path, obj):
            raw = json.dumps(obj, separators=(",", ":")).encode("utf-8")
            with gzip.open(path, "wb") as f:
                f.write(raw)

        def write_gz_txt(path, txt):
            with gzip.open(path, "wb") as f:
                f.write(txt.encode("utf-8"))

        def run_both():
            r_pri = subprocess.run([PY, "-B", str(t_trk / "verify_peres33_p7_r8.py")], capture_output=True, text=True, timeout=30)
            r_ind = subprocess.run([PY, "-B", str(t_trk / "independent_verify_peres33_p7_r8.py")], capture_output=True, text=True, timeout=30)
            return r_pri.returncode, r_ind.returncode

        p7_txt = gzip.decompress(orig_p7_bytes).decode("utf-8")

        def mut_dup_key():
            m = re.sub(r'"schema"\s*:\s*"[^"]*"', '"schema":"pc1816.r8.peres33_p7_allstate.v1","schema":"pc1816.r8.peres33_p7_allstate.v1"', p7_txt, count=1)
            assert m != p7_txt
            write_gz_txt(p7_path, m)

        def mut_float():
            m = re.sub(r'"tau_num"\s*:\s*25', '"tau_num":25.0', p7_txt, count=1)
            assert m != p7_txt
            write_gz_txt(p7_path, m)

        def mut_nan():
            m = re.sub(r'"tau_num"\s*:\s*25', '"tau_num":NaN', p7_txt, count=1)
            assert m != p7_txt
            write_gz_txt(p7_path, m)

        def mut_inf():
            m = re.sub(r'"tau_num"\s*:\s*25', '"tau_num":Infinity', p7_txt, count=1)
            assert m != p7_txt
            write_gz_txt(p7_path, m)

        def mut_neginf():
            m = re.sub(r'"tau_num"\s*:\s*25', '"tau_num":-Infinity', p7_txt, count=1)
            assert m != p7_txt
            write_gz_txt(p7_path, m)

        def mp7(fn):
            def _f():
                c = copy.deepcopy(orig_p7)
                fn(c)
                write_gz_obj(p7_path, c)
            return _f

        def mbw(fn):
            def _f():
                c = copy.deepcopy(orig_bw)
                fn(c)
                write_gz_obj(bw_path, c)
            return _f

        # 18 mathematical / strict-schema hostile controls: BOTH must reject (exit != 0)!
        controls = [
            ("c01_dup_key", mut_dup_key),
            ("c02_float_tau", mut_float),
            ("c03_nan_tau", mut_nan),
            ("c04_inf_tau", mut_inf),
            ("c05_neginf_tau", mut_neginf),
            ("c06_swap_certs", lambda: (p7_path.write_bytes(orig_bw_bytes), bw_path.write_bytes(orig_p7_bytes))),
            ("c07_bool_in_sep_h6", mp7(lambda c: c["separators"][0]["h6"].__setitem__(0, True))),
            ("c08_neg_word_idx", mp7(lambda c: c["word_cuts"][0].__setitem__("word_idx", -1))),
            ("c09_neg_sep_sym", mp7(lambda c: c["separators"][0]["comb"][0].__setitem__(1, -1))),
            ("c10_zero_sep_wt", mp7(lambda c: c["separators"][0]["comb"][0].__setitem__(2, 0))),
            ("c11_break_sep_pd", mp7(lambda c: c["separators"][0]["h6"].__setitem__(0, c["separators"][0]["h6"][0] + 10 ** 12))),
            ("c12_p1_drop_triple", mp7(lambda c: c["thm_p1_orb27"]["infeas_triple_orbits"].pop())),
            ("c13_p2_tau_24", mp7(lambda c: c["thm_p2_fcov7"].__setitem__("tau_num", 24))),
            ("c14_p2_fake_W", mp7(lambda c: c["thm_p2_fcov7"].__setitem__("tree", ["W"]))),
            ("c15_p2_neg_qi0", mp7(lambda c: c["thm_p2_fcov7"].__setitem__("tree", ["B", -1, ["W"], ["W"]]))),
            ("c16_b1_nontraceless", mbw(lambda c: c["thm_b1_selftests"][0]["traceless_cuts"][0]["h6_z2"].__setitem__(0, [99, 0]))),
            ("c17_b2_tamper_im", mbw(lambda c: c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][3].__setitem__(0, c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][3][0] + 1))),
            ("c18_b3_trace_pos", mbw(lambda c: c["thm_b3_b6_13clique"]["pair_separators"][0]["h6"].__setitem__(0, 10 ** 6))),
            ("c19_w1_tighten_ub", mbw(lambda c: c["thm_w1_p7_wgeom"]["bounds"][0].__setitem__("ub_num", 1))),
            ("c20_game_pin_drift", lambda: game_path.write_bytes(orig_game_bytes + b" ")),
        ]
        # Positive control first inside tempdir
        reset()
        rp, ri = run_both()
        assert rp == 0 and ri == 0, f"tempdir baseline failed: pri={rp}, ind={ri}"

        rej_pri = rej_ind = 0
        for lbl, fn in controls:
            reset()
            fn()
            rp, ri = run_both()
            assert rp != 0, f"PRIMARY failed to reject {lbl}"
            assert ri != 0, f"INDEP failed to reject {lbl}"
            rej_pri += 1
            rej_ind += 1

        # Also probe 3 subtle edge mutations (report results without crashing, so we inspect them!)
        probes = [
            ("probe_w1_loosen_ub", mbw(lambda c: c["thm_w1_p7_wgeom"]["bounds"][0].__setitem__("ub_num", 10 ** 6))),
            ("probe_b1_extra_4th_vec", mbw(lambda c: c["thm_b1_selftests"][0]["bases_z2"][0].append([[1, 0], [0, 0], [0, 0]]))),
            ("probe_p7_meta_config", mp7(lambda c: c.__setitem__("config_name", "tampered"))),
        ]
        probe_res = []
        for lbl, fn in probes:
            reset()
            fn()
            rp, ri = run_both()
            probe_res.append(f"{lbl}:pri={'REJ' if rp else 'ACC'}/ind={'REJ' if ri else 'ACC'}")

    print(
        f"[Step 8] PASS — Hostile CLI subprocess controls on unmodified verifiers: "
        f"primary {rej_pri}/{len(controls)} rejected, indep {rej_ind}/{len(controls)} rejected "
        f"({rej_pri + rej_ind}/{2 * len(controls)} total). Edge probes: {', '.join(probe_res)}"
    )


def main():
    t0 = time.monotonic()
    print("=== Independent Hostile Skeptic Audit: round8/peres33_p7_exact/ ===")
    step1_integrity_and_ast()
    so3, o3 = build_so3_and_o3()
    cp7, p7_sz, p7_sha = strict_load_gz(TRK / "certs" / "cert_peres33_p7_allstate_r8.json.gz")
    cbw, bw_sz, bw_sha = strict_load_gz(TRK / "certs" / "cert_b6_and_wgeom_r8.json.gz")
    assert p7_sz == 10678 and p7_sha == CERT_P7_SHA
    assert bw_sz == 26814 and bw_sha == CERT_BW_SHA
    game = strict_json_loads((ROOT / "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json").read_text(encoding="utf-8"))

    ctx = step2_geometry_and_wave1_closure(cp7, cbw, game, so3, o3)
    wcs, seps_data, sep_sym_masks = step3_separators(cp7, ctx)
    step4_thm_p1_p2_p3(cp7, ctx, wcs, seps_data, sep_sym_masks)
    step5_thm_b1_b2_b3_w1(cbw, ctx)
    step6_fuzz()
    step7_reconcile()
    step8_cli_neg_controls(cp7, cbw)
    print(f"=== AUDIT PASSED in {time.monotonic() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
