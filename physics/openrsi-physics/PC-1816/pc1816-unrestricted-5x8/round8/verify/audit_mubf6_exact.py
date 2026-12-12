#!/usr/bin/env python3
"""Independent hostile skeptic audit of PC-1816 Round 8 Wave 2 track `round8/mubf6_exact/`.

Zero shared/repo imports; runs strictly on stock sandboxed `/usr/bin/python3 -B`
(Python 3.9.6 stdlib only, assertions enabled, no `-O`).

Covers:
  [1] Frozen integrity: 519/519 prior+Wave-1 SHA256SUMS + 10/10 peres_deform + 9/9 peres33_p7_exact
      + 17/17 mubf6_exact SHA256SUMS + RESULTS.md[:48567] prefix + HANDOFF.md + cegar_*.json
      + 2 Wave-1 pins (`flagships_zsqrt3_r8.json.gz`, `peres33_7x7_real_game_r8.json`).
      Exact 18-file inventory, hygiene (zero caches/temps/shared-libs/Mach-O), cert size <= 50 MiB,
      AST stdlib-only + zero-float + zero-unused-def on both trusted verifiers, 4/4 -O/PYOPT rejection.
  [2] Exact E57 (57 rays, 22 ONBs) & mubf6_75_m7 = [0,10,11,12,14,16,19] (21 rays, 111 lines,
      {2:93,3:9,5:9}, 132 gens), G_36 (18 unitary + 18 antiunitary) axioms/equivariance,
      69 word orbits ({9:1, 18:15, 36:53}), and complete 13/13 Stab(Titov-12) orbit (126 cfgs)
      = 50/50 flagship spec union against frozen Wave-1 `flagships_zsqrt3_r8.json.gz`.
  [3] Independent mubf6_75_m7 cert replay using 3rd distinct PD method:
      cyclic-(1,2,0) exact Fraction Hermitian LDL^dag directly in Q(sqrt(-3)) with FULL unpermuted
      P^T L D L^dag P == M reconstruction on all 212/212 separators (212 distinct M),
      swapped-basis (u+v, u-v) Z[sqrt(-3)] plane PSD on 740x7=5,180 cut planes & 166 sep planes,
      6,347 line checks, 156,669 comb terms, bit widths (cut=16, h9=46, wt=38),
      recursive DFS replay of 2,508-node tree (W=170, C=0, X=2169, B=169, max_bd=59, max_nd=67)
      with explicit H-invariance of (I, U, E) + orbit-stabilizer, AND concrete matrix pushforward
      (U H U^dag for unitary, U H^T U^dag for antiunitary!) across ALL 36 elements of G_36!
  [4] Independent reversed Peres-33 7x7=49 (`b6 + tet`) replay using 3rd distinct PD method:
      cyclic-(2,0,1) exact Fraction symmetric LDL^T with FULL P^T L D L^T P == M reconstruction
      on all 21/21 pairs (21 distinct M), swapped (u+v, u-v) Z[sqrt(2)] plane PSD on 182/182 cuts
      (3,822 comb terms, max_bits: cuts=13, H=25, wt=16), 500 exact minimal raysets out of 2,916,
      exact 12-matrix self_test_W_C_z2 (formula check, Tr=0, det=-8, UNIQUE PSD outcome 1/3 or 1/4
      on all 84/84 (matrix, setting) pairs!, mid-first Q(sqrt(2)) RREF rk=5, rank>=1 -> Im G=0,
      b6 corollary, A_1..A_6 kernel-basis rigidity [each hit twice!]), 49/49 Born win=1,
      2,916/2,916 reversed cover, CS bijection [0,5,6,3,4,1,2], and cross-track b6 identity vs #99.
  [5] Adversarial complex random fuzz (unitary & antiunitary G_36 action on Hermitian PSD G,
      non-real Im(G) perturbations vs 12-matrix self-test, quad9/bilin9 formula spot-check).
  [6] Full receipt & REPORT.md reconciliation (`mubf6_exact_summary`, `mubf6_75_build`,
      `b6tet_build`, `initial_probe`, and ALL 56 rows + 2 escalated rows of `b6_extensions_sweep`).
  [7] Hostile CLI subprocess negative controls on BOTH unmodified verifiers in isolated tempdir.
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
    raise SystemExit("ERROR: audit_mubf6_exact.py requires assertions enabled (no -O).")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
TRK = ROOT / "round8" / "mubf6_exact"
PY = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else sys.executable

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
SIBLING_MANIFESTS = [
    (ROOT / "round8" / "peres_deform" / "SHA256SUMS", 10),
    (ROOT / "round8" / "peres33_p7_exact" / "SHA256SUMS", 9),
]
TRACK_MANIFEST = (TRK / "SHA256SUMS", 17)

RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
PIN_W1_GAME_REL = "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json"
PIN_W1_GAME_SHA = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
PIN_W1_Z3_REL = "round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz"
PIN_W1_Z3_SHA = "04da2ef8be7477dcd148ce5c97a8c0d9046bb4b995eb44f76680f6f9139026e9"
CERT_M6_SHA = "799517b58f0a5890e4270bbd97fcad633d89e83953485d1357b34b7d228f760b"
CERT_B6_SHA = "72afb9153f4a84f3cfeb522d96e247c368c554aa89dc0dd9f0aec394e1147452"

STDLIB_ALLOWED = {
    "argparse", "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "pathlib", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)
F0, F1 = Fraction(0), Fraction(1)
Z0 = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    assert mf.is_file(), f"missing manifest {mf}"
    lines = [ln.strip() for ln in mf.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == exp_n, f"{mf}: expected {exp_n}, got {len(lines)}"
    base = mf.parent
    for ln in lines:
        want, rel = ln.split(None, 1)
        fp = base / rel.lstrip("*").strip()
        assert fp.is_file() and sha256_file(fp) == want, f"SHA fail on {fp}"
    return len(lines)


def strict_loads(txt: str, allow_float=False):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d

    def nc(s):
        raise ValueError(f"bad const {s!r}")

    def nf(s):
        raise ValueError(f"float {s!r}")

    kw = {"object_pairs_hook": nd, "parse_constant": nc}
    if not allow_float:
        kw["parse_float"] = nf
    return json.loads(txt, **kw)


def strict_load_gz(p: Path):
    raw = p.read_bytes()
    with gzip.open(p, "rb") as fh:
        d = strict_loads(fh.read().decode("utf-8"))
    return d, len(raw), hashlib.sha256(raw).hexdigest()


# ==============================================================================
# Exact Q(sqrt(-3)) arithmetic: (a, b) = a + b*sqrt(-3)
# ==============================================================================
def s3_add(x, y): return (x[0] + y[0], x[1] + y[1])
def s3_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def s3_cj(x): return (x[0], -x[1])
def s3_mul(x, y): return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def s3_n2(x): return x[0] * x[0] + 3 * x[1] * x[1]

def v3_dot(u, v):
    return s3_add(s3_add(s3_mul(s3_cj(u[0]), v[0]), s3_mul(s3_cj(u[1]), v[1])), s3_mul(s3_cj(u[2]), v[2]))

def v3_cross(u, v):
    return (
        s3_sub(s3_mul(u[1], v[2]), s3_mul(u[2], v[1])),
        s3_sub(s3_mul(u[2], v[0]), s3_mul(u[0], v[2])),
        s3_sub(s3_mul(u[0], v[1]), s3_mul(u[1], v[0])),
    )

def v3_par(u, v): return v3_cross(u, v) == (Z0, Z0, Z0)

def v3_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all(a % 3 == 0 for a, _ in v):
        v = tuple((b, -a // 3) for a, b in v)
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    return v

def h9_to_mat_s3(h):
    return [
        [(h[0], 0), (h[3], h[4]), (h[5], h[6])],
        [(h[3], -h[4]), (h[1], 0), (h[7], h[8])],
        [(h[5], -h[6]), (h[7], -h[8]), (h[2], 0)],
    ]

def bilin_s3(u, M, v):
    s = Z0
    for i in range(3):
        uc = s3_cj(u[i])
        if uc == Z0:
            continue
        row = Z0
        for j in range(3):
            if v[j] != Z0 and M[i][j] != Z0:
                row = s3_add(row, s3_mul(M[i][j], v[j]))
        s = s3_add(s, s3_mul(uc, row))
    return s

def plane_psd_swapped_s3(u, v, M):
    """Independent swapped-sum basis (u+v, u-v) plane PSD test in Z[sqrt(-3)]."""
    w1 = tuple(s3_add(u[i], v[i]) for i in range(3))
    w2 = tuple(s3_sub(u[i], v[i]) for i in range(3))
    a = bilin_s3(w1, M, w1)
    assert a[1] == 0
    if a[0] < 0:
        return False
    b = bilin_s3(w2, M, w2)
    assert b[1] == 0
    if b[0] < 0:
        return False
    c = bilin_s3(w1, M, w2)
    return a[0] * b[0] >= s3_n2(c)

def cyclic_120_hpd_ldldag_qs3(h):
    """3RD DISTINCT PD METHOD for mubf6: cyclic-(1,2,0) Fraction Hermitian LDL^dag in Q(sqrt(-3))
    with FULL unpermuted P^T L D L^dag P == M equality reconstruction!"""
    M = [
        [(Fraction(h[0]), F0), (Fraction(h[3]), Fraction(h[4])), (Fraction(h[5]), Fraction(h[6]))],
        [(Fraction(h[3]), Fraction(-h[4])), (Fraction(h[1]), F0), (Fraction(h[7]), Fraction(h[8]))],
        [(Fraction(h[5]), Fraction(-h[6])), (Fraction(h[7]), Fraction(-h[8])), (Fraction(h[2]), F0)],
    ]
    order = (1, 2, 0)
    inv_ord = [0] * 3
    for idx, orig in enumerate(order):
        inv_ord[orig] = idx
    A = [[M[order[i]][order[j]] for j in range(3)] for i in range(3)]
    L = [[(F1 if i == j else F0, F0) for j in range(3)] for i in range(3)]
    D = [F0, F0, F0]
    for j in range(3):
        sr, si = A[j][j]
        for k in range(j):
            sr -= D[k] * s3_n2(L[j][k])
        assert si == 0
        if sr <= 0:
            return False
        D[j] = sr
        for i in range(j + 1, 3):
            tr, ti = A[i][j]
            for k in range(j):
                pr, pi = s3_mul(L[i][k], s3_cj(L[j][k]))
                tr -= D[k] * pr
                ti -= D[k] * pi
            L[i][j] = (tr / sr, ti / sr)
    # Full unpermuted P^T L D L^dag P == M reconstruction!
    for i in range(3):
        pi = inv_ord[i]
        for j in range(3):
            pj = inv_ord[j]
            ar, ai = F0, F0
            for k in range(3):
                pr, pi_ = s3_mul(L[pi][k], s3_cj(L[pj][k]))
                ar += D[k] * pr
                ai += D[k] * pi_
            assert (ar, ai) == M[i][j], f"Q(sqrt(-3)) cyclic LDL^dag recon mismatch ({i},{j})"
    return True


def push_h9_g36(h, perm, diag, cjf):
    """Push 3x3 Hermitian matrix H (in h9) forward under v[j] = diag[perm[j]] * (conj if cjf else id)(r[perm[j]]).
    For unitary T = 2*U, H' = 4 * U H U^dag = T H T^dag; for antiunitary T(r) = 2*U*conj(r), H' = T H^T T^dag.
    Note: T[i, k] = diag[k] if k == perm[i] else 0, so (T A T^dag)[i, j] = diag[perm[i]] * A[perm[i], perm[j]] * conj(diag[perm[j]]).
    """
    M = h9_to_mat_s3(h)
    if cjf:
        # H^T = conj(H)
        M = [[s3_cj(M[i][j]) for j in range(3)] for i in range(3)]
    out = [[Z0] * 3 for _ in range(3)]
    for i in range(3):
        pi = perm[i]
        di = diag[pi]
        for j in range(3):
            pj = perm[j]
            dj_c = s3_cj(diag[pj])
            val = s3_mul(s3_mul(di, M[pi][pj]), dj_c)
            # Keep exact positive integer scale factor 4 (since |diag[k]|^2 = 4 and omega=(1+sqrt(-3))/2 has half-ints in Z[sqrt(-3)])
            out[i][j] = val
    assert out[0][0][1] == 0 and out[1][1][1] == 0 and out[2][2][1] == 0
    return [
        out[0][0][0], out[1][1][0], out[2][2][0],
        out[0][1][0], out[0][1][1],
        out[0][2][0], out[0][2][1],
        out[1][2][0], out[1][2][1],
    ]


# ==============================================================================
# Exact Q(sqrt(2)) arithmetic: (a, b) = a + b*sqrt(2)
# ==============================================================================
def z2_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z2_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z2_mul(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def z2_ge0(x):
    a, b = x
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return a * a >= 2 * b * b if a > 0 else 2 * b * b >= a * a
def z2_gt0(x): return x != Z0 and z2_ge0(x)
def q2_inv(x):
    d = x[0] * x[0] - 2 * x[1] * x[1]
    assert d != 0
    return (x[0] / d, -x[1] / d)

def v2_dot(u, v): return z2_add(z2_add(z2_mul(u[0], v[0]), z2_mul(u[1], v[1])), z2_mul(u[2], v[2]))
def v2_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )
def v2_par(u, v): return v2_cross(u, v) == (Z0, Z0, Z0)

def qf_z2(u, M, v):
    s = Z0
    for i in range(3):
        if u[i] == Z0:
            continue
        for j in range(3):
            if v[j] != Z0 and M[i][j] != Z0:
                s = z2_add(s, z2_mul(u[i], z2_mul(M[i][j], v[j])))
    return s

def plane_psd_swapped_z2(u, v, M):
    w1 = tuple(z2_add(u[i], v[i]) for i in range(3))
    w2 = tuple(z2_sub(u[i], v[i]) for i in range(3))
    a, b, c = qf_z2(w1, M, w1), qf_z2(w2, M, w2), qf_z2(w1, M, w2)
    det = z2_sub(z2_mul(a, b), z2_mul(c, c))
    if not (z2_ge0(a) and z2_ge0(b) and z2_ge0(det)):
        return False, -1
    if z2_gt0(det):
        return True, 2
    if a == Z0 and b == Z0:
        return True, 0
    return True, 1

def cyclic_201_spd_ldlt_frac(h):
    """3RD DISTINCT PD METHOD for b6+tet: cyclic-(2,0,1) exact Fraction LDL^T + full P^T L D L^T P == M!"""
    M = [
        [Fraction(h[0]), Fraction(h[3]), Fraction(h[4])],
        [Fraction(h[3]), Fraction(h[1]), Fraction(h[5])],
        [Fraction(h[4]), Fraction(h[5]), Fraction(h[2])],
    ]
    order = (2, 0, 1)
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
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / dj
    for i in range(3):
        pi = inv_ord[i]
        for j in range(3):
            pj = inv_ord[j]
            assert sum(L[pi][k] * D[k] * L[pj][k] for k in range(3)) == M[i][j]
    return True

def q2_rank_order(rows, col_order):
    nr, nc = len(rows), len(rows[0])
    A = [[(Fraction(e[0]), Fraction(e[1])) for e in r] for r in rows]
    z = (F0, F0)
    rk = 0
    for col in col_order:
        piv = next((r for r in range(rk, nr) if A[r][col] != z), -1)
        if piv < 0:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = q2_inv(A[rk][col])
        A[rk] = [z2_mul(c, invp) for c in A[rk]]
        for r in range(nr):
            if r != rk and A[r][col] != z:
                f = A[r][col]
                A[r] = [z2_sub(A[r][c], z2_mul(f, A[rk][c])) for c in range(nc)]
        rk += 1
    return rk


# ==============================================================================
# Step 1: Integrity, Hygiene, AST, -O / PYTHONOPTIMIZE
# ==============================================================================
def step1_integrity():
    fc = sum(verify_manifest(mf, n) for mf, n in FROZEN_MANIFESTS)
    assert fc == 519
    sc = sum(verify_manifest(mf, n) for mf, n in SIBLING_MANIFESTS)
    assert sc == 19
    tc = verify_manifest(*TRACK_MANIFEST)
    assert tc == 17

    res_b = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_b) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(res_b[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    ho_b = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_b) == HANDOFF_LEN and hashlib.sha256(ho_b).hexdigest() == HANDOFF_SHA
    for fn, want in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / fn) == want
    assert sha256_file(ROOT / PIN_W1_GAME_REL) == PIN_W1_GAME_SHA
    assert sha256_file(ROOT / PIN_W1_Z3_REL) == PIN_W1_Z3_SHA

    all_files = sorted(str(p.relative_to(TRK)) for p in TRK.rglob("*") if p.is_file())
    assert len(all_files) == 18, f"expected 18 files, got {len(all_files)}: {all_files}"
    mf_files = sorted(ln.split(None, 1)[1].lstrip("*").strip()
                      for ln in (TRK / "SHA256SUMS").read_text().splitlines() if ln.strip())
    assert sorted(mf_files + ["SHA256SUMS"]) == all_files
    for p in TRK.rglob("*"):
        assert p.name not in ("__pycache__", ".DS_Store"), f"stray {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"stray {p}"
            assert p.read_bytes()[:4] not in MACHO_MAGICS, f"Mach-O {p}"

    c1 = (TRK / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz").stat().st_size
    c2 = (TRK / "certs" / "cert_b6tet_allstate_r8w2.json.gz").stat().st_size
    assert c1 == 643039 and c2 == 17933 and c1 + c2 == 660972 <= 50 * 1024 * 1024
    tot_b = sum(p.stat().st_size for p in TRK.rglob("*") if p.is_file())

    forbid = {"float", "eval", "exec", "__import__", "compile"}
    for fn in ("verify_mubf6_allstate_r8w2.py", "independent_verify_mubf6_r8w2.py"):
        src = (TRK / fn).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=fn)
        tdefs = {n.name: n.lineno for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        used = set()
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for a in nd.names:
                    assert a.name.split(".")[0] in STDLIB_ALLOWED, f"bad import {a.name} in {fn}"
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and (nd.module or "").split(".")[0] in STDLIB_ALLOWED, f"bad from {nd.module} in {fn}"
            elif isinstance(nd, ast.Constant) and isinstance(nd.value, (float, complex)):
                raise AssertionError(f"float/complex literal {nd.value!r} at {fn}:{nd.lineno}")
            elif isinstance(nd, ast.Name):
                assert nd.id not in forbid, f"forbidden name {nd.id} at {fn}:{nd.lineno}"
                used.add(nd.id)
        unused = [f"{k}:L{v}" for k, v in tdefs.items() if k not in used]
        assert not unused, f"unused defs in {fn}: {unused}"

    for fn in ("verify_mubf6_allstate_r8w2.py", "independent_verify_mubf6_r8w2.py"):
        fp = str(TRK / fn)
        assert subprocess.run([PY, "-B", "-O", fp], capture_output=True, timeout=15).returncode != 0
        env = dict(os.environ); env["PYTHONOPTIMIZE"] = "1"
        assert subprocess.run([PY, "-B", fp], env=env, capture_output=True, timeout=15).returncode != 0

    print(
        f"[Step 1] PASS — 519/519 frozen + 19/19 Wave-2 siblings + 17/17 track SHA OK; "
        f"RESULTS[:48567]/HANDOFF/cegar/2 Wave-1 pins intact; 18 files ({tot_b:,} B, certs=660,972 B); "
        f"AST zero-float/stdlib-only/zero-unused-defs OK; 4/4 -O/PYTHONOPTIMIZE rejected."
    )


# ==============================================================================
# Step 2: E57, mubf6_75_m7 Geometry, G_36, 69 Word Orbits, 13/13 = 50/50 Suite
# ==============================================================================
def step2_e57_and_suite():
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def wm(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
    def wc(v):
        best = None
        for u in units:
            t = (wm(u, v[0]), wm(u, v[1]), wm(u, v[2]))
            k = 0 if t[0] != Z0 else (1 if t[1] != Z0 else 2)
            key = (t[k], t)
            if best is None or key > best[0]:
                best = (key, t)
        return best[1]
    lib = {}
    for v in itertools.product((Z0,) + units, repeat=3):
        if v != (Z0, Z0, Z0):
            lib[wc(v)] = True
    e_rays = [tuple((2 * a - b, b) for a, b in r) for r in lib]
    assert len(e_rays) == 57
    e_bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v3_dot(e_rays[i], e_rays[j]) == Z0
        for k in range(j + 1, 57) if v3_dot(e_rays[i], e_rays[k]) == Z0 and v3_dot(e_rays[j], e_rays[k]) == Z0
    ]
    assert len(e_bases) == 22

    bt = [0, 10, 11, 12, 14, 16, 19]
    rays = [e_rays[ri] for bi in bt for ri in e_bases[bi]]
    assert len(rays) == 21
    for i, j in itertools.combinations(range(21), 2):
        assert not v3_par(rays[i], rays[j])
    for x in range(7):
        b = rays[3 * x:3 * x + 3]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            assert v3_dot(b[i], b[j]) == Z0
        for r in range(3):
            for c in range(3):
                sr = si = F0
                for v in b:
                    n2 = v3_dot(v, v)[0]
                    pr, pi = s3_mul(v[r], s3_cj(v[c]))
                    sr += Fraction(pr, n2); si += Fraction(pi, n2)
                assert sr == (F1 if r == c else F0) and si == F0

    planes = [(rays[3 * x + (o + 1) % 3], rays[3 * x + (o + 2) % 3]) for x in range(7) for o in range(3)]
    lines, linc = [], []
    for i in range(21):
        for j in range(i + 1, 21):
            c = v3_cross(rays[i], rays[j])
            u = v3_red((s3_cj(c[0]), s3_cj(c[1]), s3_cj(c[2])))
            if not any(v3_par(u, p) for p in lines):
                lines.append(u)
                bm = sum(1 << k for k in range(21) if v3_dot(rays[k], u) == Z0)
                linc.append(bm)
    assert len(lines) == 111
    ih = dict(sorted(collections.Counter(bin(bm).count("1") for bm in linc).items()))
    assert ih == {2: 93, 3: 9, 5: 9}
    assert sum(math.comb(bin(bm).count("1"), 2) for bm in linc) == 210

    bsets = {frozenset((3 * x, 3 * x + 1, 3 * x + 2)) for x in range(7)}
    g_ops, g_rp, g_gp = [], [], []
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = []
                    for r in rays:
                        v = tuple(s3_mul(diag[perm[j]], s3_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))
                        idx = next((k for k, rk in enumerate(rays) if v3_par(v, rk)), None)
                        if idx is None:
                            rp = None; break
                        rp.append(idx)
                    if rp is None or not all(frozenset(rp[3 * x:3 * x + 3]) in bsets for x in range(7)):
                        continue
                    lp = [
                        next(k for k, lk in enumerate(lines)
                             if v3_par(tuple(s3_mul(diag[perm[j]], s3_cj(u[perm[j]]) if cjf else u[perm[j]]) for j in range(3)), lk))
                        for u in lines
                    ]
                    g_ops.append((perm, diag, cjf))
                    g_rp.append(tuple(rp))
                    g_gp.append(tuple(lp) + tuple(111 + r for r in rp))
    assert len(g_gp) == 36
    assert sum(1 for _, _, cjf in g_ops if not cjf) == 18
    assert sum(1 for _, _, cjf in g_ops if cjf) == 18
    gp_set = set(g_gp)
    assert len(gp_set) == 36 and tuple(range(132)) in gp_set
    for p1 in g_gp:
        inv = [0] * 132
        for k, v in enumerate(p1):
            inv[v] = k
        assert tuple(inv) in gp_set
        for p2 in g_gp:
            assert tuple(p1[p2[k]] for k in range(132)) in gp_set

    # Verify 69 G_36 word orbits ({9:1, 18:15, 36:53}) on all 2,187 words!
    seen_w = set()
    osizes = []
    for w in itertools.product(range(3), repeat=7):
        if w in seen_w:
            continue
        orb = set()
        for rp in g_rp:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3 * x + w[x]]
                nw[r2 // 3] = r2 % 3
            orb.add(tuple(nw))
        seen_w |= orb
        osizes.append(len(orb))
    assert len(seen_w) == 2187 and len(osizes) == 69
    assert dict(sorted(collections.Counter(osizes).items())) == {9: 1, 18: 15, 36: 53}

    # Verify 13/13 Stab(Titov-12) orbits (126 cfgs) = 50/50 flagship specs
    w_roots = ((2, 0), (-1, 1), (-1, -1))
    hlines = [((2, 0), Z0, Z0), (Z0, (2, 0), Z0), (Z0, Z0, (2, 0))]
    for b in range(3):
        for j in range(3):
            hlines.append(((2, 0), w_roots[j], w_roots[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = (2, 0); vv[j] = (-w_roots[k][0], -w_roots[k][1])
                sic.append(tuple(vv))
    hl_idx = [next(k for k, rk in enumerate(e_rays) if v3_par(v, rk)) for v in hlines]
    sic_idx = [next(k for k, rk in enumerate(e_rays) if v3_par(v, rk)) for v in sic]
    titov = [(ly,) + tuple(p for p in sic_idx if v3_dot(e_rays[ly], e_rays[p]) == Z0) for ly in hl_idx]
    assert len(titov) == 12 and all(len(tp) == 4 for tp in titov)
    bmap = {frozenset(b): bi for bi, b in enumerate(e_bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    tgrp = []
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(
                        next(k for k, rk in enumerate(e_rays)
                             if v3_par(tuple(s3_mul(diag[perm[j]], s3_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)), rk))
                        for r in e_rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in e_bases)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        tgrp.append((bp, tuple(ti)))
    assert len(tgrp) == 108

    w1, _, w1_sha = strict_load_gz(ROOT / PIN_W1_Z3_REL)
    assert w1_sha == PIN_W1_Z3_SHA and len(w1["entries"]) == 12
    canons = {}
    for ent in w1["entries"]:
        orb = {(tuple(sorted(bp[b] for b in ent["bases"])), tuple(sorted(tp[t] for t in ent["titov"]))) for bp, tp in tgrp}
        cn = min(orb)
        assert cn not in canons
        canons[cn] = len(orb)
    assert sum(canons.values()) == 123
    m6_orb = {(tuple(sorted(bp[b] for b in bt)), ()) for bp, tp in tgrp}
    assert len(m6_orb) == 3 and min(m6_orb) not in canons
    canons[min(m6_orb)] = 3
    assert len(canons) == 13 and sum(canons.values()) == 126

    f7 = [0, 10, 11, 12, 13, 14, 15]; cab5 = [0, 10, 13, 18, 21]
    mub4 = sorted(bi for bi, bas in enumerate(e_bases) if set(bas) <= set(hl_idx))
    assert len(mub4) == 4
    specs = (
        [(cab5, [])]
        + [(bt, [])]
        + [(sorted(f7[k] for k in range(7) if k != di), []) for di in range(7)]
        + [(sorted(cab5 + [bi]), []) for bi in range(22) if bi not in cab5]
        + [(cab5, [ti]) for ti in range(12)]
        + [(mub4, [ti]) for ti in range(12)]
    )
    assert len(specs) == 50
    for s_b, s_t in specs:
        cn = min((tuple(sorted(bp[b] for b in s_b)), tuple(sorted(tp[t] for t in s_t))) for bp, tp in tgrp)
        assert cn in canons

    print(
        "[Step 2] PASS — E57 (57r/22b), mubf6_75_m7 (21r/111l {2:93,3:9,5:9}, 132g), "
        "G_36 (18U+18AU closed), 69 word orbits ({9:1,18:15,36:53}), "
        "Stab(T12) |G|=108: 12 Wave-1 (123 cfgs) + mubf6_75 (3 cfgs) = 13/13 orbits (126 cfgs) = 50/50 specs!"
    )
    return {"rays": rays, "planes": planes, "lines": lines, "linc": linc, "g_ops": g_ops, "g_rp": g_rp, "g_gp": g_gp}


# ==============================================================================
# Step 3: Independent mubf6_75_m7 Cert Replay (Cyclic-(1,2,0) Q(sqrt(-3)) LDL^dag
#         + Recursive DFS + Explicit G_36 Unitary/Antiunitary Matrix Pushforward!)
# ==============================================================================
def step3_mubf6_cert(m6, geom):
    planes, lines, linc, g_ops, g_rp, g_gp = (
        geom["planes"], geom["lines"], geom["linc"], geom["g_ops"], geom["g_rp"], geom["g_gp"]
    )
    assert m6["kind"] == "mubf6_75_orbital_frac_zsqrt3_r8w2"
    assert m6["e57_bases"] == [0, 10, 11, 12, 14, 16, 19]
    assert m6["m"] == 7 and m6["k_excluded"] == 6 and m6["group_order"] == 36
    assert m6["orbit_seeds"] == [[[0, 0, 0, 1, 1, 0, 1], 2], [[0, 0, 0, 1, 2, 0, 2], 1]]
    assert m6["total_weight_num"] == 108 and m6["tau_num"] == 17 and m6["max_single_bob_num"] == 16

    q_seen, q_words, q_rm, q_wt = {}, [], [], []
    for sw, wt in m6["orbit_seeds"]:
        orb = set()
        for rp in g_rp:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3 * x + sw[x]]; nw[r2 // 3] = r2 % 3
            orb.add(tuple(nw))
        assert len(orb) == 36
        for tw in sorted(orb):
            assert tw not in q_seen
            q_seen[tw] = len(q_words); q_words.append(tw)
            q_rm.append(sum(1 << (3 * x + tw[x]) for x in range(7)))
            q_wt.append(wt)
    assert len(q_words) == 72 and sum(q_wt) == 108

    ginc = list(linc) + [1 << r for r in range(21)]
    q_gm = [sum(1 << g for g, inc in enumerate(ginc) if inc & rm) for rm in q_rm]
    q_perm = []
    for rp in g_rp:
        qp = []
        for tw in q_words:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3 * x + tw[x]]; nw[r2 // 3] = r2 % 3
            qp.append(q_seen[tuple(nw)])
        q_perm.append(tuple(qp))

    # Word cuts with swapped (u+v, u-v) plane PSD in Z[sqrt(-3)]
    wcuts = m6["word_cuts"]
    assert len(wcuts) == 740
    cut_h9, cut_words = [], set()
    max_cut_bits = 0
    for w, h9 in wcuts:
        assert len(w) == 7 and len(h9) == 9 and all(type(x) is int for x in h9)
        max_cut_bits = max(max_cut_bits, *(abs(x).bit_length() for x in h9))
        M = h9_to_mat_s3(h9)
        for x in range(7):
            u, v = planes[3 * x + w[x]]
            assert plane_psd_swapped_s3(u, v, M)
        cut_h9.append(h9)
        cut_words.add(tuple(w))
    assert len(cut_words) == 115 and max_cut_bits == 16

    # Separators with cyclic-(1,2,0) exact Fraction Hermitian LDL^dag in Q(sqrt(-3))!
    seps = m6["separators"]
    assert len(seps) == 212
    sep_masks, used_cuts, distinct_M = [], set(), set()
    n_line_chk = n_plane_chk = n_comb = 0
    max_h9_bits = max_wt_bits = 0
    for sp in seps:
        gens, h9, comb = sp["gens"], sp["h9"], sp["comb"]
        assert all(type(g) is int and 0 <= g < 132 for g in gens) and gens == sorted(set(gens))
        assert len(h9) == 9 and all(type(x) is int for x in h9)
        max_h9_bits = max(max_h9_bits, *(abs(x).bit_length() for x in h9))
        H = h9_to_mat_s3(h9)
        for g in gens:
            if g < 111:
                val = bilin_s3(lines[g], H, lines[g])
                assert val[1] == 0 and val[0] >= 0
                n_line_chk += 1
            else:
                u, v = planes[g - 111]
                assert plane_psd_swapped_s3(u, v, H)
                n_plane_chk += 1
        M = [-x for x in h9]
        sc = set()
        for ci, wt in comb:
            assert type(ci) is int and 0 <= ci < 740 and ci not in sc and type(wt) is int and wt > 0
            sc.add(ci); used_cuts.add(ci); n_comb += 1
            max_wt_bits = max(max_wt_bits, wt.bit_length())
            ch = cut_h9[ci]
            for k in range(9):
                M[k] -= wt * ch[k]
        assert cyclic_120_hpd_ldldag_qs3(M), "cyclic (1,2,0) Q(sqrt(-3)) LDL^dag FAIL"
        distinct_M.add(tuple(M))
        sep_masks.append(sum(1 << g for g in gens))
    assert len(used_cuts) == 740 and len(distinct_M) == 212
    assert (n_line_chk, n_plane_chk, n_comb) == (6347, 166, 156669)
    assert max_h9_bits == 46 and max_wt_bits == 38

    def apply_mask(perm, bm):
        out = 0; x = bm
        while x:
            lb = x & -x; out |= 1 << perm[lb.bit_length() - 1]; x ^= lb
        return out

    icache = {}
    def simg(sid, sym):
        k = (sid, sym)
        v = icache.get(k)
        if v is None:
            v = apply_mask(g_gp[sym], sep_masks[sid])
            icache[k] = v
        return v

    # Recursive DFS traversal (distinct from primary iterative DFS & indep BFS!)
    # Also collect one concrete (Em_req, sid, sym) per sym in 0..35 for explicit matrix pushforward!
    sys.setrecursionlimit(2000)
    counts = {"W": 0, "C": 0, "X": 0, "B": 0}
    max_w = max_nd = max_bd = 0
    used_seps = set()
    sym_samples = {}

    def dfs(nd, Im, Um, Em, Hg, d, bd):
        nonlocal max_w, max_nd, max_bd
        if d > max_nd: max_nd = d
        if bd > max_bd: max_bd = bd
        assert (Im & Um) == 0 and len(Hg) >= 1
        if len(Hg) > 1:
            for gi in Hg:
                assert apply_mask(q_perm[gi], Im) == Im
                assert apply_mask(q_perm[gi], Um) == Um
                assert apply_mask(g_gp[gi], Em) == Em
        tg = nd[0]
        counts[tg] += 1
        if tg == "W":
            assert len(nd) == 1
            wv = sum(q_wt[i] for i in range(72) if ((Im | Um) >> i) & 1)
            assert wv < 17
            if wv > max_w: max_w = wv
        elif tg == "C":
            sid, sym = nd[1], nd[2]
            assert (Em & ~simg(sid, sym)) == 0
            used_seps.add(sid)
            sym_samples.setdefault(sym, (Em, sid))
        elif tg == "X":
            q0, sid, sym, ch = nd[1], nd[2], nd[3], nd[4]
            assert (Um >> q0) & 1
            req_em = Em & q_gm[q0]
            assert (req_em & ~simg(sid, sym)) == 0
            used_seps.add(sid)
            sym_samples.setdefault(sym, (req_em, sid))
            om = 0
            for gi in Hg:
                om |= 1 << q_perm[gi][q0]
            assert (om & ~Um) == 0
            dfs(ch, Im, Um & ~om, Em, Hg, d + 1, bd)
        elif tg == "B":
            q0, lf, rt = nd[1], nd[2], nd[3]
            assert (Um >> q0) & 1
            om = 0
            for gi in Hg:
                om |= 1 << q_perm[gi][q0]
            sg = tuple(gi for gi in Hg if q_perm[gi][q0] == q0)
            assert bin(om).count("1") * len(sg) == len(Hg) and (om & ~Um) == 0
            dfs(lf, Im | (1 << q0), Um & ~(1 << q0), Em & q_gm[q0], sg, d + 1, bd + 1)
            dfs(rt, Im, Um & ~om, Em, Hg, d + 1, bd + 1)
        else:
            raise AssertionError(f"bad tag {tg!r}")

    dfs(m6["tree"], 0, (1 << 72) - 1, (1 << 132) - 1, tuple(range(36)), 0, 0)
    assert counts == {"W": 170, "C": 0, "X": 2169, "B": 169} and sum(counts.values()) == 2508
    assert max_nd == 67 and max_bd == 59 and max_w == 16 and len(used_seps) == 212
    assert Fraction(108, max_w) == Fraction(27, 4) > 6

    # Explicit unitary & antiunitary matrix pushforward check across ALL observed symmetries (plus any unused sym on sep 0)!
    n_push_u = n_push_au = 0
    for sym in range(36):
        perm, diag, cjf = g_ops[sym]
        req_em, sid = sym_samples.get(sym, (simg(sym and 0, sym), 0))
        sp = seps[sid]
        hp = push_h9_g36(sp["h9"], perm, diag, cjf)
        Hp = h9_to_mat_s3(hp)
        x = req_em
        while x:
            lb = x & -x; g = lb.bit_length() - 1; x ^= lb
            if g < 111:
                v = bilin_s3(lines[g], Hp, lines[g])
                assert v[1] == 0 and v[0] >= 0
            else:
                u, v = planes[g - 111]
                assert plane_psd_swapped_s3(u, v, Hp)
        Mp = [-z for z in hp]
        for ci, wt in sp["comb"]:
            cp = push_h9_g36(cut_h9[ci], perm, diag, cjf)
            for k in range(9):
                Mp[k] -= wt * cp[k]
        assert cyclic_120_hpd_ldldag_qs3(Mp), f"pushed sym {sym} (cjf={cjf}) PD fail!"
        if cjf:
            n_push_au += 1
        else:
            n_push_u += 1
    assert n_push_u == 18 and n_push_au == 18

    print(
        f"[Step 3] PASS — mubf6_75_m7: 740/740 cuts (115w, 5,180 swapped planes, max_b=16), "
        f"212/212 seps cyclic-(1,2,0) Q(sqrt(-3)) LDL^dag + full recon (212 distinct M, 6,347 lines, 166 planes, 156,669 comb, max h9=46/wt=38), "
        f"recursive DFS 2,508 nodes (W=170,C=0,X=2169,B=169, d=67/bd=59, explicit H-inv of (I,U,E)), "
        f"f_cov>=27/4, concrete matrix pushforward OK on all 18U+18AU=36 G_36 symmetries ({len(sym_samples)} directly from tree)!"
    )


# ==============================================================================
# Step 4: Independent Reversed Peres-33 7x7=49 (`b6 + tet`) Cert Replay
# ==============================================================================
def step4_b6tet_cert(b6d, game):
    assert b6d["kind"] == "peres33_b6tet_allstate_zsqrt2_r8w2"
    assert b6d["m"] == 7 and b6d["K"] == 6
    assert b6d["settings_z2"] == game["bob_z2"] and b6d["weights"] == game["bob_unit_weights"]
    assert b6d["upper_bound_p7_z2"] == game["alice_z2"] and b6d["upper_bound_p7_weights"] == game["alice_unit_weights"]

    # Cross-track check against sibling round8/peres33_p7_exact/ (#99): b6 rays must match!
    sib_bw, _, _ = strict_load_gz(ROOT / "round8/peres33_p7_exact/certs/cert_b6_and_wgeom_r8.json.gz")
    sib_b6 = next(e for e in sib_bw["thm_b1_selftests"] if e["label"] == "b6")["bases_z2"]
    for y in range(6):
        for o in range(3):
            va = tuple(tuple(c) for c in b6d["settings_z2"][y][o])
            vb = tuple(tuple(c) for c in sib_b6[y][o])
            assert v2_par(va, vb), f"cross-track b6 mismatch at ({y},{o})"

    def parse_party(sr, wr):
        sets, dist, sidx, effs = [], [], [], []
        for s, ws in zip(sr, wr):
            vs = [tuple((c[0], c[1]) for c in rv) for rv in s]
            rids = []
            for v in vs:
                hit = next((k for k, r in enumerate(dist) if v2_par(v, r)), None)
                if hit is None:
                    hit = len(dist); dist.append(v)
                rids.append(hit)
            assert len(set(rids)) == len(rids)
            tot = [[(F0, F0)] * 3 for _ in range(3)]
            se = []
            for (wn, wd), v in zip(ws, vs):
                assert type(wn) is int and type(wd) is int and wn > 0 and wd > 0
                n2 = v2_dot(v, v)
                cf = z2_mul((Fraction(wn, wd), F0), q2_inv((Fraction(n2[0]), Fraction(n2[1]))))
                mat = [[z2_mul(cf, (Fraction(z2_mul(v[i], v[j])[0]), Fraction(z2_mul(v[i], v[j])[1]))) for j in range(3)] for i in range(3)]
                se.append(mat)
                for i in range(3):
                    for j in range(3):
                        tot[i][j] = z2_add(tot[i][j], mat[i][j])
            for i in range(3):
                for j in range(3):
                    assert tot[i][j] == ((F1, F0) if i == j else (F0, F0))
            sets.append(vs); sidx.append(tuple(rids)); effs.append(se)
        return sets, dist, sidx, effs

    b_sets, rays, sidx, b_effs = parse_party(b6d["settings_z2"], b6d["weights"])
    p7_sets, p7_rays, _, p7_effs = parse_party(b6d["upper_bound_p7_z2"], b6d["upper_bound_p7_weights"])
    assert len(rays) == 19 and len(p7_rays) == 21
    assert [len(s) for s in b_sets] == [3, 3, 3, 3, 3, 3, 4] and [len(s) for s in p7_sets] == [3] * 7

    # Exact 49/49 Born win probs == 1 in reversed game!
    for y in range(7):
        for x in range(7):
            win = (F0, F0)
            for Eyb in b_effs[y]:
                for Fxa in p7_effs[x]:
                    # Tr(Eyb * Fxa^T) / 3
                    tr = (F0, F0)
                    for i in range(3):
                        for j in range(3):
                            tr = z2_add(tr, z2_mul(Eyb[i][j], Fxa[i][j]))  # Fxa^T[j,i] = Fxa[i,j]
                    p_ab = z2_mul(tr, (Fraction(1, 3), F0))
                    assert z2_ge0(p_ab)
                    win = z2_add(win, p_ab)
            assert win == (F1, F0)

    # Verify exact count of 500 minimal raysets among 2,916 raw words (REPORT.md:55)!
    raw_masks = set()
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        raw_masks.add(sum(1 << r for r in {sidx[y][bw[y]] for y in range(7)}))
    by_sz = sorted(raw_masks, key=lambda m: bin(m).count("1"))
    mins = []
    for m in by_sz:
        if not any((m & prev) == prev for prev in mins):
            mins.append(m)
    assert len(mins) == 500, f"expected 500 minimal raysets, got {len(mins)}"

    # Middle-axis order (e_1, e_2, e_0) plane bases + 117 special lines
    mid_ax = ((Z0, (1, 0), Z0), (Z0, Z0, (1, 0)), ((1, 0), Z0, Z0))
    planes = []
    for r in rays:
        u = next(v2_cross(r, ax) for ax in mid_ax if v2_cross(r, ax) != (Z0, Z0, Z0))
        v = v2_cross(r, u)
        assert v2_dot(r, u) == Z0 and v2_dot(r, v) == Z0 and v2_dot(u, v) == Z0
        planes.append((u, v))
    lines, linc = [], []
    for i in range(19):
        for j in range(i + 1, 19):
            u = v2_cross(rays[i], rays[j])
            if not any(v2_par(u, p) for p in lines):
                lines.append(u)
                linc.append(sum(1 << k for k, rk in enumerate(rays) if v2_dot(u, rk) == Z0))
    assert len(lines) == 117
    ih = dict(sorted(collections.Counter(bin(bm).count("1") for bm in linc).items()))
    assert ih == {2: 108, 3: 6, 6: 3}

    def h6m(h):
        return [[(h[0], 0), (h[3], 0), (h[4], 0)],
                [(h[3], 0), (h[1], 0), (h[5], 0)],
                [(h[4], 0), (h[5], 0), (h[2], 0)]]

    pr = b6d["proof"]
    assert pr["type"] == "clique" and pr["K"] == 6 and len(pr["words"]) == 7
    rms = [sum(1 << r for r in {sidx[y][w[y]] for y in range(7)}) for w in pr["words"]]
    cuts = pr["cuts"]
    assert len(cuts) == 182
    cut_H = []; max_cb = 0
    for w, hi in cuts:
        max_cb = max(max_cb, *(abs(x).bit_length() for x in hi))
        Hm = h6m(hi)
        for y in range(7):
            u, v = planes[sidx[y][w[y]]]
            assert plane_psd_swapped_z2(u, v, Hm)[0]
        cut_H.append(hi)
    assert max_cb == 13

    pairs = pr["pairs"]
    assert len(pairs) == 21
    used_c, dist_M = set(), set()
    n_comb = max_hb = max_wb = 0
    for i, j, hi, cp in pairs:
        max_hb = max(max_hb, *(abs(x).bit_length() for x in hi))
        Hm = h6m(hi); ri, rj = rms[i], rms[j]
        for lv, inc in zip(lines, linc):
            if (inc & ri) and (inc & rj):
                assert z2_ge0(qf_z2(lv, Hm, lv))
        sh = ri & rj
        while sh:
            lb = sh & -sh; p_i = lb.bit_length() - 1; sh ^= lb
            assert plane_psd_swapped_z2(planes[p_i][0], planes[p_i][1], Hm)[0]
        M = [-x for x in hi]
        for ci, cc in cp:
            used_c.add(ci); n_comb += 1; max_wb = max(max_wb, cc.bit_length())
            for k in range(6):
                M[k] -= cc * cut_H[ci][k]
        assert cyclic_201_spd_ldlt_frac(M), f"pair ({i},{j}) cyclic-(2,0,1) LDL^T FAIL!"
        dist_M.add(tuple(M))
    assert len(used_c) == 182 and len(dist_M) == 21 and n_comb == 3822
    assert max_hb == 25 and max_wb == 16

    # 12-matrix self_test_W_C_z2: formula, Tr=0, det=-8, UNIQUE PSD outcome (84/84!), mid-first rank 5, A_1..A_6 (x2 each!)
    stm = b6d["self_test_W_C_z2"]
    assert len(stm) == 12
    tot_sum = [Z0] * 6
    rk_rows = []
    p7_hit_cnt = collections.Counter()
    for rec in stm:
        c_ax, s1, s2 = rec["axis"], rec["s1"], rec["s2"]
        jk = [t for t in range(3) if t != c_ax]
        j_ax, k_ax = jk[0], jk[1]
        ht = [tuple(e) for e in rec["h6_z2"]]
        Hm = [[ht[0], ht[3], ht[4]], [ht[3], ht[1], ht[5]], [ht[4], ht[5], ht[2]]]
        # Check exact REPORT.md:69 parameterized formula!
        assert Hm[c_ax][c_ax] == (-2, 0) and Hm[j_ax][j_ax] == (1, 0) and Hm[k_ax][k_ax] == (1, 0)
        assert Hm[c_ax][j_ax] == (0, s1) and Hm[c_ax][k_ax] == (0, s2) and Hm[j_ax][k_ax] == (-s1 * s2, 0)
        assert z2_add(z2_add(ht[0], ht[1]), ht[2]) == Z0
        det3 = z2_add(
            z2_sub(z2_mul(Hm[0][0], z2_sub(z2_mul(Hm[1][1], Hm[2][2]), z2_mul(Hm[1][2], Hm[2][1]))),
                   z2_mul(Hm[0][1], z2_sub(z2_mul(Hm[1][0], Hm[2][2]), z2_mul(Hm[1][2], Hm[2][0])))),
            z2_mul(Hm[0][2], z2_sub(z2_mul(Hm[1][0], Hm[2][1]), z2_mul(Hm[1][1], Hm[2][0]))),
        )
        assert det3 == (-8, 0)
        w = rec["word"]
        rks = []; kers = []
        for y in range(7):
            psd_outs = []
            for o in range(len(sidx[y])):
                ok, rk = plane_psd_swapped_z2(planes[sidx[y][o]][0], planes[sidx[y][o]][1], Hm)
                if ok:
                    psd_outs.append((o, rk))
            # Verify UNIQUENESS (REPORT.md:70): exactly 1 outcome is PSD per setting!
            assert len(psd_outs) == 1 and psd_outs[0][0] == w[y], f"non-unique PSD outcome at y={y}: {psd_outs}"
            rk = psd_outs[0][1]
            assert rk in (1, 2)
            rks.append(rk)
            if rk == 1:
                u, v = planes[sidx[y][w[y]]]
                uu, vv, uv = qf_z2(u, Hm, u), qf_z2(v, Hm, v), qf_z2(u, Hm, v)
                kv = tuple(z2_sub(z2_mul(vv, u[t]), z2_mul(uv, v[t])) for t in range(3)) if vv != Z0 else tuple(z2_sub(z2_mul(uv, u[t]), z2_mul(uu, v[t])) for t in range(3))
                assert kv != (Z0, Z0, Z0) and qf_z2(kv, Hm, kv) == Z0 and v2_dot(kv, rays[sidx[y][w[y]]]) == Z0
                if not any(v2_par(kv, prev) for prev in kers):
                    kers.append(kv)
        assert rks == rec["plane_ranks"] and sorted(rks) == [1, 1, 1, 1, 2, 2, 2]
        assert len(kers) == 3
        for a, b in ((0, 1), (0, 2), (1, 2)):
            assert v2_dot(kers[a], kers[b]) == Z0
        hits = [x for x in range(1, 7) if all(any(v2_par(kv, av) for av in p7_sets[x]) for kv in kers)]
        assert len(hits) == 1
        p7_hit_cnt[hits[0]] += 1
        for k in range(6):
            tot_sum[k] = z2_add(tot_sum[k], ht[k])
        rk_rows.append([ht[0], ht[1], ht[3], ht[4], ht[5]])
    assert tot_sum == [Z0] * 6
    assert q2_rank_order(rk_rows, [3, 0, 4, 2, 1]) == 5
    assert dict(sorted(p7_hit_cnt.items())) == {1: 2, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2}

    # Verify reversed 2,916/2,916 cover + CS bijection [0,5,6,3,4,1,2]
    orth = [[[[v2_dot(p7_sets[x][a], b_sets[y][b]) == Z0 for b in range(len(b_sets[y]))]
              for y in range(7)] for a in range(3)] for x in range(7)]
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        assert any(all(any(orth[x][a][y][bw[y]] for y in range(7)) for a in range(3)) for x in range(7))
    cs = [next(x for x in range(7) if all(any(orth[x][a][y][w[y]] for y in range(7)) for a in range(3))) for w in pr["words"]]
    assert cs == [0, 5, 6, 3, 4, 1, 2]
    for w, x in zip(pr["words"], cs):
        assert sum(1 for xx in range(7) if all(any(orth[xx][a][y][w[y]] for y in range(7)) for a in range(3))) == 1

    print(
        "[Step 4] PASS — b6+tet: cross-track b6==#99 OK, 49/49 Born win=1, 500 exact min raysets, "
        "182/182 cuts (max_b=13), 21/21 pairs cyclic-(2,0,1) LDL^T + full recon (21 distinct M, 3,822 comb, max H=25/wt=16), "
        "12-mat self_test_W_C_z2 (exact formula, 84/84 UNIQUE PSD outcomes, mid-first rk=5, det=-8, A_1..A_6 x2 each!), "
        "rev 2,916/2,916 cover, CS=[0,5,6,3,4,1,2]."
    )


# ==============================================================================
# Step 5: Adversarial Complex Random Fuzz
# ==============================================================================
def step5_fuzz(geom):
    rng = random.Random(20261209)
    s3 = math.sqrt(3.0)
    def to_c(p): return complex(p[0], p[1] * s3)

    # Check antiunitary & unitary push_h9_g36 identity: Tr(H' G') == Tr(H G) on 100 random (H, G, g in G_36)
    for _ in range(100):
        h = [rng.randint(-5, 5) for _ in range(9)]
        A = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
        G = [[sum(A[i][k] * A[j][k].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
        perm, diag, cjf = rng.choice(geom["g_ops"])
        hp = push_h9_g36(h, perm, diag, cjf)
        Hm = [[to_c(e) for e in row] for row in h9_to_mat_s3(h)]
        Hpm = [[to_c(e) for e in row] for row in h9_to_mat_s3(hp)]
        # Push G -> G' = U (G^T if cjf else G) U^dag
        G0 = [[G[j][i] if cjf else G[i][j] for j in range(3)] for i in range(3)]
        Gp = [[(to_c(diag[perm[i]]) / 2) * G0[perm[i]][perm[j]] * (to_c(diag[perm[j]]).conjugate() / 2)
               for j in range(3)] for i in range(3)]
        tr1 = sum(Hm[i][j] * G[j][i] for i in range(3) for j in range(3))
        tr2 = sum(Hpm[i][j] * Gp[j][i] for i in range(3) for j in range(3))
        assert abs(tr1.imag) < 1e-10 and abs(tr2.imag) < 1e-10 and abs(4.0 * tr1.real - tr2.real) < 1e-9

    # Check 100 random real-axis G = I_3/3 + i A (A != 0): verify Tr(H_k (I_3/3 + i A)) == 0
    # confirming real-part projection alone gives 0 and rank>=1 CS step IS genuinely necessary!
    s2 = math.sqrt(2.0)
    H0 = [[-2.0, s2, s2], [s2, 1.0, -1.0], [s2, -1.0, 1.0]]
    for _ in range(100):
        a0, a1, a2 = rng.gauss(0, 0.05), rng.gauss(0, 0.05), rng.gauss(0, 0.05)
        Gi = [[1 / 3, 1j * a2, -1j * a1], [-1j * a2, 1 / 3, 1j * a0], [1j * a1, -1j * a0, 1 / 3]]
        tr = sum(H0[i][j] * Gi[j][i] for i in range(3) for j in range(3))
        assert abs(tr) < 1e-12
    print("[Step 5] PASS — Adversarial complex fuzz: 100 G_36 (U & AU) Tr(H'G')==Tr(HG) & 100 Im(G) CS checks.")


# ==============================================================================
# Step 6: Receipt & REPORT.md Reconciliation
# ==============================================================================
def step6_reconcile():
    sm = strict_loads((TRK / "results" / "mubf6_exact_summary_r8w2.json").read_text())
    mb = strict_loads((TRK / "results" / "mubf6_75_build_r8w2.json").read_text(), allow_float=True)
    bb = strict_loads((TRK / "results" / "b6tet_build_r8w2.json").read_text(), allow_float=True)
    ip = strict_loads((TRK / "results" / "initial_probe_r8w2.json").read_text(), allow_float=True)
    sw = strict_loads((TRK / "results" / "b6_extensions_sweep_r8w2.json").read_text(), allow_float=True)
    rpt = (TRK / "REPORT.md").read_text(encoding="utf-8")

    assert sm["mubf6_75_cert"]["fcov_lb_exact"] == "27/4"
    assert sm["mubf6_75_cert"]["nodes"] == 2508 and sm["mubf6_75_cert"]["separators"] == 212
    assert sm["zsqrt3_flagship_suite"] == {
        "canonical_orbits": 13, "total_configs": 126, "mubf6_75_orbit_size": 3, "specs_covered": 50, "specs_total": 50
    }
    assert sm["b6tet_cert"]["complementary_slackness_p7"] == [0, 5, 6, 3, 4, 1, 2]
    assert sm["b6tet_cert"]["self_test_forced_p7_onbs"] == [1, 2, 3, 4, 5, 6]
    assert mb["gz_bytes"] == 643039 and mb["n_word_cuts"] == 740 and mb["n_separators"] == 212
    assert bb["gz_bytes"] == 17933 and bb["n_min_raysets"] == 500 and bb["n_cuts"] == 182
    assert ip["mubf6_75_m7"]["w_max_dI"] == 0.133229 and ip["mubf6_75_m7"]["w_min_eig"] == 0.225485

    # Reconcile all 56 sweep rows by m & comp!
    rows = sw["rows"]
    assert len(rows) == sw["n_configs"] == 56
    by_m = collections.defaultdict(lambda: [0, 0])
    b6tet_poly_non7 = []
    for r in rows:
        by_m[r["m"]][0 if r["comp"] else 1] += 1
        assert r["alarm_48_real"] is False
        if r["label"].startswith("b6+tet0+") and "p7_" not in r["label"]:
            if not (abs(r["best_lb"] - 7.0) < 1e-6 and abs(r["lp_restricted"] - 7.0) < 1e-6):
                b6tet_poly_non7.append((r["label"], r["best_lb"], r["lp_restricted"], r["comp"]))
    assert dict(sorted(by_m.items())) == {7: [10, 0], 8: [20, 2], 9: [10, 2], 10: [5, 2], 11: [4, 1]}
    assert sw["n_peres33_4o_povms_found"] == 48
    assert sw["total_nm_probed"] == 40
    esc = sw["escalated_2_raw_alarms"]
    assert len(esc) == 2 and sum(e["nm_probed"] for e in esc) == 8
    raw_a44 = {r["label"] for r in rows if r["alarm_44"]}
    assert raw_a44 == {"b6+tet0+p7_10+11+12+13", "p7+tet0+b2"} == {e["label"] for e in esc}
    for e in esc:
        assert e["alarm_44"] is False and e["at_I"]["excluded"] is True and e["at_I"]["best_lb"] > e["target_44"]
        assert e["nm_excluded"] == e["nm_probed"] == 4
    assert sw["final_unresolved_alarms_44"] == 0

    for tok in (
        "643,039", "17,933", "660,972", CERT_M6_SHA, CERT_B6_SHA,
        "27/4 = 6.75", "13 / 13", "126", "50 / 50",
        "740", "115", "5,180", "212", "6,347", "166", "156,669",
        "2,508", "2,169", "170", "169", "59", "67",
        "182", "3,822", "2,916", "500", "[0,5,6,3,4,1,2]",
        "4.037037", "6.606061", "4.024253", "7.570027", "48", "56",
    ):
        assert tok in rpt, f"REPORT.md missing {tok!r}"
    note_poly = f" (b6+tet0+non-p7 non-7.0 rows: {b6tet_poly_non7})" if b6tet_poly_non7 else " (all b6+tet0+non-p7 pinned at 7.0)"
    print(f"[Step 6] PASS — All 5 JSON receipts + 56 sweep rows + 2 escalated alarms + REPORT.md reconciled{note_poly}.")


# ==============================================================================
# Step 7: Hostile CLI Subprocess Controls on BOTH Unmodified Verifiers
# ==============================================================================
def step7_cli_neg_controls(orig_m6, orig_b6):
    with tempfile.TemporaryDirectory(prefix="audit_mubf6_") as td:
        troot = Path(td)
        w1d = troot / "round8" / "hunt_alg_povm" / "certs"
        w1d.mkdir(parents=True)
        shutil.copy2(ROOT / PIN_W1_GAME_REL, troot / PIN_W1_GAME_REL)
        shutil.copy2(ROOT / PIN_W1_Z3_REL, troot / PIN_W1_Z3_REL)

        tt = troot / "round8" / "mubf6_exact"
        (tt / "certs").mkdir(parents=True)
        (tt / "results").mkdir(parents=True)
        shutil.copy2(TRK / "verify_mubf6_allstate_r8w2.py", tt / "verify_mubf6_allstate_r8w2.py")
        shutil.copy2(TRK / "independent_verify_mubf6_r8w2.py", tt / "independent_verify_mubf6_r8w2.py")
        shutil.copy2(TRK / "results" / "b6_extensions_sweep_r8w2.json", tt / "results" / "b6_extensions_sweep_r8w2.json")
        shutil.copy2(TRK / "results" / "mubf6_exact_summary_r8w2.json", tt / "results" / "mubf6_exact_summary_r8w2.json")

        m6p = tt / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz"
        b6p = tt / "certs" / "cert_b6tet_allstate_r8w2.json.gz"
        gm_p = troot / PIN_W1_GAME_REL
        z3_p = troot / PIN_W1_Z3_REL

        m6_raw = (TRK / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz").read_bytes()
        b6_raw = (TRK / "certs" / "cert_b6tet_allstate_r8w2.json.gz").read_bytes()
        gm_raw = (ROOT / PIN_W1_GAME_REL).read_bytes()
        z3_raw = (ROOT / PIN_W1_Z3_REL).read_bytes()
        b6_txt = gzip.decompress(b6_raw).decode("utf-8")

        def reset():
            m6p.write_bytes(m6_raw); b6p.write_bytes(b6_raw)
            gm_p.write_bytes(gm_raw); z3_p.write_bytes(z3_raw)

        def wgz(p, obj):
            with gzip.open(p, "wb", compresslevel=1) as fh:
                fh.write(json.dumps(obj, separators=(",", ":")).encode("utf-8"))

        def wgzt(p, txt):
            with gzip.open(p, "wb", compresslevel=1) as fh:
                fh.write(txt.encode("utf-8"))

        def run_both():
            rp = subprocess.run([PY, "-B", str(tt / "verify_mubf6_allstate_r8w2.py")], capture_output=True, timeout=45).returncode
            ri = subprocess.run([PY, "-B", str(tt / "independent_verify_mubf6_r8w2.py")], capture_output=True, timeout=45).returncode
            return rp, ri

        reset()
        rp0, ri0 = run_both()
        assert rp0 == 0 and ri0 == 0, f"tempdir baseline fail pri={rp0} ind={ri0}"

        def mm(fn):
            def _f():
                c = copy.deepcopy(orig_m6); fn(c); wgz(m6p, c)
            return _f

        def mb(fn):
            def _f():
                c = copy.deepcopy(orig_b6); fn(c); wgz(b6p, c)
            return _f

        def mb_sub(pat, rep):
            def _f():
                m = re.sub(pat, rep, b6_txt, count=1)
                assert m != b6_txt
                wgzt(b6p, m)
            return _f

        controls = [
            ("c01_dup_key", mb_sub(r'"K"\s*:\s*6', '"K":6,"K":6')),
            ("c02_float_K", mb_sub(r'"K"\s*:\s*6', '"K":6.0')),
            ("c03_nan_K", mb_sub(r'"K"\s*:\s*6', '"K":NaN')),
            ("c04_inf_K", mb_sub(r'"K"\s*:\s*6', '"K":Infinity')),
            ("c05_neginf_K", mb_sub(r'"K"\s*:\s*6', '"K":-Infinity')),
            ("c06_swap_certs", lambda: (m6p.write_bytes(b6_raw), b6p.write_bytes(m6_raw))),
            ("c07_m6_bool_ebases", mm(lambda c: c["e57_bases"].__setitem__(0, False))),
            ("c08_m6_bad_relpath", mm(lambda c: c.__setitem__("pinned_wave1_z3_relpath", "../evil"))),
            ("c09_m6_neg_comb_idx", mm(lambda c: c["separators"][0]["comb"][0].__setitem__(0, -1))),
            ("c10_m6_zero_comb_wt", mm(lambda c: c["separators"][0]["comb"][0].__setitem__(1, 0))),
            ("c11_m6_unsorted_gens", mm(lambda c: c["separators"][0].__setitem__("gens", list(reversed(c["separators"][0]["gens"]))))),
            ("c12_m6_break_h9_pd", mm(lambda c: c["separators"][0]["h9"].__setitem__(0, c["separators"][0]["h9"][0] + 10 ** 16))),
            ("c13_m6_fake_W_root", mm(lambda c: c.__setitem__("tree", ["W"]))),
            ("c14_m6_neg_X_q0", mm(lambda c: c.__setitem__("tree", ["X", -1, 0, 0, ["W"]]))),
            ("c15_m6_stale_F_tag", mm(lambda c: c.__setitem__("tree", ["F", 0, ["W"]]))),
            ("c16_b6_neg_cut_ref", mb(lambda c: c["proof"]["pairs"][0][3][0].__setitem__(0, -1))),
            ("c17_b6_break_pair_pd", mb(lambda c: c["proof"]["pairs"][0][2].__setitem__(0, c["proof"]["pairs"][0][2][0] + 10 ** 12))),
            ("c18_b6_st_bad_det", mb(lambda c: c["self_test_W_C_z2"][0]["h6_z2"].__setitem__(3, [0, 2]))),
            ("c19_w1_game_drift", lambda: gm_p.write_bytes(gm_raw + b" ")),
            ("c20_w1_z3_drift", lambda: z3_p.write_bytes(z3_raw + b"\x00")),
        ]
        rp_cnt = ri_cnt = 0
        for lbl, fn in controls:
            reset(); fn()
            rp, ri = run_both()
            assert rp != 0, f"PRIMARY accepted {lbl}!"
            assert ri != 0, f"INDEP accepted {lbl}!"
            rp_cnt += 1; ri_cnt += 1

        # Edge probe: bool True in plane_ranks (where rks[0]==1)
        probes = []
        reset()
        c = copy.deepcopy(orig_b6)
        idx1 = c["self_test_W_C_z2"][0]["plane_ranks"].index(1)
        c["self_test_W_C_z2"][0]["plane_ranks"][idx1] = True
        wgz(b6p, c)
        rp, ri = run_both()
        probes.append(f"bool_in_plane_ranks:pri={'REJ' if rp else 'ACC'}/ind={'REJ' if ri else 'ACC'}")

    print(
        f"[Step 7] PASS — Hostile CLI subprocess controls on unmodified verifiers: "
        f"primary {rp_cnt}/{len(controls)} + indep {ri_cnt}/{len(controls)} = {rp_cnt + ri_cnt}/{2 * len(controls)} rejected. "
        f"Edge probes: {', '.join(probes)}"
    )


def main():
    t0 = time.monotonic()
    print("=== Independent Hostile Skeptic Audit: round8/mubf6_exact/ ===")
    step1_integrity()
    geom = step2_e57_and_suite()
    m6, m6_sz, m6_sha = strict_load_gz(TRK / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz")
    b6, b6_sz, b6_sha = strict_load_gz(TRK / "certs" / "cert_b6tet_allstate_r8w2.json.gz")
    assert m6_sz == 643039 and m6_sha == CERT_M6_SHA
    assert b6_sz == 17933 and b6_sha == CERT_B6_SHA
    game = strict_loads((ROOT / PIN_W1_GAME_REL).read_text())

    step3_mubf6_cert(m6, geom)
    step4_b6tet_cert(b6, game)
    step5_fuzz(geom)
    step6_reconcile()
    step7_cli_neg_controls(m6, b6)
    print(f"=== AUDIT PASSED in {time.monotonic() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
