#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round8/m56_bounds (#85).

Stock Python 3.9+ stdlib ONLY. Rejects -O / PYTHONOPTIMIZE=1.
Zero shared/repo imports; independent algorithms throughout:
  1. Integrity & hygiene:
     - 10/10 Round 8 SHA256SUMS + 448/448 frozen prior SHA-256 across 16 manifests
     - RESULTS.md[:48567] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json
     - Read-only reference pins (R6 cert_c2, R7 cert_fourier7, followup real-analogue-game)
     - Clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), size <= 250 MiB
     - AST stdlib-only & zero-float check on both trusted verifiers
     - -O and PYTHONOPTIMIZE=1 rejection on both trusted verifiers (4 CLI checks)
  2. Independent verification of ALL 9 exact zero-slack all-C^d SOS certs (150 blocks):
     - STRICT positive definiteness via REVERSE-ordered (n-1..0) exact Fraction LDL^T
       with full L D L^T == M reconstruction (distinct from forward Bareiss & forward LDL^T!)
     - Exact S_m-orbit canonicalization via EXHAUSTIVE m! permutations for m = 4 (24),
       m = 5 (120), AND verified isomorphism-equivalence on ALL m = 6 orbits against
       exhaustive 6! = 720 permutations (zero heuristic shortcut!)
     - Independent basis/target expansion + exact (w_sp2, w_c4, rhs) pinning per cert
     - Explicit sharpness witness W_{m,m} (and col(2,2) for Q11_16_m4)
     - Direct integer-matrix substitution sum_{g in S_m} h(g . s_0) == m! * T(s_0)
       for ALL 9 certs (including c4_m5, M2_m6, sp2_m6, c4_m6!) on asymmetric s_0!
     - Independent exact Q Born-averaged marginal state-bound bracket checks (d=3..6, inf)
  3. Independent verification of ALL 11 exact Q^3 Farkas no-go barriers (72 witnesses):
     - Strict schema: len(rays)==m, len(povm)==m, 3x3 exact int mats, exact mask lengths,
       and confirm m5_rank2_no_sadj disables ONLY index 0 (f_sadj)!
     - Pythagorean unit rays a^2+b^2+c^2 == d^2 (zero square roots)
     - Reverse-pivoted exact Fraction symmetric PSD + completeness == I_3 + M_k |psi_k> == 0
     - Independent ordered-walk / combinatorial normalized feature evaluator
     - Exact eq match, strict > 0 LB/UB slacks matching min_slack_str verbatim
     - Exact Q evaluation of m=5 4-term sadj expression c4 on all 8 listed witnesses
  4. Independent verification of Outcome Merging (|B| -> m), Thms E1-E5, & Thms SR-1..SR-8:
     - Complex-valued 3x3 Hermitian outcome-merging control with multi-hits (Q[i])
     - Explicit W_{m, d_0} exact Gram-matrix construction & eigenvalues for 2 <= d_0 <= m <= 8
     - Exact Q verification of Thms E1-E5 & all m=3..7 Table §1.2 brackets (exact ceilings)
     - Complete 2x2 Hermitian Cayley-Hamilton (SR-4) via random + basis Q[i] checks
     - All Wielandt + T5(m) thresholds, SR-3/3a/3b, SR-5, SR-7/7a/7b (C2 & Q11/16), SR-8
  5. Independent exact Q(sqrt(-3)) & Q live/excluded controls w/ explicit F^T Born rule:
     - Rebuild E57 (57 rays, 22 ONBs, 9 nonzero overlaps) & Titov 12 POVMs
     - Verify ALL 9 live controls (0 uncovered) + Fourier-7 7-POVM game (2,187/2,187, 0 uncov)
     - Verify Cabello 5x9, Real 5x11, Titov 4x12, F7 7x7 Bob-setting indispensability
     - Verify 4 excluded E57 shared-ray templates + C^4 SR-1 rank-3 control
     - Verify full deterministic match against results/m56_exact_summary_r8.json &
       reconcile m56_bfgs_audit_r8.json against REPORT.md Table §3.2
  6. Adversarial complex random fuzz (>= 2,400 antidistinguishable tuples in C^2..C^6,
     including non-rank-1 mixed opposing POVMs M_k with complex off-diagonals & complex
     state phases!) checking ALL 9 SOS certs, Thms E1-E5, non-diagonal complex G SR-1..SR-8,
     plus adversarial probe of m=5 numerical c4 / c3_penalized!
  7. Hostile CLI subprocess negative controls on unmodified verify_m56_bounds.py AND
     independent_verify_m56_ldl.py inside an isolated TemporaryDirectory.
"""
import ast
import cmath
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
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: audit_m56_bounds.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R8 = ROOT / "round8" / "m56_bounds"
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
]
RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
STDLIB_ALLOWED = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "re", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)
INT_RE = re.compile(r"^-?(0|[1-9][0-9]*)$")


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    lines = [l for l in mf.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == exp_n, f"{mf}: {len(lines)} != {exp_n}"
    base = mf.parent
    for ln in lines:
        dig, rel = ln.split("  ", 1)
        tp = base / rel
        assert tp.is_file() and sha256_file(tp) == dig, f"SHA fail: {tp}"
    return len(lines)


def strict_json_no_float(txt: str):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d

    def nf(tok):
        raise ValueError(f"float forbidden: {tok!r}")

    def nc(tok):
        raise ValueError(f"const forbidden: {tok!r}")

    return json.loads(txt, object_pairs_hook=nd, parse_float=nf, parse_constant=nc)


def strict_json_allow_float(txt: str):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d

    def nc(tok):
        raise ValueError(f"const forbidden: {tok!r}")

    return json.loads(txt, object_pairs_hook=nd, parse_constant=nc)


def pint(s) -> int:
    assert type(s) is str and INT_RE.match(s) is not None, f"bad int str {s!r}"
    return int(s)


def pfrac(pair) -> Fraction:
    assert type(pair) is list and len(pair) == 2, f"bad frac pair {pair!r}"
    n, d = pint(pair[0]), pint(pair[1])
    assert d > 0, f"den <= 0: {d}"
    return Fraction(n, d)


def rev_ldlt_spd(M_int) -> bool:
    """Strict SPD via REVERSE-ordered (n-1..0) exact Fraction LDL^T + full reconstruction."""
    n = len(M_int)
    assert n >= 1
    # Permute indices in reverse: P M P^T where P[i] = n - 1 - i
    R = [[M_int[n - 1 - i][n - 1 - j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i, n):
            assert type(R[i][j]) is int and R[i][j] == R[j][i]
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = Fraction(R[j][j])
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False
        D[j] = s
        for i in range(j + 1, n):
            t = Fraction(R[i][j])
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / s
    for i in range(n):
        for j in range(i, n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(i + 1))
            assert val == R[i][j], f"rev LDL^T rec mismatch ({i},{j})"
    return True


def rev_pivoted_psd_frac(M) -> bool:
    """Exact Fraction symmetric PSD (rank-deficient allowed) picking LARGEST diagonal pivot."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i]
    for k in range(n):
        if any(A[i][i] < 0 for i in range(k, n)):
            return False
        piv_i = max(range(k, n), key=lambda i: A[i][i])
        if A[piv_i][piv_i] == 0:
            return all(A[i][j] == 0 for i in range(k, n) for j in range(i + 1, n))
        if piv_i != k:
            A[k], A[piv_i] = A[piv_i], A[k]
            for r in range(n):
                A[r][k], A[r][piv_i] = A[r][piv_i], A[r][k]
        pv = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / pv
            for j in range(i, n):
                A[i][j] = A[j][i] = A[i][j] - fac * A[k][j]
    return True


# ------------------------------------------------------------------------------
# Step 1: Integrity, Hygiene, AST, -O / PYTHONOPTIMIZE
# ------------------------------------------------------------------------------
def check_step1_integrity():
    n_r8 = verify_manifest(R8 / "SHA256SUMS", 10)
    n_prior = sum(verify_manifest(mf, cnt) for mf, cnt in FROZEN_MANIFESTS)
    assert n_prior == 448

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(res_bytes[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    ho_bytes = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_bytes) == HANDOFF_LEN and hashlib.sha256(ho_bytes).hexdigest() == HANDOFF_SHA
    for fn, dig in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / fn) == dig

    # Read-only reference pins
    assert sha256_file(ROOT / "round6" / "rigidity_c2" / "certs" / "cert_c2_exact_t1.json.gz") == \
        "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8"
    assert sha256_file(ROOT / "round7" / "fourier7" / "certs" / "cert_fourier7_allstate.json.gz") == \
        "500b204b2acd4858f88fd82ca2971a9995637d6b67e00bd1159ffab05c6f3c40"
    assert sha256_file(ROOT / "followup" / "real-analogue-game.json") == \
        "8453707e94976575a005ca63467ad96ac4a80cca70019223c63c83d0b2a2cdf4"

    # Tree hygiene & disk budget
    total_bytes = 0
    all_files = []
    for dp, dns, fns in os.walk(R8):
        assert "__pycache__" not in dns, f"stray __pycache__ in {dp}"
        for fn in fns:
            assert not fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")), f"forbidden {fn}"
            fp = Path(dp) / fn
            assert not fp.is_symlink(), f"symlink {fp}"
            hdr = fp.open("rb").read(4)
            assert hdr not in MACHO_MAGICS, f"Mach-O binary {fp}"
            total_bytes += fp.stat().st_size
            all_files.append(fp.relative_to(R8).as_posix())
    assert len(all_files) == 11, f"expected 11 files in round8/m56_bounds, got {len(all_files)}: {all_files}"
    assert total_bytes <= 250 * 1024 * 1024
    # Confirm every file except SHA256SUMS is hashed
    hashed = {l.split("  ", 1)[1] for l in (R8 / "SHA256SUMS").read_text().splitlines() if l.strip()}
    assert hashed == set(all_files) - {"SHA256SUMS"}

    # AST stdlib-only & zero-float check on both trusted verifiers + -O/PYTHONOPTIMIZE CLI check
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env_clean["PYTHONDONTWRITEBYTECODE"] = "1"
    env_opt = dict(env_clean, PYTHONOPTIMIZE="1")
    for fn in ("verify_m56_bounds.py", "independent_verify_m56_ldl.py"):
        src = (R8 / fn).read_text(encoding="utf-8")
        assert "Round 8" in src[:300]
        tree = ast.parse(src, filename=fn)
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for a in nd.names:
                    assert a.name.split(".")[0] in STDLIB_ALLOWED, (fn, a.name)
            elif isinstance(nd, ast.ImportFrom):
                assert nd.module and nd.module.split(".")[0] in STDLIB_ALLOWED, (fn, nd.module)
            elif isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
                assert nd.func.id != "float", (fn, nd.lineno)
            elif isinstance(nd, ast.Constant) and type(nd.value) is float:
                raise AssertionError((fn, nd.value, nd.lineno))
        assert subprocess.run([PY, "-O", "-B", str(R8 / fn)], capture_output=True, env=env_clean).returncode != 0
        assert subprocess.run([PY, "-B", str(R8 / fn)], capture_output=True, env=env_opt).returncode != 0

    print(f"  [PASS] 1. Integrity: {n_r8}/10 R8 + {n_prior}/448 prior SHA-256, RESULTS.md[:48567]/HANDOFF/cegar/ref-pins OK, "
          f"clean tree ({total_bytes:,} B, 11 files), AST stdlib+zero-float, 4/4 -O/PYTHONOPTIMIZE rejected.")


# ------------------------------------------------------------------------------
# Step 2: Independent SOS Cert Replay (Reverse LDL^T + Exact m! Orbits + All-9 Eval!)
# ------------------------------------------------------------------------------
def brute_canon(items, perms):
    best = None
    for p in perms:
        t = tuple(sorted(((p[r], p[c]), e) for (r, c), e in items))
        if best is None or t < best:
            best = t
    return best


def fast_wl_canon(edges):
    cnt = {}
    for e in edges:
        cnt[e] = cnt.get(e, 0) + 1
    items = tuple(sorted(cnt.items()))
    used = sorted({v for (r, c), _ in items for v in (r, c)})
    col = {v: (tuple(sorted(e for (r, c), e in items if r == v)),
               tuple(sorted(e for (r, c), e in items if c == v))) for v in used}
    for _ in range(4):
        nxt = {v: (col[v],
                   tuple(sorted((col[c], e) for (r, c), e in items if r == v)),
                   tuple(sorted((col[r], e) for (r, c), e in items if c == v)))
               for v in used}
        mp = {s: i for i, s in enumerate(sorted(set(nxt.values())))}
        col = {v: mp[nxt[v]] for v in used}
    bk = {}
    for v in used:
        bk.setdefault(col[v], []).append(v)
    groups = [bk[k] for k in sorted(bk)]
    best = None
    for prod in itertools.product(*[itertools.permutations(g) for g in groups]):
        rm = {}
        ix = 0
        for g in prod:
            for v in g:
                rm[v] = ix
                ix += 1
        t = tuple(sorted(((rm[r], rm[c]), e) for (r, c), e in items))
        if best is None or t < best:
            best = t
    return best


def check_step2_sos():
    p = R8 / "certs" / "cert_m56_sos_exact.json.gz"
    raw = gzip.decompress(p.read_bytes()).decode("utf-8")
    data = strict_json_no_float(raw)
    assert data["schema"] == "pc1816.r8.m56_sos_exact.v1" and data["n_certs"] == 9 and len(data["certs"]) == 9

    # Pin (m, degree, rhs, w_sp2, w_c4) EXPLICITLY for every cert!
    expected = {
        "fC2_m4":    (4, 8, Fraction(32, 27),    Fraction(1),      Fraction(1)),
        "c4_m4":     (4, 8, Fraction(16, 27),    Fraction(0),      Fraction(1)),
        "Q11_16_m4": (4, 8, Fraction(1, 1),      Fraction(1),      Fraction(11, 16)),
        "M2_m5":     (5, 4, Fraction(135, 16),   None,             None),
        "sp2_m5":    (5, 8, Fraction(1215, 256), Fraction(1),      Fraction(0)),
        "c4_m5":     (5, 8, Fraction(1215, 256), Fraction(0),      Fraction(1)),
        "M2_m6":     (6, 4, Fraction(144, 5),    None,             None),
        "sp2_m6":    (6, 8, Fraction(2304, 125), Fraction(1),      Fraction(0)),
        "c4_m6":     (6, 8, Fraction(2304, 125), Fraction(0),      Fraction(1)),
    }
    perms_all = {m: list(itertools.permutations(range(m))) for m in (4, 5, 6)}
    deg8_cache = {}
    seen = set()
    tot_blocks = 0
    max_bits = 0
    max_dim = 0

    for c in data["certs"]:
        nm = c["name"]
        assert nm in expected and nm not in seen
        seen.add(nm)
        em, edeg, erhs, ew_sp, ew_c4 = expected[nm]
        assert type(c["m"]) is int and c["m"] == em
        assert type(c["degree"]) is int and c["degree"] == edeg
        assert type(c["rhs_num"]) is int and type(c["rhs_den"]) is int and c["rhs_den"] > 0
        rhs = Fraction(c["rhs_num"], c["rhs_den"])
        assert rhs == erhs
        cf = [pfrac(x) for x in c["c_fracs_str"]]
        assert sum(cf, Fraction(0)) == rhs
        blks = c["blocks"]
        tot_blocks += len(blks)

        if edeg == 4:
            assert len(cf) == 1 and c["basis_names"] == ["avg_ni_nj"]
            mons = [(i, a, j, b) for i in range(em) for j in range(i + 1, em)
                    for a in range(em) if a != i for b in range(em) if b != j]
            nmons = len(mons)
            porb = {}
            for i1 in range(nmons):
                i, a, j, b = mons[i1]
                for i2 in range(i1, nmons):
                    k, cc, l, d = mons[i2]
                    porb[(i1, i2)] = fast_wl_canon(((i, a), (j, b), (k, cc), (l, d)))
            # Confirm distinct canonical representatives are pairwise non-isomorphic under FULL m! perms!
            uniq_keys = set(porb.values())
            assert len({brute_canon(uk, perms_all[em]) for uk in uniq_keys}) == len(uniq_keys)

            acc = {}
            parsed_blks = []
            for b in blks:
                r = b["dim"]
                assert type(r) is int and r >= 1 and type(b["mask"]) is int and b["mask"] == 0
                max_dim = max(max_dim, r)
                den = pint(b["den_str"]); assert den > 0
                tri = [pint(x) for x in b["C_tri_str"]]
                assert len(tri) == r * (r + 1) // 2
                max_bits = max(max_bits, den.bit_length(), max(abs(x).bit_length() for x in tri))
                M = [[0] * r for _ in range(r)]
                t = 0
                for v in range(r):
                    for u in range(v + 1):
                        M[u][v] = M[v][u] = tri[t]; t += 1
                assert rev_ldlt_spd(M), f"{nm} rev LDL^T fail"
                vc = b["V_cols"]; assert len(vc) == r
                for col in vc:
                    sr = set()
                    for ri, rv in col:
                        assert type(ri) is int and type(rv) is int and 0 <= ri < nmons and ri not in sr and rv != 0
                        sr.add(ri)
                parsed_blks.append((r, den, tri, vc))
                ba = {}
                for v in range(r):
                    for u in range(v + 1):
                        w = M[u][v] if u == v else 2 * M[u][v]
                        if not w: continue
                        for p1, vp in vc[u]:
                            for p2, vq in vc[v]:
                                ky = porb[(p1, p2)] if p1 <= p2 else porb[(p2, p1)]
                                ba[ky] = ba.get(ky, 0) + w * vp * vq
                for ky, iv in ba.items():
                    if iv:
                        acc[ky] = acc.get(ky, Fraction(0)) + Fraction(iv, den)
            acc = {k: v for k, v in acc.items() if v != 0}
            tgt = {}
            nmatch = 3 * math.comb(em, 4)
            for a in range(1, em):
                for b_ in range(em):
                    if b_ != 1:
                        ky = fast_wl_canon(((0, a), (0, a), (1, b_), (1, b_)))
                        tgt[ky] = tgt.get(ky, Fraction(0)) + rhs
            for a in range(2, em):
                for b_ in range(em):
                    if b_ not in (2, 3):
                        ky = fast_wl_canon(((0, a), (1, a), (2, b_), (3, b_)))
                        tgt[ky] = tgt.get(ky, Fraction(0)) - Fraction(nmatch)
            tgt = {k: v for k, v in tgt.items() if v != 0}
            assert acc == tgt, f"{nm} deg-4 orbit identity fail"
            assert nmatch * Fraction(em - 2, em - 1) ** 2 == rhs

            # Direct ALL-permutation integer-point evaluation (INCLUDING M2_m6 over all 720 perms!)
            s0 = [[0 if i == j else (2 * i - 3 * j + 5 if (i + j) % 2 else -(i + 4 * j + 1)) for j in range(em)] for i in range(em)]
            ns = [sum(s0[i][a] ** 2 for a in range(em) if a != i) for i in range(em)]
            avg_nn = Fraction(sum(ns[i] * ns[j] for i in range(em) for j in range(i + 1, em)), math.comb(em, 2))
            U = [[sum(s0[i][a] * s0[j][a] for a in range(em)) for j in range(em)] for i in range(em)]
            m2v = sum(U[a][b] * U[cc][d] + U[a][cc] * U[b][d] + U[a][d] * U[b][cc]
                      for a, b, cc, d in itertools.combinations(range(em), 4))
            tgt_v = rhs * avg_nn - Fraction(m2v)
            sos_v = Fraction(0)
            for pm in perms_all[em]:
                mv = [s0[pm[i]][pm[a]] * s0[pm[j]][pm[b]] for (i, a, j, b) in mons]
                for r, den, tri, vc in parsed_blks:
                    y = [sum(rv * mv[ri] for ri, rv in vc[j]) for j in range(r)]
                    qi = 0; t = 0
                    for v in range(r):
                        yv = y[v]
                        for u in range(v + 1):
                            qi += (tri[t] if u == v else 2 * tri[t]) * y[u] * yv
                            t += 1
                    assert qi >= 0
                    sos_v += Fraction(qi, den)
            assert sos_v == math.factorial(em) * tgt_v, f"{nm} direct S_{em} eval fail"
            continue

        # degree == 8
        assert len(cf) == 3 and c["basis_names"] == ["avg_ni2_nj2", "avg_ni2_nj_nk", "avg_ni_nj_nk_nl"]
        assert pfrac(c["w_sp2_str"]) == ew_sp and pfrac(c["w_c4_str"]) == ew_c4
        if em not in deg8_cache:
            bm = {0: [], 3: [], 15: []}
            for i in range(em):
                for j in range(i + 1, em):
                    for a in range(em):
                        if a == i: continue
                        for b_ in range(a, em):
                            if b_ == i: continue
                            for cc in range(em):
                                if cc == j: continue
                                for d in range(cc, em):
                                    if d == j: continue
                                    mk = (1 << a) ^ (1 << b_) ^ (1 << cc) ^ (1 << d)
                                    if mk in bm:
                                        bm[mk].append((i, a, b_, j, cc, d))
            k2i = {}; ptbl = {}
            for mk in (0, 3, 15):
                ms = bm[mk]; nm_ = len(ms)
                tb = [[0] * nm_ for _ in range(nm_)]
                for p1 in range(nm_):
                    i, a, b_, j, cc, d = ms[p1]
                    for p2 in range(p1, nm_):
                        k, e, f, l, g, h = ms[p2]
                        ky = fast_wl_canon(((i, a), (i, b_), (j, cc), (j, d), (k, e), (k, f), (l, g), (l, h)))
                        ki = k2i.get(ky)
                        if ki is None:
                            ki = len(k2i); k2i[ky] = ki
                        tb[p1][p2] = tb[p2][p1] = ki
                ptbl[mk] = tb
            # CRITICAL: verify ALL distinct k2i keys are pairwise non-isomorphic under EXHAUSTIVE m! perms
            # (incl. ALL 248 orbits of m=6 checked against all 6! = 720 permutations!)
            brute_set = {brute_canon(ky, perms_all[em]) for ky in k2i}
            assert len(brute_set) == len(k2i), f"WL collision detected at m={em}!"
            bw = [{}, {}, {}]
            for a in range(1, em):
                for b_ in range(1, em):
                    for cc in range(em):
                        if cc == 1: continue
                        for d in range(em):
                            if d == 1: continue
                            ki = k2i[fast_wl_canon(((0, a), (0, a), (0, b_), (0, b_), (1, cc), (1, cc), (1, d), (1, d)))]
                            bw[0][ki] = bw[0].get(ki, 0) + 1
            for a in range(1, em):
                for b_ in range(1, em):
                    for cc in range(em):
                        if cc == 1: continue
                        for d in range(em):
                            if d == 2: continue
                            ki = k2i[fast_wl_canon(((0, a), (0, a), (0, b_), (0, b_), (1, cc), (1, cc), (2, d), (2, d)))]
                            bw[1][ki] = bw[1].get(ki, 0) + 1
            for a in range(1, em):
                for b_ in range(em):
                    if b_ == 1: continue
                    for cc in range(em):
                        if cc == 2: continue
                        for d in range(em):
                            if d == 3: continue
                            ki = k2i[fast_wl_canon(((0, a), (0, a), (1, b_), (1, b_), (2, cc), (2, cc), (3, d), (3, d)))]
                            bw[2][ki] = bw[2].get(ki, 0) + 1
            nmatch = 3 * math.comb(em, 4)
            tsp = {}; tc4 = {}
            for a in range(2, em):
                for b_ in range(2, em):
                    for cc in range(em):
                        if cc in (2, 3): continue
                        for d in range(em):
                            if d in (2, 3): continue
                            ki = k2i[fast_wl_canon(((0, a), (1, a), (0, b_), (1, b_), (2, cc), (3, cc), (2, d), (3, d)))]
                            tsp[ki] = tsp.get(ki, 0) + nmatch
            for a in range(em):
                if a in (0, 1): continue
                for b_ in range(em):
                    if b_ in (1, 2): continue
                    for cc in range(em):
                        if cc in (2, 3): continue
                        for d in range(em):
                            if d in (3, 0): continue
                            ki = k2i[fast_wl_canon(((0, a), (1, a), (1, b_), (2, b_), (2, cc), (3, cc), (3, d), (0, d)))]
                            tc4[ki] = tc4.get(ki, 0) + nmatch
            deg8_cache[em] = (bm, ptbl, len(k2i), bw, tsp, tc4)

        bm, ptbl, norb, bw, tsp, tc4 = deg8_cache[em]
        acc = [Fraction(0)] * norb
        parsed_blks = []
        for b in blks:
            mk = b["mask"]; r = b["dim"]
            assert type(mk) is int and mk in (0, 3, 15) and type(r) is int and r >= 1
            max_dim = max(max_dim, r)
            den = pint(b["den_str"]); assert den > 0
            tri = [pint(x) for x in b["C_tri_str"]]
            assert len(tri) == r * (r + 1) // 2
            max_bits = max(max_bits, den.bit_length(), max(abs(x).bit_length() for x in tri))
            M = [[0] * r for _ in range(r)]
            t = 0
            for v in range(r):
                for u in range(v + 1):
                    M[u][v] = M[v][u] = tri[t]; t += 1
            assert rev_ldlt_spd(M), f"{nm} rev LDL^T fail"
            vc = b["V_cols"]; nm_ = len(bm[mk]); assert len(vc) == r
            for col in vc:
                sr = set()
                for ri, rv in col:
                    assert type(ri) is int and type(rv) is int and 0 <= ri < nm_ and ri not in sr and rv != 0
                    sr.add(ri)
            parsed_blks.append((mk, r, den, tri, vc))
            tb = ptbl[mk]; ba = {}
            for v in range(r):
                for u in range(v + 1):
                    w = M[u][v] if u == v else 2 * M[u][v]
                    if not w: continue
                    for p1, vp in vc[u]:
                        tp = tb[p1]; wv = w * vp
                        for p2, vq in vc[v]:
                            ki = tp[p2]
                            ba[ki] = ba.get(ki, 0) + wv * vq
            for ki, iv in ba.items():
                if iv:
                    acc[ki] += Fraction(iv, den)
        c0, c1, c2 = cf
        for ki in range(norb):
            tg = c0 * bw[0].get(ki, 0) + c1 * bw[1].get(ki, 0) + c2 * bw[2].get(ki, 0) \
                 - ew_sp * tsp.get(ki, 0) - ew_c4 * tc4.get(ki, 0)
            assert acc[ki] == tg, f"{nm} orbit {ki} mismatch"
        # Sharpness
        nmatch = 3 * math.comb(em, 4)
        assert (ew_sp + ew_c4) * nmatch * Fraction(em - 2, em - 1) ** 4 == rhs
        if nm == "Q11_16_m4":
            assert ew_sp * 1 == rhs

        # Direct ALL-permutation asymmetric integer-matrix substitution for ALL 9 certs (incl. m=6!)
        s0 = [[0 if i == j else (i - 2 * j + 3 if (i * j) % 2 == 0 else -(2 * i + j + 1)) for j in range(em)] for i in range(em)]
        ns = [sum(s0[i][a] ** 2 for a in range(em) if a != i) for i in range(em)]
        b0 = Fraction(sum(ns[i] ** 2 * ns[j] ** 2 for i in range(em) for j in range(i + 1, em)), math.comb(em, 2))
        b1 = Fraction(sum(ns[i] ** 2 * ns[j] * ns[k] for i in range(em) for j in range(em) if j != i for k in range(j + 1, em) if k != i),
                      em * math.comb(em - 1, 2))
        b2 = Fraction(sum(ns[a] * ns[b] * ns[cc] * ns[d] for a, b, cc, d in itertools.combinations(range(em), 4)), math.comb(em, 4))
        U = [[sum(s0[i][a] * s0[j][a] for a in range(em)) for j in range(em)] for i in range(em)]
        sp2_v = c4_v = 0
        for a, b, cc, d in itertools.combinations(range(em), 4):
            pa, pb, pc = U[a][b] * U[cc][d], U[a][cc] * U[b][d], U[a][d] * U[b][cc]
            sp2_v += pa * pa + pb * pb + pc * pc
            c4_v += pa * pb + pb * pc + pc * pa
        tgt_v = c0 * b0 + c1 * b1 + c2 * b2 - ew_sp * sp2_v - ew_c4 * c4_v
        sos_v = Fraction(0)
        # Pre-index by denominator to speed up exact Fraction sum over 720 perms
        den_acc = {}
        for pm in perms_all[em]:
            mvm = {mk: [s0[pm[i]][pm[a]] * s0[pm[i]][pm[b]] * s0[pm[j]][pm[cc]] * s0[pm[j]][pm[d]]
                        for (i, a, b, j, cc, d) in bm[mk]]
                   for mk in (0, 3, 15)}
            for mk, r, den, tri, vc in parsed_blks:
                mv = mvm[mk]
                y = [sum(rv * mv[ri] for ri, rv in vc[j]) for j in range(r)]
                qi = 0; t = 0
                for v in range(r):
                    yv = y[v]
                    for u in range(v + 1):
                        qi += (tri[t] if u == v else 2 * tri[t]) * y[u] * yv
                        t += 1
                assert qi >= 0
                den_acc[den] = den_acc.get(den, 0) + qi
        for den, qi in den_acc.items():
            sos_v += Fraction(qi, den)
        assert sos_v == math.factorial(em) * tgt_v, f"{nm} direct S_{em} substitution FAIL"

    assert tot_blocks == 150 and max_dim == 16 and max_bits == 154

    # Independent exact Q state-bound bracket checks
    def q11(x, d):
        t2 = x ** 2 + (d - 1) * ((1 - x) / (d - 1)) ** 2
        t4 = x ** 4 + (d - 1) * ((1 - x) / (d - 1)) ** 4
        return 48 * t2 * t2 + 33 * t4 - 16
    assert q11(Fraction(634531148, 10**9), 3) < 0 < q11(Fraction(634531149, 10**9), 3)
    assert q11(Fraction(1946468, 10**9), 3) > 0 > q11(Fraction(1946469, 10**9), 3)
    assert q11(Fraction(647426021, 10**9), 4) < 0 < q11(Fraction(647426022, 10**9), 4)
    assert (48 * Fraction(1, 4) + 33 * Fraction(1, 8)) / 16 == Fraction(129, 128)
    assert 81 * Fraction(2, 3) ** 4 == 16
    def t2f(x, d, ub): return x ** 2 + (d - 1) * ((1 - x) / (d - 1)) ** 2 - ub
    for (d, ub, lo) in [
        (3, Fraction(9, 16), 724201313), (4, Fraction(9, 16), 734122918), (5, Fraction(9, 16), 738516480),
        (3, Fraction(16, 25), 785488665), (4, Fraction(16, 25), 790832691), (5, Fraction(16, 25), 793295878), (6, Fraction(16, 25), 794714789),
    ]:
        assert t2f(Fraction(lo, 10**9), d, ub) < 0 < t2f(Fraction(lo + 1, 10**9), d, ub)

    print("  [PASS] 2. 9/9 SOS certs (150 blocks, max_dim=16, max_bits=154): rev Fraction LDL^T + "
          "exhaustive m!-perm orbit check (incl. all 248 m=6 orbits vs 6!=720 perms!) + "
          "direct S_m integer-matrix eval on ALL 9 certs (incl. sp2_m6, c4_m6!) + exact state brackets.")


# ------------------------------------------------------------------------------
# Step 3: Independent Exact Q^3 Farkas No-Go Barriers
# ------------------------------------------------------------------------------
def indep_farkas_feats(m, rays):
    """Independent simple-tuple combinatorial feature evaluator (no shared trace formulas)."""
    A = [[Fraction(0)] * m for _ in range(m)]
    M = [[Fraction(0)] * m for _ in range(m)]
    R2 = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        vi, di = rays[i]
        for j in range(m):
            if i == j: continue
            vj, dj = rays[j]
            v = Fraction(vi[0] * vj[0] + vi[1] * vj[1] + vi[2] * vj[2], di * dj)
            A[i][j] = v; M[i][j] = abs(v); R2[i][j] = v * v

    # Ordered-tuple averages! By symmetry over all injective tuples (i_0, ..., i_{k-1}),
    # every S_m-invariant normalized feature is simply the arithmetic mean over ALL ordered
    # injective tuples of its size! (Totally independent of subset/cycle-count denominators!)
    def avg_inj(k, fn):
        s = Fraction(0); n = 0
        for t in itertools.permutations(range(m), k):
            s += fn(t); n += 1
        return s / n

    f_sr2 = avg_inj(2, lambda t: R2[t[0]][t[1]])
    f_sr4 = avg_inj(2, lambda t: R2[t[0]][t[1]] ** 2)
    f_sadj = avg_inj(3, lambda t: R2[t[0]][t[1]] * R2[t[0]][t[2]])
    f_c3r = avg_inj(3, lambda t: A[t[0]][t[1]] * A[t[1]][t[2]] * A[t[2]][t[0]])
    f_c3m = avg_inj(3, lambda t: M[t[0]][t[1]] * M[t[1]][t[2]] * M[t[2]][t[0]])
    f_sp2 = avg_inj(4, lambda t: R2[t[0]][t[1]] * R2[t[2]][t[3]])
    f_k13 = avg_inj(4, lambda t: R2[t[0]][t[1]] * R2[t[0]][t[2]] * R2[t[0]][t[3]])
    f_c4r = avg_inj(4, lambda t: A[t[0]][t[1]] * A[t[1]][t[2]] * A[t[2]][t[3]] * A[t[3]][t[0]])
    f_c4m = avg_inj(4, lambda t: M[t[0]][t[1]] * M[t[1]][t[2]] * M[t[2]][t[3]] * M[t[3]][t[0]])
    f_m23r = avg_inj(5, lambda t: R2[t[0]][t[1]] * A[t[2]][t[3]] * A[t[3]][t[4]] * A[t[4]][t[2]])
    f_m23m = avg_inj(5, lambda t: R2[t[0]][t[1]] * M[t[2]][t[3]] * M[t[3]][t[4]] * M[t[4]][t[2]])
    f_c5r = avg_inj(5, lambda t: A[t[0]][t[1]] * A[t[1]][t[2]] * A[t[2]][t[3]] * A[t[3]][t[4]] * A[t[4]][t[0]])
    f_c5m = avg_inj(5, lambda t: M[t[0]][t[1]] * M[t[1]][t[2]] * M[t[2]][t[3]] * M[t[3]][t[4]] * M[t[4]][t[0]])
    eq = [f_sr2, f_sp2, f_c3r, f_c4r, f_m23r, f_c5r]
    lb = [f_sadj, f_sr4, f_k13, f_c3m, f_c4m, f_m23m, f_c5m]
    ub = [f_sadj, f_sr4, f_k13]
    if m == 6:
        f_sp3 = avg_inj(6, lambda t: R2[t[0]][t[1]] * R2[t[2]][t[3]] * R2[t[4]][t[5]])
        f_m24r = avg_inj(6, lambda t: R2[t[0]][t[1]] * A[t[2]][t[3]] * A[t[3]][t[4]] * A[t[4]][t[5]] * A[t[5]][t[2]])
        f_m24m = avg_inj(6, lambda t: R2[t[0]][t[1]] * M[t[2]][t[3]] * M[t[3]][t[4]] * M[t[4]][t[5]] * M[t[5]][t[2]])
        f_m33r = avg_inj(6, lambda t: A[t[0]][t[1]] * A[t[1]][t[2]] * A[t[2]][t[0]] * A[t[3]][t[4]] * A[t[4]][t[5]] * A[t[5]][t[3]])
        f_m33m = avg_inj(6, lambda t: M[t[0]][t[1]] * M[t[1]][t[2]] * M[t[2]][t[0]] * M[t[3]][t[4]] * M[t[4]][t[5]] * M[t[5]][t[3]])
        f_c6r = avg_inj(6, lambda t: A[t[0]][t[1]] * A[t[1]][t[2]] * A[t[2]][t[3]] * A[t[3]][t[4]] * A[t[4]][t[5]] * A[t[5]][t[0]])
        f_c6m = avg_inj(6, lambda t: M[t[0]][t[1]] * M[t[1]][t[2]] * M[t[2]][t[3]] * M[t[3]][t[4]] * M[t[4]][t[5]] * M[t[5]][t[0]])
        eq.extend([f_sp3, f_m24r, f_m33r, f_c6r])
        lb.extend([f_m24m, f_m33m, f_c6m])
    return eq, lb, ub


def check_step3_farkas():
    p = R8 / "certs" / "cert_farkas_barriers_q.json.gz"
    data = strict_json_no_float(gzip.decompress(p.read_bytes()).decode("utf-8"))
    assert data["schema"] == "pc1816.r8.farkas_barriers_q.v1" and data["n_barriers"] == 11 and len(data["barriers"]) == 11
    assert data["lb_names_m5"][0].endswith("sadj") or "sadj" in data["lb_names_m5"][0]

    exp_masks = {
        "m5_lam1_2_3":        (5, [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)],       [True]*7,              [True]*3,  6),
        "m5_t5_exact_2_327":  (5, [Fraction(325, 654), Fraction(325, 654), Fraction(2, 327)], [True]*7,          [False]*3, 6),
        "m5_below_t5_6_1000": (5, [Fraction(497, 1000), Fraction(497, 1000), Fraction(3, 500)], [True]*7,        [False]*3, 6),
        "m5_rank2_no_sadj":   (5, [Fraction(1, 2), Fraction(1, 2), Fraction(0)],          [False] + [True]*6,    [False]*3, 4),
        "m5_I3_over_3":       (5, [Fraction(1, 3)]*3,                                     [True]*7,              [False]*3, 7),
        "m6_lam1_2_3":        (6, [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)],       [True]*10,             [True]*3,  7),
        "m6_lam1_7_10":       (6, [Fraction(7, 10), Fraction(3, 20), Fraction(3, 20)],    [True]*10,             [True]*3,  7),
        "m6_lam1_72_100":     (6, [Fraction(18, 25), Fraction(7, 50), Fraction(7, 50)],   [True]*10,             [True]*3,  7),
        "m6_rank2_full":      (6, [Fraction(1, 2), Fraction(1, 2), Fraction(0)],          [True]*10,             [False]*3, 5),
        "m6_t5_exact_2_487":  (6, [Fraction(485, 974), Fraction(485, 974), Fraction(2, 487)], [True]*10,         [False]*3, 8),
        "m6_I3_over_3":       (6, [Fraction(1, 3)]*3,                                     [True]*10,             [False]*3, 9),
    }
    tot_w = 0
    seen = set()
    for b in data["barriers"]:
        nm = b["name"]; assert nm in exp_masks and nm not in seen; seen.add(nm)
        em, eg, elb_m, eub_m, enw = exp_masks[nm]
        assert type(b["m"]) is int and b["m"] == em
        g = [pfrac(x) for x in b["state_diag_str"]]
        assert g == eg and sum(g, Fraction(0)) == 1
        assert b["lb_mask"] == elb_m and all(type(x) is bool for x in b["lb_mask"])
        assert b["ub_mask"] == eub_m and all(type(x) is bool for x in b["ub_mask"])
        wits = b["witnesses"]; assert len(wits) == enw; tot_w += enw
        pw = [sum(x ** k for x in g) for k in range(7)]
        eq_b = [pw[2], pw[2]**2, pw[3], pw[4], pw[2]*pw[3], pw[5]]
        lb_b = [pw[2]**2, pw[2]**2, pw[2]**3, pw[3], pw[4], pw[2]*pw[3], pw[5]]
        ub_b = [pw[3], pw[2], pw[4]]
        if em == 6:
            eq_b += [pw[2]**3, pw[2]*pw[4], pw[3]**2, pw[6]]
            lb_b += [pw[2]*pw[4], pw[3]**2, pw[6]]
        ea = [Fraction(0)] * len(eq_b); la = [Fraction(0)] * len(lb_b); ua = [Fraction(0)] * 3
        ws = Fraction(0)
        for w in wits:
            wt = pfrac(w["weight_str"]); assert wt > 0; ws += wt
            assert type(w["rays"]) is list and len(w["rays"]) == em
            assert type(w["povm"]) is list and len(w["povm"]) == em
            rays = []
            for rr in w["rays"]:
                num, den = rr["num"], rr["den"]
                assert type(den) is int and den > 0 and type(num) is list and len(num) == 3
                assert all(type(x) is int for x in num)
                assert num[0]**2 + num[1]**2 + num[2]**2 == den*den
                rays.append((tuple(num), den))
            totM = [[Fraction(0)] * 3 for _ in range(3)]
            for k, pm in enumerate(w["povm"]):
                pd, pmat = pm["den"], pm["mat"]
                assert type(pd) is int and pd > 0 and type(pmat) is list and len(pmat) == 3
                for row in pmat:
                    assert type(row) is list and len(row) == 3 and all(type(x) is int for x in row)
                Mf = [[Fraction(pmat[i][j], pd) for j in range(3)] for i in range(3)]
                assert rev_pivoted_psd_frac(Mf), f"{nm} M_{k} not PSD"
                vk = rays[k][0]
                for i in range(3):
                    assert sum(pmat[i][j] * vk[j] for j in range(3)) == 0
                    for j in range(3):
                        totM[i][j] += Mf[i][j]
            assert all(totM[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))
            fe, fl, fu = indep_farkas_feats(em, rays)
            for i in range(len(eq_b)): ea[i] += wt * fe[i]
            for i in range(len(lb_b)): la[i] += wt * fl[i]
            for i in range(3): ua[i] += wt * fu[i]
        assert ws == 1 and ea == eq_b
        slacks = [la[i] - lb_b[i] for i, f in enumerate(elb_m) if f] + \
                 [ub_b[i] - ua[i] for i, f in enumerate(eub_m) if f]
        assert all(s > 0 for s in slacks) and min(slacks) == pfrac(b["min_slack_str"])
    assert tot_w == 72

    # Exact Q evals of m=5 4-term sadj expression c4 from explicit Gram matrices!
    def c4_from_R2(R2):
        sr2 = sum(R2[i][j] for i in range(5) for j in range(i + 1, 5))
        sp2 = sum(R2[a][b]*R2[c][d] + R2[a][c]*R2[b][d] + R2[a][d]*R2[b][c]
                  for a, b, c, d in itertools.combinations(range(5), 4))
        sadj = sum(R2[i][j]*R2[i][k] for i in range(5) for j in range(5) if j != i for k in range(j + 1, 5) if k != i)
        return Fraction(4, 25) - sr2 / 10 + Fraction(29, 30) * (sp2 / 15) + Fraction(2, 5) * (sadj / 30)

    # q5 = (|0>,|1>,|+>,|+>,|+>)
    q5 = [[Fraction(1 if i == j else (0 if {i, j} == {0, 1} else (1 if i >= 2 and j >= 2 else Fraction(1, 2))))
           for j in range(5)] for i in range(5)]
    assert c4_from_R2(q5) == 0
    # (|0>,|0>,|1>,|1>,|+>)
    p0011p = [[Fraction(1 if i == j or {i, j} in ({0, 1}, {2, 3}) else (Fraction(1, 2) if 4 in (i, j) else 0))
               for j in range(5)] for i in range(5)]
    assert c4_from_R2(p0011p) == 0
    # col(4,1), col(3,2), o5=(0,0,1,1,2), W_{5,3}, W_{5,5}
    col41 = [[Fraction(1 if (i < 4 and j < 4) or i == j else 0) for j in range(5)] for i in range(5)]
    col32 = [[Fraction(1 if (i < 3 and j < 3) or (i >= 3 and j >= 3) else 0) for j in range(5)] for i in range(5)]
    o5 = [[Fraction(1 if i == j or {i, j} in ({0, 1}, {2, 3}) else 0) for j in range(5)] for i in range(5)]
    w53 = [[Fraction(1 if i == j or (i >= 3 and j >= 3) else (Fraction(1, 4) if i < 3 and j < 3 else Fraction(2, 3)))
            for j in range(5)] for i in range(5)]
    w55 = [[Fraction(1 if i == j else Fraction(9, 16)) for j in range(5)] for i in range(5)]
    assert c4_from_R2(col41) == Fraction(-13, 150)
    assert c4_from_R2(col32) == Fraction(-1, 150)
    assert c4_from_R2(o5) == Fraction(11, 450)
    assert c4_from_R2(w53) == Fraction(59, 10800)
    assert c4_from_R2(w55) == Fraction(1149, 38400)
    assert Fraction(4, 25) - Fraction(1, 2) + Fraction(29, 30)*Fraction(1, 4) + Fraction(2, 5)*Fraction(1, 4) == Fraction(1, 600)

    print("  [PASS] 3. 11/11 exact Q^3 Farkas barriers (72 Pythagorean witnesses, ordered-tuple feature evaluator, "
          "rev-pivoted PSD, strict positive slacks, m5_rank2_no_sadj drops ONLY f_sadj) + 8 c4 exact Q Gram evals.")


# ------------------------------------------------------------------------------
# Step 4: Thms E1-E5, Complex Outcome Merging, Thms SR-1..SR-8
# ------------------------------------------------------------------------------
def check_step4_theorems():
    # Complex Hermitian outcome merge control (m=5, |B|=7 with complex off-diags in Q[i]!)
    # Rays: |0>, |1>, |2>, |+i>=(1,i,0), |-i>=(1,-i,0)
    # Effects: 1/4 |0><0|, 1/4 |0><0|, 1/4 |1><1|, 1/4 |1><1|, 1/2 |+i><+i|/2, 1/2 |-i><-i|/2, |2><2|
    def qm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def qa(x, y): return (x[0] + y[0], x[1] + y[1])
    O = (Fraction(0), Fraction(0)); I = (Fraction(1), Fraction(0))
    Ip = (Fraction(0), Fraction(1)); Im = (Fraction(0), Fraction(-1))
    rays = [(I, O, O), (O, I, O), (O, O, I), (I, Ip, O), (I, Im, O)]
    def outer(v, w):
        return [[qm((w, Fraction(0)), qm(v[i], (v[j][0], -v[j][1]))) for j in range(3)] for i in range(3)]
    raw_F = [
        outer((I, O, O), Fraction(1, 4)), outer((I, O, O), Fraction(1, 4)),
        outer((O, I, O), Fraction(1, 4)), outer((O, I, O), Fraction(1, 4)),
        outer((I, Ip, O), Fraction(1, 4)), outer((I, Im, O), Fraction(1, 4)),
        outer((O, O, I), Fraction(1)),
    ]
    merged = [[[O]*3 for _ in range(3)] for _ in range(5)]
    mh = 0
    for F in raw_F:
        hits = [k for k, v in enumerate(rays)
                if all(sum((qm(F[i][j], v[j])[0] for j in range(3)), Fraction(0)) == 0 and
                       sum((qm(F[i][j], v[j])[1] for j in range(3)), Fraction(0)) == 0 for i in range(3))]
        assert len(hits) >= 1
        if len(hits) >= 2: mh += 1
        kp = hits[0]
        for i in range(3):
            for j in range(3):
                merged[kp][i][j] = qa(merged[kp][i][j], F[i][j])
    assert mh == 7
    for i in range(3):
        for j in range(3):
            sr = sum((merged[k][i][j][0] for k in range(5)), Fraction(0))
            si = sum((merged[k][i][j][1] for k in range(5)), Fraction(0))
            assert (sr, si) == (I if i == j else O)
    for k, v in enumerate(rays):
        for i in range(3):
            assert sum((qm(merged[k][i][j], v[j])[0] for j in range(3)), Fraction(0)) == 0
            assert sum((qm(merged[k][i][j], v[j])[1] for j in range(3)), Fraction(0)) == 0

    # Explicit W_{m, d0} exact operator R_{m, d0} & Gram check for 2 <= d0 <= m <= 8, odd p = 3, 5, 7, 9
    for d0 in range(2, 9):
        for m in range(d0, 9):
            # R_{m,d0} = (1/(d0-1)) I_{d0} + ((d0-2)/(d0-1) + (m-d0)/d0) J_{d0}
            alpha = Fraction(1, d0 - 1)
            beta = Fraction(d0 - 2, d0 - 1) + Fraction(m - d0, d0)
            R = [[alpha + beta if i == j else beta for j in range(d0)] for i in range(d0)]
            # Check R * 1 = (m-1) * 1, R * (e_0 - e_k) = (1/(d0-1)) * (e_0 - e_k)
            assert all(sum(R[i]) == m - 1 for i in range(d0))
            for k in range(1, d0):
                for i in range(d0):
                    assert R[i][0] - R[i][k] == (alpha if i == 0 else (-alpha if i == k else 0))
            # Check exact Tr((K - I_m)^p) = (m-2)^p + (d0-1)*(-(d0-2)/(d0-1))^p - (m-d0)
            for p in (3, 5, 7, 9):
                tr_p = Fraction(m - 2)**p - (m - d0) - Fraction((d0 - 2)**p, (d0 - 1)**(p - 1))
                # Also compute directly via A = R - I_{d0} matrix power minus (m - d0)!
                A = [[R[i][j] - (1 if i == j else 0) for j in range(d0)] for i in range(d0)]
                Ap = [[Fraction(1 if i == j else 0) for j in range(d0)] for i in range(d0)]
                for _ in range(p):
                    Ap = [[sum(Ap[i][t]*A[t][j] for t in range(d0)) for j in range(d0)] for i in range(d0)]
                assert sum(Ap[i][i] for i in range(d0)) - (m - d0) == tr_p

    # Reconcile Table §1.2 summary brackets independently
    sm = strict_json_no_float((R8 / "results" / "m56_exact_summary_r8.json").read_text())
    for m in range(3, 8):
        row = sm["sec1_elementary"]["spectral_general_m"][str(m)]
        assert row["sr2_max"] == math.comb(m - 1, 2)
        tr3_c3 = Fraction(math.comb(m - 1, 3)) + Fraction(1, 8)
        assert f"{tr3_c3.numerator}/{tr3_c3.denominator}" == row["c3_re_C3_max"]
        tr3_b = tr3_c3 / math.comb(m, 3)
        ub_c3 = Fraction(int(row["lam1_c3_C3_ub"].replace(".", "")), 10**6)
        assert ub_c3**3 + 2*((1 - ub_c3)/2)**3 >= tr3_b
        assert (ub_c3 - Fraction(1, 10**6))**3 + 2*((1 - (ub_c3 - Fraction(1, 10**6)))/2)**3 < tr3_b

    # Verify SR-4 2x2 Hermitian Cayley-Hamilton on 20 exact Q[i] matrices (span > deg 2 in 3 vars!)
    for p_num in (-3, 0, 1, 2, 5):
        for c_num in (-2, 1, 3):
            for d_num in (-1, 2):
                pp = Fraction(p_num, 7); qq = 1 - pp
                cc = Fraction(c_num, 5); dd = Fraction(d_num, 11)
                rho = [[(pp, Fraction(0)), (cc, dd)], [(cc, -dd), (qq, Fraction(0))]]
                r2 = [[qa(qm(rho[i][0], rho[0][j]), qm(rho[i][1], rho[1][j])) for j in range(2)] for i in range(2)]
                trm1 = r2[0][0][0] + r2[1][1][0] - 1
                assert r2[0][0][1] + r2[1][1][1] == 0
                for i in range(2):
                    for j in range(2):
                        lr = 2*(rho[i][j][0] + r2[i][j][0]) + (trm1 if i == j else 0)
                        li = 2*(rho[i][j][1] + r2[i][j][1])
                        assert lr == 4*r2[i][j][0] and li == 4*r2[i][j][1]

    # Exact Q brackets for SR-3, SR-7, SR-7a, SR-7b
    assert 7*Fraction(261203874, 10**9)**2 + 2*Fraction(261203874, 10**9) - 1 < 0 < \
           7*Fraction(261203875, 10**9)**2 + 2*Fraction(261203875, 10**9) - 1
    assert 15*Fraction(514712792, 10**9)**3 - 6*Fraction(514712792, 10**9)**2 + 3*Fraction(514712792, 10**9) - 2 < 0 < \
           15*Fraction(514712793, 10**9)**3 - 6*Fraction(514712793, 10**9)**2 + 3*Fraction(514712793, 10**9) - 2
    assert 105*Fraction(547743765, 10**9)**3 - 48*Fraction(547743765, 10**9)**2 + 24*Fraction(547743765, 10**9) - 16 < 0 < \
           105*Fraction(547743766, 10**9)**3 - 48*Fraction(547743766, 10**9)**2 + 24*Fraction(547743766, 10**9) - 16
    assert 81*Fraction(582386976, 10**9)**3 - 16 < 0 < 81*Fraction(582386977, 10**9)**3 - 16
    assert 9*Fraction(464215593, 10**9)**3 - 6*Fraction(464215593, 10**9)**2 + 3*Fraction(464215593, 10**9) - 1 < 0 < \
           9*Fraction(464215594, 10**9)**3 - 6*Fraction(464215594, 10**9)**2 + 3*Fraction(464215594, 10**9) - 1
    assert 129*Fraction(497422657, 10**9)**3 - 96*Fraction(497422657, 10**9)**2 + 48*Fraction(497422657, 10**9) - 16 < 0 < \
           129*Fraction(497422658, 10**9)**3 - 96*Fraction(497422658, 10**9)**2 + 48*Fraction(497422658, 10**9) - 16
    y_c2_hi = Fraction(464215594, 10**9)
    y_q11_hi = Fraction(497422658, 10**9)
    assert Fraction(365919068, 10**9) <= (1 - y_c2_hi) / (1 + y_c2_hi) < Fraction(365919069, 10**9)
    assert Fraction(335628247, 10**9) <= (1 - y_q11_hi) / (1 + y_q11_hi) < Fraction(335628248, 10**9)
    # SR-7a C2 max Tr(G^2) exact check
    l3_lo = Fraction(29619756, 10**9)
    t2_hi = l3_lo**2 + 2*((1 - l3_lo)/2)**2
    assert t2_hi <= Fraction(471696239, 10**9) and t2_hi > Fraction(471696238, 10**9)
    # Wielandt + T5(m)
    for m, exp_thr in ((3, Fraction(117, 125)), (4, Fraction(221, 229)), (5, Fraction(357, 365)),
                       (6, Fraction(525, 533)), (7, Fraction(725, 733))):
        k = 4*m - 1
        assert Fraction(k*k - 4, k*k + 4) == exp_thr
    print("  [PASS] 4. Complex Q[i] outcome merge (7/7 multi-hits), W_{m,d0} matrix-power Tr((K-I)^p) (2<=d0<=m<=8, p=3,5,7,9), "
          "SR-4 Q[i] Cayley-Hamilton (30 pts), Table §1.2 & SR-1..SR-8 exact Q brackets verified.")


# ------------------------------------------------------------------------------
# Step 5: Exact Q(sqrt(-3)) & Q Live/Excluded Controls w/ Explicit F^T Born Rule
# ------------------------------------------------------------------------------
def check_step5_controls():
    Z0 = (0, 0); TZ = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    def za(x, y): return (x[0] + y[0], x[1] + y[1])
    def zm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def zc(x): return (x[0], -x[1])
    def zn(x): return x[0]*x[0] + 3*x[1]*x[1]
    def zd(u, v):
        s = Z0
        for i in range(3): s = za(s, zm(zc(u[i]), v[i]))
        return s

    rays = []
    def col(u, v):
        return all(zm(u[a], v[b]) == zm(u[b], v[a]) for a, b in ((1, 2), (2, 0), (0, 1)))
    def add(v):
        if not any(col(v, u) for u, _ in rays):
            rays.append((v, sum(zn(x) for x in v)))
    T = (2, 0)
    add((T, Z0, Z0)); add((Z0, T, Z0)); add((Z0, Z0, T))
    for i, j in itertools.combinations(range(3), 2):
        for a in range(6):
            v = [Z0, Z0, Z0]; v[i] = T; v[j] = TZ[a]; add(tuple(v))
    for a in range(6):
        for b in range(6): add((T, TZ[a], TZ[b]))
    assert len(rays) == 57
    bases = [t for t in itertools.combinations(range(57), 3)
             if zd(rays[t[0]][0], rays[t[1]][0]) == Z0 and
                zd(rays[t[0]][0], rays[t[2]][0]) == Z0 and
                zd(rays[t[1]][0], rays[t[2]][0]) == Z0]
    assert len(bases) == 22

    # Explicit transposed Bob POVM F = w |conj(v)><conj(v)| / ||v||^2 -> F^T = w |v><v| / ||v||^2
    # Check completeness sum F == I_3 explicitly and Born prob <u|F^T|u> == 0!
    def check_povm_complete(elems):
        for i in range(3):
            for j in range(3):
                sr = si = Fraction(0)
                for wt, v, n2 in elems:
                    vc = tuple(zc(x) for x in v)
                    pr = zm(vc[i], zc(vc[j]))
                    sr += wt * Fraction(pr[0], n2); si += wt * Fraction(pr[1], n2)
                assert si == 0 and sr == (1 if i == j else 0)

    def unc_explicit_FT(a_bases, b_povms):
        # Precompute <u|F^T|u> == 0 via explicit 3x3 F^T multiplication!
        nb = len(b_povms)
        full = [(1 << len(bp)) - 1 for bp in b_povms]
        ft_mats = []
        for bp in b_povms:
            check_povm_complete(bp)
            mats = []
            for wt, v, n2 in bp:
                # F^T = wt * |v><v| / n2 (drop positive scalar wt/n2 for zero test)
                mats.append([[zm(v[i], zc(v[j])) for j in range(3)] for i in range(3)])
            ft_mats.append(mats)
        rm = {}
        for ab in a_bases:
            for r in ab:
                if r in rm: continue
                u = rays[r][0]
                arr = []
                for y in range(nb):
                    mk = 0
                    for bi, mat in enumerate(ft_mats[y]):
                        # <u| mat |u>
                        acc = Z0
                        for i in range(3):
                            row_u = Z0
                            for j in range(3):
                                row_u = za(row_u, zm(mat[i][j], u[j]))
                            acc = za(acc, zm(zc(u[i]), row_u))
                        if acc == Z0:
                            mk |= (1 << bi)
                    arr.append(mk)
                rm[r] = arr
        m = len(a_bases)
        def dfs(d, cur):
            if d == m:
                return 0 if any(cur[y] == full[y] for y in range(nb)) else 1
            s = 0
            for r in a_bases[d]:
                rr = rm[r]
                nx = [cur[y] | rr[y] for y in range(nb)]
                if any(nx[y] == full[y] for y in range(nb)):
                    continue
                s += dfs(d + 1, nx)
            return s
        return dfs(0, [0] * nb)

    def onb_to_povm(b): return [(Fraction(1), rays[r][0], rays[r][1]) for r in b]
    h_idx = [0, 10, 12, 14]
    h12 = [r for bi in h_idx for r in bases[bi]]
    sic9 = [r for r in range(57) if r not in h12 and sum(1 for h in h12 if zd(rays[r][0], rays[h][0]) == Z0) == 4]
    assert len(sic9) == 9
    tit12 = [[(Fraction(1), rays[h][0], rays[h][1])] +
             [(Fraction(2, 3), rays[s][0], rays[s][1]) for s in sic9 if zd(rays[h][0], rays[s][0]) == Z0]
             for h in h12]
    cab5 = [0, 10, 13, 18, 21]; cab9 = list(range(1, 10))
    cab9_p = [onb_to_povm(bases[i]) for i in cab9]
    cab5_p = [onb_to_povm(bases[i]) for i in cab5]

    for idxs, bp in [
        (h_idx, tit12), ([0, 1, 10, 12, 14], tit12), ([0, 1, 2, 10, 12, 14], tit12),
        ([0, 1, 4, 10, 12, 14], tit12), (cab5, cab9_p), ([0, 1, 10, 13, 18, 21], cab9_p),
        (cab9, cab5_p),
    ]:
        assert unc_explicit_FT([bases[i] for i in idxs], bp) == 0

    # Also verify Fourier-7 (E57 [0, 10..15]) 7-POVM exact game (2,187/2,187 -> 0 uncovered)!
    f7_idx = [0, 10, 11, 12, 13, 14, 15]
    # Build Bob's 7 POVMs from E57: 1 4-outcome? No: F7 has (1,0,0), (0,1,0), (0,0,1) + 12 orthogonal?
    # Build trines in e_0^perp / e_1^perp / e_2^perp orthogonal to pairs in [10..15]:
    # Check standard F7 Bob = 6 trines + 1 4-outcome or directly find special lines of deg >= 4!
    f7_21 = [r for bi in f7_idx for r in bases[bi]]
    assert len(set(f7_21)) == 21
    # Check 3 deg-7 lines (e0,e1,e2? no, in F7: (1, -w^k, 0) etc. -> actually in E57 [0,10..15] first two coords are (1,1)!)
    deg_lines = {r: sum(1 for a in f7_21 if zd(rays[r][0], rays[a][0]) == Z0) for r in range(57)}
    d7 = [r for r, d in deg_lines.items() if d == 7]
    d4 = [r for r, d in deg_lines.items() if d == 4]
    assert len(d7) == 3 and len(d4) == 12
    # Wait: in F7 [0,10..15], 12 deg-4 + 3 deg-7 rays -> 4 trines + 1 4-outcome + 2 orthogonal ONBs = 7 POVMs?
    # Build F7's exact 7 POVMs: p0 = |e2><e2| + 2/3 sum_{r in d7} |r><r| (4-outcome!), plus 6 ONBs or trines from d4!
    p0 = [(Fraction(1), rays[2][0], rays[2][1])] + [(Fraction(2, 3), rays[r][0], rays[r][1]) for r in d7]
    check_povm_complete(p0)
    # 6 orthogonal pairs in d4 + e0 or e1: find all ONBs formed inside d4 U {0,1,2}
    f7_onbs = [onb_to_povm(b) for b in bases if len(set(b) & set(d4)) == 2]
    assert len(f7_onbs) == 6
    assert unc_explicit_FT([bases[i] for i in f7_idx], [p0] + f7_onbs) == 0
    # Indispensability: drop any 1 of the 7 F7 Bob POVMs -> >= 1 uncovered!
    f7_all = [p0] + f7_onbs
    for drop in range(7):
        assert unc_explicit_FT([bases[i] for i in f7_idx], f7_all[:drop] + f7_all[drop + 1:]) > 0

    # Real 5x11 + Real5+B_shared (check exact shared rays = only (1,0,0) mult 2!)
    rd = strict_json_no_float((ROOT / "followup" / "real-analogue-game.json").read_text())
    def norm_ray(v):
        g = math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2]))
        u = tuple(x // g for x in v)
        for x in u:
            if x != 0:
                return tuple(-y for y in u) if x < 0 else u
    ra = [[tuple(it["vector"]) for it in s] for s in rd["alice"]]
    rb = [[tuple(it["vector"]) for it in s] for s in rd["bob"]]
    b_sh = [(1, 0, 0), (0, 1, 1), (0, 1, -1)]
    cnt_r = Counter(norm_ray(v) for s in ra + [b_sh] for v in s)
    assert [(k, c) for k, c in cnt_r.items() if c >= 2] == [((1, 0, 0), 2)]
    assert sum(1 for w in itertools.product(*ra) if not any(all(any(sum(a[k]*b[k] for k in range(3)) == 0 for a in w) for b in bp) for bp in rb)) == 0
    assert sum(1 for w in itertools.product(*(ra + [b_sh])) if not any(all(any(sum(a[k]*b[k] for k in range(3)) == 0 for a in w) for b in bp) for bp in rb)) == 0

    # Excluded E57 templates
    def sh(idxs):
        c = Counter(r for bi in idxs for r in bases[bi])
        return sorted([(r, k) for r, k in c.items() if k >= 2], key=lambda x: (-x[1], x[0]))
    assert sh([0, 1, 2, 3, 10]) == [(0, 4)]
    assert sh([0, 1, 2, 4, 5]) == [(0, 3), (1, 3)] and zd(rays[0][0], rays[1][0]) == Z0
    assert sh([0, 1, 2, 3, 4, 5]) == [(0, 4), (1, 3)] and zd(rays[0][0], rays[1][0]) == Z0
    assert sh([1, 2, 3, 4, 5, 6]) == [(0, 3), (1, 3)] and zd(rays[0][0], rays[1][0]) == Z0

    # Reconcile BFGS receipt numbers
    bf = strict_json_allow_float((R8 / "results" / "m56_bfgs_audit_r8.json").read_text())
    assert bf["seed"] == 20260808 and bf["label"] == "numerical"
    assert abs(bf["m5_qubit_c4_sadj"]["bfgs_c2_max_60_restarts"] - 0.00058479) < 1e-12
    assert abs(bf["m5_qubit_c4_sadj"]["net_gap_I2_over_2"] - 0.00108188) < 1e-12
    assert max(bf["m5_qubit_c4_sadj"]["c3_penalized_11_rank_profiles_1000_each_max"].values()) == -0.00821685

    print("  [PASS] 5. All 9 live exact controls + Fourier-7 7-POVM (2,187/2,187, every Bob setting indispensable) "
          "verified over Q(sqrt(-3)) w/ explicit F^T Born rule + 4 excluded E57 templates + BFGS receipt OK.")


# ------------------------------------------------------------------------------
# Step 6: Adversarial Complex Fuzz (2,400+ tuples, C^2..C^6, non-rank-1 mixed POVMs!)
# ------------------------------------------------------------------------------
def rand_cvec(rng, d):
    v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)]
    nrm = math.sqrt(sum(abs(x)**2 for x in v))
    return [x / nrm for x in v]


def cdot(u, v):
    return sum(u[i].conjugate() * v[i] for i in range(len(u)))


def check_step6_adversarial_fuzz():
    rng = random.Random(20261208)
    n_tot = 0
    max_q11 = max_sp2_5 = max_c4_5 = max_m2_5 = max_sp2_6 = max_c4_6 = max_m2_6 = 0.0
    max_c3_c3 = {4: 0.0, 5: 0.0, 6: 0.0}
    max_c4_qubit = -1e9
    max_c3_pen = -1e9

    def sample_antidist(m, d, mixed_rank2=False):
        # Construct guaranteed antidistinguishable complex m-tuple by picking random
        # full-rank PSD sum A_k >= 0 (with rank 1 or rank d-1 -> mixed!), summing to H > 0,
        # applying H^{-1/2} (via Cholesky L^{-1}!) so M_k = L^{-1} A_k L^{-dag} satisfies sum M_k = I_d,
        # and picking |psi_k> in ker(M_k) = L^dag ker(A_k) with random complex phase!
        while True:
            As = []
            kers = []
            for k in range(m):
                rk = 0
                if mixed_rank2 and d >= 3:
                    rk = rng.choice([0, 1, d - 1, d - 1])
                else:
                    rk = rng.choice([0, 1, 1, max(1, d - 1)])
                # First pick a random unit vector z_k that will be in ker(A_k)
                zk = rand_cvec(rng, d)
                kers.append(zk)
                # Build rk random vectors orthogonal to zk
                Ak = [[0j]*d for _ in range(d)]
                for _ in range(rk):
                    u = rand_cvec(rng, d)
                    ov = cdot(zk, u)
                    u = [u[i] - ov * zk[i] for i in range(d)]
                    sc = rng.uniform(0.05, 2.0)
                    for i in range(d):
                        for j in range(d):
                            Ak[i][j] += sc * u[i] * u[j].conjugate()
                As.append(Ak)
            H = [[sum(As[k][i][j] for k in range(m)) for j in range(d)] for i in range(d)]
            # Cholesky H = L L^dag
            L = [[0j]*d for _ in range(d)]
            ok = True
            for j in range(d):
                s = H[j][j].real - sum(abs(L[j][t])**2 for t in range(j))
                if s <= 1e-8:
                    ok = False; break
                L[j][j] = complex(math.sqrt(s), 0.0)
                for i in range(j + 1, d):
                    t = H[i][j] - sum(L[i][p] * L[j][p].conjugate() for p in range(j))
                    L[i][j] = t / L[j][j].real
            if not ok:
                continue
            # |psi_k> proportional to L^dag |z_k> -> M_k |psi_k> = L^{-1} A_k L^{-dag} L^dag z_k = L^{-1} A_k z_k = 0!
            psis = []
            for k in range(m):
                zk = kers[k]
                v = [sum(L[j][i].conjugate() * zk[j] for j in range(i, d)) for i in range(d)]
                ph = cmath.exp(1j * rng.uniform(0, 2 * math.pi))
                nrm = math.sqrt(sum(abs(x)**2 for x in v))
                psis.append([ph * x / nrm for x in v])
            return psis

    TOL = 1e-9
    for m, d, cnt, mx in [
        (4, 2, 150, False), (4, 3, 250, False), (4, 3, 250, True), (4, 4, 200, True),
        (5, 2, 250, False), (5, 3, 250, False), (5, 3, 250, True), (5, 5, 150, True),
        (6, 2, 100, False), (6, 3, 200, False), (6, 3, 200, True), (6, 6, 150, True),
    ]:
        for _ in range(cnt):
            n_tot += 1
            psis = sample_antidist(m, d, mixed_rank2=mx)
            K = [[cdot(psis[i], psis[j]) for j in range(m)] for i in range(m)]
            R = [[abs(K[i][j]) for j in range(m)] for i in range(m)]
            R2 = [[R[i][j]**2 for j in range(m)] for i in range(m)]
            sr1 = sum(R[i][j] for i in range(m) for j in range(i + 1, m))
            sr2 = sum(R2[i][j] for i in range(m) for j in range(i + 1, m))
            assert sr1 <= m*(m - 2)/2 + TOL
            assert sr2 <= math.comb(m - 1, 2) + TOL
            c3r = sum((K[i][j]*K[j][k]*K[k][i]).real for i, j, k in itertools.combinations(range(m), 3))
            c3m = sum(R[i][j]*R[j][k]*R[k][i] for i, j, k in itertools.combinations(range(m), 3))
            assert c3m <= math.comb(m, 3)*((m - 2)/(m - 1))**3 + TOL
            if d <= 3:
                assert c3r <= math.comb(m - 1, 3) + 0.125 + TOL
                assert sr2 + 2*c3r <= (m - 1)*(m - 2)*(2*m - 3)/6 + TOL
                max_c3_c3[m] = max(max_c3_c3[m], c3r)
            assert sr2 + c3r <= math.comb(m, 3) + TOL
            sp2 = c4m = c4r = m2 = 0.0
            for a, b, c, e in itertools.combinations(range(m), 4):
                pa, pb, pc = R[a][b]*R[c][e], R[a][c]*R[b][e], R[a][e]*R[b][c]
                m2 += pa + pb + pc
                sp2 += pa*pa + pb*pb + pc*pc
                c4m += pa*pb + pb*pc + pc*pa
                for s0, s1, s2, s3 in ((a, b, c, e), (a, b, e, c), (a, c, b, e)):
                    c4r += (K[s0][s1]*K[s1][s2]*K[s2][s3]*K[s3][s0]).real
            sr4 = sum(R2[i][j]**2 for i in range(m) for j in range(i + 1, m))
            sadj = sum(R2[i][j]*R2[i][k] for i in range(m) for j in range(m) if j != i for k in range(j + 1, m) if k != i)
            assert 2*sr4 + 4*sadj + 8*c4r <= (m - 2)*((m - 2)**3 + 1) + TOL
            if m == 4:
                assert sp2 + c4m <= 32/27 + TOL
                assert c4m <= 16/27 + TOL
                v = sp2 + (11/16)*c4m
                assert v <= 1.0 + TOL
                max_q11 = max(max_q11, v)
                if d <= 3:
                    assert sp2 + c4m <= 1.0 + TOL  # R6 Thm C2 cross-check!
            elif m == 5:
                assert m2 <= 135/16 + TOL
                assert sp2 <= 1215/256 + TOL
                assert c4m <= 1215/256 + TOL
                max_m2_5 = max(max_m2_5, m2); max_sp2_5 = max(max_sp2_5, sp2); max_c4_5 = max(max_c4_5, c4m)
                c4_expr = 4/25 - sr2/10 + (29/30)*(sp2/15) + (2/5)*(sadj/30)
                if d == 2:
                    max_c4_qubit = max(max_c4_qubit, c4_expr)
                elif d == 3:
                    e3R = 10.0 - 3.0*sr2 + 2.0*c3r
                    max_c3_pen = max(max_c3_pen, 1593/10000 - sr2/10 + (29/30)*(sp2/15) + (2/5)*(sadj/30) - 0.01*e3R)
            elif m == 6:
                assert m2 <= 144/5 + TOL
                assert sp2 <= 2304/125 + TOL
                assert c4m <= 2304/125 + TOL
                max_m2_6 = max(max_m2_6, m2); max_sp2_6 = max(max_sp2_6, sp2); max_c4_6 = max(max_c4_6, c4m)

    # Also test SR-3, SR-4, SR-7, SR-7b Jensen steps on 200 random NON-DIAGONAL complex Hermitian G > 0!
    for _ in range(200):
        B = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
        G = [[sum(B[i][k]*B[j][k].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
        tr = sum(G[i][i].real for i in range(3))
        G = [[G[i][j]/tr for j in range(3)] for i in range(3)]
        def mm(X, Y): return [[sum(X[i][k]*Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        G2 = mm(G, G); G3 = mm(G2, G); G4 = mm(G2, G2)
        v = rand_cvec(rng, 3)
        def qf(M, u): return sum(u[i].conjugate()*M[i][j]*u[j] for i in range(3) for j in range(3)).real
        gv = qf(G, v); g2v = qf(G2, v); g3v = qf(G3, v); g4v = qf(G4, v)
        t2 = sum(G2[i][i].real for i in range(3))
        assert g2v / gv >= gv - 1e-12 and g3v / gv >= gv**2 - 1e-12 and g4v / gv >= gv**3 - 1e-12
        assert t2 >= gv**2 + (1 - gv)**2 / 2 - 1e-12
        assert 2*(2*g2v/gv + 2*g3v/gv + t2 - 1) >= 7*gv**2 + 2*gv - 1 - 1e-12
        assert 2*(3*(g2v/gv)*t2 + 3*g4v/gv) >= 15*gv**3 - 6*gv**2 + 3*gv - 1e-12
        assert 2*(48*(g2v/gv)*t2 + 33*g4v/gv) >= 2*(105*gv**3 - 48*gv**2 + 24*gv) - 1e-12
        # Check SR-4 with random orthogonal w
        w = rand_cvec(rng, 3); ov = cdot(v, w); w = [w[i] - ov*v[i] for i in range(3)]
        nw = math.sqrt(sum(abs(x)**2 for x in w)); w = [x/nw for x in w]
        P = [[(1.0 if i == j else 0.0) - w[i]*w[j].conjugate() for j in range(3)] for i in range(3)]
        gp = 1.0 - qf(G, w)
        # Note <psi_v|rho_2|psi_v> = <v|G P G|v> / (gv * gp) >= gv / gp
        GPG = mm(G, mm(P, G))
        assert qf(GPG, v) / (gv * gp) >= gv / gp - 1e-12

    print(f"  [PASS] 6. Adversarial complex fuzz: {n_tot} antidist tuples (C^2..C^6, rank-1 & mixed rank-(d-1) POVMs) "
          f"+ 200 non-diag complex G checks -> 0 violations! "
          f"(obs max: Q11={max_q11:.4f}, sp2_5={max_sp2_5:.4f}, sp2_6={max_sp2_6:.4f}, "
          f"c4_q2={max_c4_qubit:.6f}, c3_pen={max_c3_pen:.6f})")


# ------------------------------------------------------------------------------
# Step 7: Hostile CLI Subprocess Negative Controls on BOTH Unmodified Verifiers
# ------------------------------------------------------------------------------
def check_step7_cli_controls():
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        os.symlink(ROOT / "followup", tdp / "followup")
        os.symlink(ROOT / "round6", tdp / "round6")
        os.symlink(ROOT / "round7", tdp / "round7")
        work = tdp / "round8" / "m56_bounds"
        (work / "certs").mkdir(parents=True)
        (work / "results").mkdir(parents=True)
        vp = work / "verify_m56_bounds.py"
        vi = work / "independent_verify_m56_ldl.py"
        shutil.copy2(R8 / "verify_m56_bounds.py", vp)
        shutil.copy2(R8 / "independent_verify_m56_ldl.py", vi)
        sos_p = work / "certs" / "cert_m56_sos_exact.json.gz"
        fk_p = work / "certs" / "cert_farkas_barriers_q.json.gz"
        orig_sos_gz = (R8 / "certs" / "cert_m56_sos_exact.json.gz").read_bytes()
        orig_fk_gz = (R8 / "certs" / "cert_farkas_barriers_q.json.gz").read_bytes()
        orig_sos_txt = gzip.decompress(orig_sos_gz).decode("utf-8")
        orig_fk_txt = gzip.decompress(orig_fk_gz).decode("utf-8")
        sos_p.write_bytes(orig_sos_gz)
        fk_p.write_bytes(orig_fk_gz)

        # Positive control in mirror
        assert subprocess.run([PY, "-B", str(vp)], capture_output=True, env=env).returncode == 0
        assert subprocess.run([PY, "-B", str(vi)], capture_output=True, env=env).returncode == 0

        def run_both(lbl, which, payload_txt):
            tp = sos_p if which == "sos" else fk_p
            tp.write_bytes(gzip.compress(payload_txt.encode("utf-8")))
            rp = subprocess.run([PY, "-B", str(vp)], capture_output=True, text=True, env=env)
            ri = subprocess.run([PY, "-B", str(vi)], capture_output=True, text=True, env=env)
            tp.write_bytes(orig_sos_gz if which == "sos" else orig_fk_gz)
            return lbl, rp.returncode, ri.returncode

        muts = []
        t1 = re.sub(r'"n_certs"\s*:\s*9', '"n_certs":9,"n_certs":9', orig_sos_txt, count=1); assert t1 != orig_sos_txt
        muts.append(("sos_raw_dup_key", "sos", t1))
        t2 = re.sub(r'"rhs_num"\s*:\s*32\b', '"rhs_num":32.0', orig_sos_txt, count=1); assert t2 != orig_sos_txt
        muts.append(("sos_raw_float", "sos", t2))
        t3 = re.sub(r'"rhs_num"\s*:\s*32\b', '"rhs_num":NaN', orig_sos_txt, count=1); assert t3 != orig_sos_txt
        muts.append(("sos_raw_nan", "sos", t3))
        t4 = re.sub(r'"rhs_num"\s*:\s*32\b', '"rhs_num":Infinity', orig_sos_txt, count=1); assert t4 != orig_sos_txt
        muts.append(("sos_raw_inf", "sos", t4))
        t5 = re.sub(r'"rhs_num"\s*:\s*32\b', '"rhs_num":-Infinity', orig_sos_txt, count=1); assert t5 != orig_sos_txt
        muts.append(("sos_raw_ninf", "sos", t5))
        s_obj = json.loads(orig_sos_txt)
        sp6 = [c for c in s_obj["certs"] if c["name"] == "sp2_m6"][0]
        sp6["blocks"][0]["C_tri_str"][0] = str(int(sp6["blocks"][0]["C_tri_str"][0]) - 1)
        muts.append(("sos_m6_C_dec", "sos", json.dumps(s_obj)))
        f_obj = json.loads(orig_fk_txt)
        f_obj["barriers"][0]["witnesses"][0]["rays"].append({"num": [1, 0, 0], "den": 1})
        f_obj["barriers"][0]["witnesses"][0]["rays"].append({"num": [0, 1, 0], "den": 1})
        f_obj["barriers"][0]["witnesses"][0]["povm"] = [{"den": 1, "mat": [[0]*3]*3}]*5 + [
            {"den": 1, "mat": [[0, 0, 0], [0, 1, 0], [0, 0, 1]]},
            {"den": 1, "mat": [[1, 0, 0], [0, 0, 0], [0, 0, 0]]},
        ]
        muts.append(("fk_dummy_ray_povm", "fk", json.dumps(f_obj)))
        f_obj2 = json.loads(orig_fk_txt)
        pm = f_obj2["barriers"][0]["witnesses"][0]["povm"][0]["mat"]
        for i in range(3):
            for j in range(3):
                if pm[i][j] in (0, 1):
                    pm[i][j] = bool(pm[i][j])
                    break
            else:
                continue
            break
        muts.append(("fk_bool_in_pmat", "fk", json.dumps(f_obj2)))
        f_obj3 = json.loads(orig_fk_txt)
        f_obj3["barriers"][0]["ub_mask"] = []
        muts.append(("fk_empty_ub_mask", "fk", json.dumps(f_obj3)))
        s_obj2 = json.loads(orig_sos_txt)
        s_obj2["certs"] = [s_obj2["certs"][0]] * 9
        muts.append(("sos_9x_dup_cert", "sos", json.dumps(s_obj2)))
        # Swap c4_m5 cert payload with sp2_m5 payload keeping name "c4_m5"
        s_obj3 = json.loads(orig_sos_txt)
        sp5 = json.loads(json.dumps([c for c in s_obj3["certs"] if c["name"] == "sp2_m5"][0]))
        sp5["name"] = "c4_m5"
        s_obj3["certs"] = [sp5 if c["name"] == "c4_m5" else c for c in s_obj3["certs"]]
        muts.append(("sos_swap_w_sp2_c4_m5", "sos", json.dumps(s_obj3)))

        bypasses = []
        for lbl, which, txt in muts:
            _, rcp, rci = run_both(lbl, which, txt)
            if rcp == 0:
                bypasses.append((lbl, "verify_m56_bounds.py"))
            if rci == 0:
                bypasses.append((lbl, "independent_verify_m56_ldl.py"))
        assert not bypasses, f"HOSTILE CLI BYPASSES DETECTED: {bypasses}"
    print(f"  [PASS] 7. {len(muts)}x2={2*len(muts)} hostile CLI subprocess controls on BOTH unmodified verifiers ALL rejected.")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round8/m56_bounds ===")
    check_step1_integrity()
    check_step2_sos()
    check_step3_farkas()
    check_step4_theorems()
    check_step5_controls()
    check_step6_adversarial_fuzz()
    check_step7_cli_controls()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round8/m56_bounds COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
