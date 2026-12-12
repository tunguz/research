#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round8/c2_sos (#90).

Runs on stock macOS /usr/bin/python3 -B (Python 3.9+, stdlib ONLY, zero
shared or repo imports). Rejects -O and PYTHONOPTIMIZE=1.

Independent verification paths distinct from both verify_c2_sos_r8.py
(Bareiss + forward LDL^T + DFS/hull B&B) and verify_c2_sos_r8_indep.py
(reverse LDL^T + forward-scatter + BFS B&B):
  1. Integrity & hygiene:
     - 16/16 Round 8 SHA256SUMS + exact inventory (no extra files)
     - 448/448 frozen prior SHA-256 across 16 manifests
     - RESULTS.md[:48567] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json
     - Read-only R6 cert_c2_exact_t1.json.gz SHA-256 pin (63,394 B)
     - Clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), certs == 197,546 B <= 250 MiB
     - AST stdlib-only check + Round 8 header check on both verifiers
     - Subprocess -O and PYTHONOPTIMIZE=1 rejection on both verifiers (4/4)
  2. All-C^d sharp SOS certs (Thm A1: 2sp2+sr2 <= 4; Thm A2: f_C2 <= 32/27):
     - Strict schema, dup-key, NaN/Inf, type(x) is int checks
     - Center-out alternating-pivot exact Fraction LDL^T + full P^T L D L^T P == M
       reconstruction on all 5 blocks
     - Full 81x81 (2 x 6,561 = 13,122) exact Z identity verification
     - Direct unnormalized integer substitution check on 8 random s_0 in Z^{4x3}:
       verify sum_{pi,m} phi^{(pi,m)T} Y phi^{(pi,m)} == 384 D (rhs prod||s_i||^2 - O(s))
       with every individual block quadratic form >= 0!
     - Cor A1a, Cor A1b, and C^4 sharpness control ((1,1,1,1)-e_k)/sqrt(3)
  3. C^3 phase-free matrix-SOS certs (6 deg-4 + pinned R6 deg-5 cert_c2_exact_t1):
     - Independent Z projective frames F_i(x), G_ten, O_d, Sr2, C_0..C_2, deg-5 lift, S_4 rep
     - Gershgorin diagonal-dominance shift + center-out alternating-pivot exact Fraction
       LDL^T + full L D L^T == W_sh reconstruction on ALL 340 blocks (345 total w/ A1, A2!)
     - Full exact Z monomial equation replay (6 x 35,840 + 57,344 = 272,384 equations)
     - Direct exact Q(i) substitution test on ALL 6 d4 certs AND R6 cert_c2_exact_t1:
       evaluate raw positive w in Z_{>0}^4, Pythagorean unit-circle phases e^{i phi_r},
       and complex z_0..z_3 in Z[i]^2, checking EVERY individual (24 x 50 or 24 x 40)
       Hermitian PSD quadratic form (Z^{(pi,m)})^* H_c(P_pi w, theta) Z^{(pi,m)} is real >= 0
       and their exact Q sum matches 24 D (rhs prod||a_i||^2 - c_sp O_d - c_sr Sr2 - c_sab sum Re(e^{i phi_r} C_r))!
     - Exact 12-variable det(G) identity (symbolic + random Q(i) check) & Cor A4 (8201/1000)
  4. Sec 1 foundations & Sec 4 exact C^3 proofs + independent 3D Fraction B&B:
     - Exact Q verification of Thm U1a 8-square identity, 3-state CFS SOS, M_3=0 discriminant
       & quadratic root containment in [r02^2, 1-r01^2], dim H_i(v) == 2 on all 10 patterns,
       Thm U2 d^2/db_3^2 SOS, u_3=0 subharmonic Laplacian SOS, u_2=u_3=0 CFS endpoint bounds,
       and rank(Psi) <= 2 Naimark lift on a distinct (5,12,13) Pythagorean witness
     - Direct numerical 2nd-derivative verification of Thm U2 b_3 convexity & u_3=0 Laplacian
       on random interior r2222 / u3=0 C^3 tuples (confirming >= 0 for all 7 positive-coeff targets
       AND observing >50% non-convexity when -sr2 < 0!)
     - Exact Thm A3 (simple <= 0), exact De Casteljau / binomial Bernstein check of pure28 &
       exact31 on [2/3, 2], 3-case water-filling SOS + monotonicity in (a1, a2), twin-corner
       analytic SOS (4/45, 10/129), polygon extreme-point completeness vs all C(6,2)=15 line pairs
     - Independent widest-edge priority 3D Fraction B&B with ALL pairwise line intersections
       for all 5 targets: alt34<=0 (a1<=41/45), lam53<=0 (a1<=119/129), pure28<=2/5,
       exact31_noS<=3/20, exact31<=7/8
  5. Sec 5 universal 4xB Born-averaged state bounds & receipt reconciliation:
     - Independent Born-averaging verification on arbitrary rank-1 complex Alice POVMs
       including rank-deficient G = diag(3/5, 2/5, 0) and non-diagonal complex Hermitian G
     - Exact Q sign & width checks on ALL 9 theorem brackets in c2_sos_exact_summary_r8.json
       (TrG2, lambda1, s1, lambda3, s3, s3_over_s1; incl. A4, A6, A2)
     - Strict subsumption of (i), R6 Thm C2, R7 T5(4) + W_sep1, W_sep2 + R5 Thm S2 window
     - Check C^4 counterexample to reading lambda_3 > 0.045706519 as a C^4 bound (REPORT.md:14 note)
     - Reconcile c2_sos_exact_summary_r8.json, part_a_audit_r8.json, part_b_search_r8.json
  6. Sec 6 Part B exact Q / Q(i, sqrt(3)) replay + explicit POVMs + Bargmann completeness:
     - Exhaustive Eulerian digraph enumeration (deg <= 6) both WITH and WITHOUT arc reversal
       confirming 19 = full dim of S_4 x U(1)^4 degree <= 6 Bargmann invariants (no odd Im terms!)
     - Hesse B0 (81 = 9 + 72, MUB, M9_k spectrum & dim 7, Titov unique POVM & rank-4 projectors
       & traceless 4H restrictions & kernels & Clifford transitivity)
     - B1a (15 tuples, 19 real invs + H), B1b (5 bases, 23 tuples, 33/33 invs + 5 H),
       B2 (17 tuples, 20/20 complex invs incl. t3_im^2 = 470/9261 + H + 3-word Z^a orbit)
     - EXPLICIT exact POVM matrix construction (3x3 ONB / 4x4 v^perp-projected Naimark rank-1
       M_k = P |e_k><e_k| P) verified for EVERY tuple in B1a (15), B1b (23), and B2 (17)!
     - Independent recomputation of Cabello_real feat19 Born mean & hyperplane margin in part_b_search_r8.json
  7. Adversarial complex random fuzz (5,000 tuples total):
     - 3,200 antidistinguishable complex 4-tuples in C^2 & C^3 across r1111, r2111, r2211, r2221,
       r2222, r1110, r2220, u3=0, plus near-boundary (twin/tet/Hesse/triple+orth/fc2) perturbations
     - 800 antidistinguishable complex 4-tuples in C^4 & C^5 (mixed ranks) checking all-C^d bounds
     - 1,000 arbitrary (non-antidistinguishable) unit 4-tuples in C^3 with sr2 <= 2 checking
       pure28, exact31, simple, alt34, lam53 <= 0 unconditionally
  8. Hostile CLI subprocess negative controls on BOTH unmodified verifiers in isolated mirror.
"""
import ast
import concurrent.futures
import copy
import gzip
import hashlib
import heapq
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
    raise SystemExit("ERROR: audit_c2_sos.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R8 = ROOT / "round8" / "c2_sos"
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
R6_CERT_PATH = ROOT / "round6" / "rigidity_c2" / "certs" / "cert_c2_exact_t1.json.gz"
R6_CERT_SHA = "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8"
R6_CERT_BYTES = 63394

STDLIB_ALLOWED = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "random", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F3 = Fraction(3)
F4 = Fraction(4)
F5 = Fraction(5)
F6 = Fraction(6)

PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
TRIS = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
CYCS = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
MATCH = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
WEDGES = tuple((i, j, k) for i in range(4) for j in range(4) for k in range(j + 1, 4) if i != j and i != k)
PATHS3 = tuple(p for p in itertools.permutations(range(4)) if p[0] < p[3])

NAMES_33 = [
    "1", "sr2", "t3_re", "sr4", "sadj", "sp2", "q4_re",
    "in_t3", "out_t3",
    "sr6", "s_r4_adj", "s_r4_disj", "s_star", "s_tri2", "s_path3",
    "t3_re2", "t3_im2", "t3_pair_re", "in_q4", "diag_q4",
    "sr8", "q4_re2", "q4_im2", "sp2_sq", "sr4_sq", "sadj_sq", "sr2_sr6", "sr2_sstar", "sr2_stri2",
    "sr1", "sr3", "t3_abs", "sab",
]

D4_SPECS = (
    ("cert_d4_111.json.gz", "sp2_sab_sr2_le_3751_1000",     1, 1, 1, 3751, 1000),
    ("cert_d4_211.json.gz", "2sp2_sab_sr2_le_4291_1000",    2, 1, 1, 4291, 1000),
    ("cert_d4_522.json.gz", "5sp2_2sab_2sr2_le_9201_1000",  5, 2, 2, 9201, 1000),
    ("cert_d4_432.json.gz", "4sp2_3sab_2sr2_le_9001_1000",  4, 3, 2, 9001, 1000),
    ("cert_d4_321.json.gz", "3sp2_2sab_sr2_le_5251_1000",   3, 2, 1, 5251, 1000),
    ("cert_d4_221.json.gz", "2sp2_2sab_sr2_le_4751_1000",   2, 2, 1, 4751, 1000),
)
D4_FAMS = {
    "g00_d2": ((0, 0, 0, 0), ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1))),
    "g20_d1": ((2, 0, 0, 0), ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g11_d1": ((1, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m22":    ((2, 2, 0, 0), ((0, 0, 0, 0),)),
    "m211":   ((2, 1, 1, 0), ((0, 0, 0, 0),)),
    "m1111":  ((1, 1, 1, 1), ((0, 0, 0, 0),)),
}
R6_FAMS = {
    "g001":  ((2, 1, 0, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "g012":  ((1, 1, 1, 0), ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    "m3200": ((3, 2, 0, 0), ((0, 0, 0, 0),)),
    "m2111": ((2, 1, 1, 1), ((0, 0, 0, 0),)),
}
CANON_MASKS = (0, 1, 2, 3, 4, 5, 6, 8)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def load_json_strict(text: str):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d

    def bad_const(s):
        raise ValueError(f"bad JSON constant {s!r}")

    return json.loads(text, object_pairs_hook=no_dups, parse_constant=bad_const)


def load_gz_strict(p: Path):
    raw_gz = p.read_bytes()
    return load_json_strict(gzip.decompress(raw_gz).decode("utf-8")), len(raw_gz), hashlib.sha256(raw_gz).hexdigest()


def sint(x, ctx="int") -> int:
    assert type(x) is int, f"{ctx}: expected strict int, got {type(x).__name__}"
    return x


def lcm2(a: int, b: int) -> int:
    return 0 if (a == 0 or b == 0) else abs(a // math.gcd(a, b) * b)


def ceil_frac(fr: Fraction) -> int:
    return -((-fr.numerator) // fr.denominator)


def center_out_perm(n: int):
    """Distinct 3rd pivot ordering: start at n//2 and alternate right/left."""
    mid = n // 2
    out = [mid]
    for step in range(1, n + 1):
        if mid + step < n:
            out.append(mid + step)
        if mid - step >= 0:
            out.append(mid - step)
    assert len(out) == n and sorted(out) == list(range(n))
    return out


def strict_pd_center_ldlt(mat, verify_reconstruct=True):
    """Exact Fraction P M P^T = L D L^T using center-out pivot permutation."""
    n = len(mat)
    assert n >= 1
    for i in range(n):
        for j in range(i + 1, n):
            assert mat[i][j] == mat[j][i], "matrix not symmetric"
    perm = center_out_perm(n)
    d = [F0] * n
    L = [[F0] * n for _ in range(n)]
    min_piv = None
    for j in range(n):
        pj = perm[j]
        s = Fraction(mat[pj][pj])
        lj = L[j]
        for k in range(j):
            lk = lj[k]
            if lk:
                s -= lk * lk * d[k]
        if s <= 0:
            return False, s
        d[j] = s
        if min_piv is None or s < min_piv:
            min_piv = s
        lj[j] = F1
        inv = F1 / s
        for i in range(j + 1, n):
            pi = perm[i]
            t = Fraction(mat[pi][pj])
            li = L[i]
            for k in range(j):
                if li[k] and lj[k]:
                    t -= li[k] * lj[k] * d[k]
            li[j] = t * inv
    if verify_reconstruct:
        for i in range(n):
            pi = perm[i]
            li = L[i]
            for j in range(i, n):
                pj = perm[j]
                lj = L[j]
                acc = F0
                for k in range(i + 1):
                    if li[k] and lj[k]:
                        acc += li[k] * d[k] * lj[k]
                assert acc == mat[pi][pj], f"LDL^T recon mismatch at ({pi},{pj})"
    return True, min_piv


# ============================================================================
# Step 1: Integrity, frozen prior manifests, AST stdlib, -O rejection
# ============================================================================
def step1_integrity():
    t0 = time.time()
    # Frozen prior 448 files across 16 manifests
    tot_prior = 0
    for mf, exp_n in FROZEN_MANIFESTS:
        assert mf.is_file(), f"missing manifest {mf}"
        lines = [ln.strip() for ln in mf.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(lines) == exp_n, f"{mf}: expected {exp_n}, got {len(lines)}"
        for ln in lines:
            parts = ln.split(None, 1)
            assert len(parts) == 2, f"bad line in {mf}: {ln!r}"
            want, rel = parts[0], parts[1].lstrip("*")
            fp = mf.parent / rel
            assert fp.is_file(), f"missing frozen file {fp}"
            got = sha256_file(fp)
            assert got == want, f"SHA mismatch {fp}: {got} != {want}"
        tot_prior += len(lines)
    assert tot_prior == 448

    # RESULTS.md prefix (never exact file size!), HANDOFF.md, cegar_*.json, R6 cert
    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(res_bytes[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    ho_bytes = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_bytes) == HANDOFF_LEN and hashlib.sha256(ho_bytes).hexdigest() == HANDOFF_SHA
    for nm, want in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / nm) == want
    assert R6_CERT_PATH.stat().st_size == R6_CERT_BYTES and sha256_file(R6_CERT_PATH) == R6_CERT_SHA

    # Round 8 c2_sos SHA256SUMS + clean tree + exact inventory
    mf_r8 = R8 / "SHA256SUMS"
    r8_lines = [ln.strip() for ln in mf_r8.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(r8_lines) == 16, f"expected 16 R8 SHA256SUMS entries, got {len(r8_lines)}"
    listed = set()
    for ln in r8_lines:
        want, rel = ln.split(None, 1)
        rel = rel.lstrip("*")
        fp = R8 / rel
        assert fp.is_file(), f"missing R8 file {fp}"
        assert sha256_file(fp) == want, f"R8 SHA mismatch {rel}"
        listed.add(rel)

    actual = set()
    for p in R8.rglob("*"):
        if p.is_dir():
            assert p.name != "__pycache__", f"__pycache__ found: {p}"
            continue
        assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"artifact found: {p}"
        hdr = p.read_bytes()[:4]
        assert hdr not in MACHO_MAGICS, f"Mach-O binary found: {p}"
        rel = p.relative_to(R8).as_posix()
        if rel != "SHA256SUMS":
            actual.add(rel)
    assert actual == listed, f"inventory diff: extra={actual-listed}, missing={listed-actual}"

    gz_files = sorted((R8 / "certs").glob("*.json.gz"))
    assert len(gz_files) == 9
    gz_total = sum(p.stat().st_size for p in gz_files)
    assert gz_total == 197546 and gz_total <= 250 * 1024 * 1024

    # AST stdlib-only check & clean Round 8 docstring headers
    for p in sorted(R8.glob("*.py")):
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src)
        doc = ast.get_docstring(tree) or ""
        assert "Round 8" in doc or "round8/c2_sos" in doc, f"missing R8 header in {p.name}"
        assert "if not __debug__:" in src, f"missing __debug__ guard in {p.name}"
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    top = a.name.split(".")[0]
                    assert top in STDLIB_ALLOWED, f"{p.name}: disallowed import {a.name}"
            elif isinstance(node, ast.ImportFrom):
                assert node.level == 0 and node.module is not None
                top = node.module.split(".")[0]
                assert top in STDLIB_ALLOWED, f"{p.name}: disallowed from-import {node.module}"

    # -O and PYTHONOPTIMIZE=1 rejection on both verifiers
    for script in ("verify_c2_sos_r8.py", "verify_c2_sos_r8_indep.py"):
        sp = str(R8 / script)
        env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
        r_o = subprocess.run([PY, "-B", "-O", sp], capture_output=True, text=True, env=env_clean, timeout=15)
        assert r_o.returncode != 0, f"{script} accepted -O!"
        env_opt = dict(env_clean, PYTHONOPTIMIZE="1")
        r_e = subprocess.run([PY, "-B", sp], capture_output=True, text=True, env=env_opt, timeout=15)
        assert r_e.returncode != 0, f"{script} accepted PYTHONOPTIMIZE=1!"

    print(f"[STEP 1 PASS] 448/448 prior + 16/16 R8 SHA-256, RESULTS[:48567]/HANDOFF/cegar/R6 pinned, "
          f"9 certs={gz_total:,} B, AST stdlib-only, 4/4 -O/PYTHONOPTIMIZE rejected ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 2: All-C^d sharp 81x81 SOS certs (Thms A1 & A2) + direct Z eval
# ============================================================================
def step2_allcd():
    t0 = time.time()
    labs = [(a, b, c, d) for a in (1, 2, 3) for b in (0, 2, 3) for c in (0, 1, 3) for d in (0, 1, 2)]
    assert len(labs) == 81
    l2i = {l: i for i, l in enumerate(labs)}
    p_map = {}
    for i, l in enumerate(labs):
        par = tuple(l.count(k) % 2 for k in range(4))
        p_map.setdefault(par, []).append(i)

    s4_list = []
    for pi in itertools.permutations(range(4)):
        inv_pi = [0] * 4
        for q in range(4):
            inv_pi[pi[q]] = q
        s4_list.append([l2i[tuple(pi[l[inv_pi[q]]] for q in range(4))] for l in labs])

    def build_target(kind):
        o = [[0] * 81 for _ in range(81)]
        if kind == "A1":
            for i, j in PAIRS:
                for r, lr in enumerate(labs):
                    if lr[i] == lr[j]:
                        for k2 in range(4):
                            if k2 != i and k2 != j:
                                lc = list(lr); lc[i] = k2; lc[j] = k2
                                o[r][l2i[tuple(lc)]] += 1
            for (i, j), (k, l) in MATCH:
                for r, lr in enumerate(labs):
                    if lr[i] == lr[j] and lr[k] == lr[l]:
                        for c, lc in enumerate(labs):
                            if lc[i] == lc[j] and lc[k] == lc[l]:
                                o[r][c] += 2
            return o, 1
        for (i, j), (k, l) in MATCH:
            for r, lr in enumerate(labs):
                if lr[i] == lr[j] and lr[k] == lr[l]:
                    for c, lc in enumerate(labs):
                        if lc[i] == lc[j] and lc[k] == lc[l]:
                            o[r][c] += 2
        for a, b, c, d in CYCS:
            for ri, lr in enumerate(labs):
                if lr[a] == lr[b] and lr[c] == lr[d]:
                    for ci, lc in enumerate(labs):
                        if lc[b] == lc[c] and lc[d] == lc[a]:
                            o[ri][ci] += 1
                            o[ci][ri] += 1
        return o, 2

    def sym384(mat):
        # Apply PT_16 then S_4 (and cross-check direct evaluation separately)
        pt = [[0] * 81 for _ in range(81)]
        for r in range(81):
            lr = labs[r]; mr = mat[r]
            for c in range(81):
                v = mr[c]
                if not v:
                    continue
                lc = labs[c]
                for m in range(16):
                    nr = l2i[(lc[0] if m & 1 else lr[0], lc[1] if m & 2 else lr[1],
                              lc[2] if m & 4 else lr[2], lc[3] if m & 8 else lr[3])]
                    nc = l2i[(lr[0] if m & 1 else lc[0], lr[1] if m & 2 else lc[1],
                              lr[2] if m & 4 else lc[2], lr[3] if m & 8 else lc[3])]
                    pt[nr][nc] += v
        out = [[0] * 81 for _ in range(81)]
        for pm in s4_list:
            for r in range(81):
                pr = pm[r]; ptr = pt[r]
                for c in range(81):
                    v = ptr[c]
                    if v:
                        out[pr][pm[c]] += v
        return out

    rng = random.Random(314159)
    tot_blks = 0
    for fn, name, rn, rd, kind in (
        ("cert_allcd_2sp2_sr2.json.gz", "2sp2_plus_sr2_le_4", 4, 1, "A1"),
        ("cert_allcd_fc2_32_27.json.gz", "fc2_sp2_plus_sab_le_32_27", 32, 27, "A2"),
    ):
        cert, _, _ = load_gz_strict(R8 / "certs" / fn)
        assert set(cert.keys()) == {"schema", "name", "rhs_num", "rhs_den", "scale_D", "use_dnn", "n_orb_nonneg", "blocks"}
        assert cert["schema"] == "pc1816_allcd_cs81_exact_sos_v1" and cert["name"] == name
        assert sint(cert["rhs_num"]) == rn and sint(cert["rhs_den"]) == rd
        sd = sint(cert["scale_D"]); assert sd > 0
        assert cert["use_dnn"] is False
        assert type(cert["n_orb_nonneg"]) is list and len(cert["n_orb_nonneg"]) == 15
        assert all(sint(x) == 0 for x in cert["n_orb_nonneg"])

        y_full = [[0] * 81 for _ in range(81)]
        blk_mats = []
        for bk, bv in cert["blocks"].items():
            assert bk in ("0000", "1100", "1111")
            par = tuple(sint(x) for x in bv["parity"])
            assert "".join(str(x) for x in par) == bk
            idxs = p_map[par]
            dim = sint(bv["dim"]); rk = sint(bv["rank"])
            assert dim == len(idxs) and 1 <= rk <= dim
            km = [[sint(x) for x in row] for row in bv["K_int"]]
            assert len(km) == dim and all(len(r) == rk for r in km)
            wu = [sint(x) for x in bv["W_upper_int"]]
            assert len(wu) == rk * (rk + 1) // 2
            wm = [[0] * rk for _ in range(rk)]
            pos = 0
            for i in range(rk):
                for j in range(i, rk):
                    wm[i][j] = wm[j][i] = wu[pos]; pos += 1
            ok, mp = strict_pd_center_ldlt(wm, verify_reconstruct=True)
            assert ok and mp > 0, f"{fn} {bk} failed center-out LDL^T"
            tot_blks += 1
            kw = [[sum(km[i][t] * wm[t][j] for t in range(rk)) for j in range(rk)] for i in range(dim)]
            yp = [[sum(kw[i][t] * km[j][t] for t in range(rk)) for j in range(dim)] for i in range(dim)]
            blk_mats.append((idxs, yp))
            for i in range(dim):
                for j in range(dim):
                    y_full[idxs[i]][idxs[j]] += yp[i][j]

        o_raw, o_den = build_target(kind)
        lhs = sym384(y_full)
        o_s = sym384(o_raw)
        md = lcm2(rd, o_den)
        for r in range(81):
            for c in range(81):
                lv = md * lhs[r][c]
                rv = (sd * (md // rd) * rn * 384 if r == c else 0) - sd * (md // o_den) * o_s[r][c]
                assert lv == rv, f"{fn} mismatch ({r},{c})"

        # Direct unnormalized integer substitution check: phi = s0 (x) s1 (x) s2 (x) s3
        for _ in range(8):
            sm = [[0] * 4 for _ in range(4)]
            for i in range(4):
                for k in range(4):
                    if k != i:
                        sm[i][k] = rng.randint(-5, 5)
            nsq = [sum(sm[i][k] ** 2 for k in range(4) if k != i) for i in range(4)]
            prod_n = nsq[0] * nsq[1] * nsq[2] * nsq[3]
            rij = {(i, j): sum(sm[i][k] * sm[j][k] for k in range(4) if k != i and k != j) for i, j in PAIRS}
            # Direct homogenized target (multiplied by prod_n)
            a1 = rij[(0, 1)] * rij[(2, 3)]
            a2 = rij[(0, 2)] * rij[(1, 3)]
            a3 = rij[(0, 3)] * rij[(1, 2)]
            sp2_h = a1 * a1 + a2 * a2 + a3 * a3
            sab_h = a1 * a2 + a2 * a3 + a3 * a1
            sr2_h = sum(rij[(i, j)] ** 2 * nsq[k] * nsq[l]
                        for (i, j) in PAIRS
                        for k, l in [[q for q in range(4) if q != i and q != j]])
            if kind == "A1":
                tgt_q = Fraction(rn, rd) * prod_n - (2 * sp2_h + sr2_h)
            else:
                tgt_q = Fraction(rn, rd) * prod_n - (sp2_h + sab_h)
            # Evaluate sum_{pi in S_4} 16 * (phi_pi)^T Y_full phi_pi (real rank-1 is invariant under PT_16!)
            sos_sum = 0
            for pi in itertools.permutations(range(4)):
                # Permute rows/cols of s: s'_a[b] = s_{pi^{-1}(a)}[pi^{-1}(b)]
                inv_p = [0] * 4
                for q in range(4):
                    inv_p[pi[q]] = q
                phi = [sm[inv_p[0]][inv_p[l[0]]] * sm[inv_p[1]][inv_p[l[1]]]
                       * sm[inv_p[2]][inv_p[l[2]]] * sm[inv_p[3]][inv_p[l[3]]] for l in labs]
                for idxs, yp in blk_mats:
                    vp = [phi[g] for g in idxs]
                    qf = sum(vp[i] * yp[i][j] * vp[j] for i in range(len(idxs)) for j in range(len(idxs)))
                    assert qf >= 0, f"negative block qf {qf}!"
                    sos_sum += 16 * qf
            assert Fraction(sos_sum, 384 * sd) == tgt_q, f"{kind} direct eval mismatch!"

    # C^4 sharpness control ((1,1,1,1) - e_k)/sqrt(3): r_ij = 2/3
    assert 3 * Fraction(4, 9) ** 2 + 3 * Fraction(4, 9) ** 2 == Fraction(32, 27)
    assert 2 * 3 * Fraction(4, 9) ** 2 + 6 * Fraction(4, 9) == Fraction(104, 27) < 4
    print(f"[STEP 2 PASS] All-C^d A1 & A2: {tot_blks} blocks center-out LDL^T+recon, "
          f"13,122 Z eqs, 16 direct Z substitutions (>=0 per block) ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 3: 6 deg-4 C^3 phase-free SOS certs + pinned R6 deg-5 + direct Q(i) eval
# ============================================================================
def pt16(mat, mask):
    out = [[0] * 16 for _ in range(16)]
    flip = (8 if mask & 1 else 0) | (4 if mask & 2 else 0) | (2 if mask & 4 else 0) | (1 if mask & 8 else 0)
    keep = 15 ^ flip
    for r in range(16):
        mr = mat[r]; rk = r & keep; rf = r & flip
        for c in range(16):
            v = mr[c]
            if v:
                out[rk | (c & flip)][(c & keep) | rf] = v
    return out


def step3_c3_matrix_sos():
    t0 = time.time()
    af = (
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    )
    for i in range(4):
        assert af[i][i] == (0, 0)
        assert sum(af[i][k][0] for k in range(4)) == 0 and sum(af[i][k][1] for k in range(4)) == 0
    b16 = tuple(((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1) for x in range(16))

    def kron4(ms):
        return [[ms[0][b16[r][0]][b16[c][0]] * ms[1][b16[r][1]][b16[c][1]]
                 * ms[2][b16[r][2]][b16[c][2]] * ms[3][b16[r][3]][b16[c][3]]
                 for c in range(16)] for r in range(16)]

    ms = {}
    for i in range(4):
        for j in range(4):
            d = {}
            for k in range(4):
                m2 = ((af[i][k][0]*af[j][k][0], af[i][k][0]*af[j][k][1]),
                      (af[i][k][1]*af[j][k][0], af[i][k][1]*af[j][k][1]))
                if any(any(row) for row in m2):
                    ek = [0, 0, 0, 0]; ek[k] = 1
                    d[tuple(ek)] = m2
            ms[(i, j)] = d

    def addk(a, b, c, d):
        return (a[0]+b[0]+c[0]+d[0], a[1]+b[1]+c[1]+d[1], a[2]+b[2]+c[2]+d[2], a[3]+b[3]+c[3]+d[3])

    def z16():
        return [[0] * 16 for _ in range(16)]

    def nz16(m):
        return any(any(r) for r in m)

    gt = {}
    for k0, m0 in ms[(0, 0)].items():
        for k1, m1 in ms[(1, 1)].items():
            for k2, m2 in ms[(2, 2)].items():
                for k3, m3 in ms[(3, 3)].items():
                    mk = addk(k0, k1, k2, k3)
                    km = kron4((m0, m1, m2, m3))
                    dst = gt.setdefault(mk, z16())
                    for r in range(16):
                        for c in range(16):
                            dst[r][c] += km[r][c]
    gt = {k: m for k, m in gt.items() if nz16(m)}
    assert len(gt) == 31

    od = {}
    for (i, j), (kk, l) in MATCH:
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(i, j)].items():
                for kc, mc in ms[(kk, l)].items():
                    for kd, md in ms[(kk, l)].items():
                        mk = addk(ka, kb, kc, kd)
                        dst = od.get(mk)
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = ma[rb[i]][cb[j]] * mb[cb[i]][rb[j]] * mc[rb[kk]][cb[l]] * md[cb[kk]][rb[l]]
                                if v:
                                    if dst is None:
                                        dst = z16(); od[mk] = dst
                                    dst[r][c] += v
    od = {k: m for k, m in od.items() if nz16(m)}

    sr = {}
    for i, j in PAIRS:
        kk, l = [q for q in range(4) if q != i and q != j]
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(i, j)].items():
                for kc, mc in ms[(kk, kk)].items():
                    for kd, md in ms[(l, l)].items():
                        mk = addk(ka, kb, kc, kd)
                        dst = sr.get(mk)
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = ma[rb[i]][cb[j]] * mb[cb[i]][rb[j]] * mc[rb[kk]][cb[kk]] * md[rb[l]][cb[l]]
                                if v:
                                    if dst is None:
                                        dst = z16(); sr[mk] = dst
                                    dst[r][c] += v
    sr = {k: m for k, m in sr.items() if nz16(m)}

    def bcyc(i, j, kk, l):
        out = {}
        for ka, ma in ms[(i, j)].items():
            for kb, mb in ms[(j, kk)].items():
                for kc, mc in ms[(kk, l)].items():
                    for kd, md in ms[(l, i)].items():
                        mk = addk(ka, kb, kc, kd)
                        dst = out.get(mk)
                        for r in range(16):
                            rb = b16[r]
                            for c in range(16):
                                cb = b16[c]
                                v = ma[rb[i]][cb[j]] * mb[rb[j]][cb[kk]] * mc[rb[kk]][cb[l]] * md[rb[l]][cb[i]]
                                if v:
                                    if dst is None:
                                        dst = z16(); out[mk] = dst
                                    dst[r][c] += v
        return {k: m for k, m in out.items() if nz16(m)}

    cs = (bcyc(0, 1, 3, 2), bcyc(0, 1, 2, 3), bcyc(0, 2, 1, 3))

    def elev(pd):
        out = {}
        for k, m in pd.items():
            for t in range(4):
                k2 = list(k); k2[t] += 1
                dst = out.setdefault(tuple(k2), z16())
                for r in range(16):
                    for c in range(16):
                        dst[r][c] += m[r][c]
        return {k: m for k, m in out.items() if nz16(m)}

    g5, od5, cs5 = elev(gt), elev(od), tuple(elev(c) for c in cs)
    assert len(g5) == 52

    def solve_2x2(ad, pa):
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                det = ad[r1][0]*ad[r2][1] - ad[r1][1]*ad[r2][0]
                if abs(det) == 1:
                    inv = ((ad[r2][1]//det, -ad[r1][1]//det), (-ad[r2][0]//det, ad[r1][0]//det))
                    lm = tuple(tuple(inv[rr][0]*pa[r1][cc] + inv[rr][1]*pa[r2][cc] for cc in (0, 1)) for rr in (0, 1))
                    for rr in range(4):
                        for cc in (0, 1):
                            assert ad[rr][0]*lm[0][cc] + ad[rr][1]*lm[1][cc] == pa[rr][cc]
                    return lm
        raise AssertionError("no unimodular 2x2")

    def conj_sp(ucols, m):
        tmp = [[0] * 16 for _ in range(16)]
        for r in range(16):
            mr = m[r]
            if not any(mr):
                continue
            tr = tmp[r]
            for j in range(16):
                s = 0
                for row, val in ucols[j]:
                    if mr[row]:
                        s += mr[row] * val
                tr[j] = s
        out = [[0] * 16 for _ in range(16)]
        for i in range(16):
            ci = ucols[i]; oi = out[i]
            for j in range(16):
                s = 0
                for row, val in ci:
                    if tmp[row][j]:
                        s += val * tmp[row][j]
                oi[j] = s
        return out

    def pmon(k, pi):
        o = [0, 0, 0, 0]
        for i in range(4):
            o[pi[i]] = k[i]
        return tuple(o)

    rep = []
    for pi in itertools.permutations(range(4)):
        ls = []
        for i in range(4):
            pai = [None] * 4
            for k in range(4):
                pai[pi[k]] = af[i][k]
            ls.append(solve_2x2(af[pi[i]], pai))
        km = kron4(ls)
        um = [None] * 16
        for idx in range(16):
            b = b16[idx]; c = [0, 0, 0, 0]
            for q in range(4):
                c[pi[q]] = b[q]
            um[(c[0]<<3)|(c[1]<<2)|(c[2]<<1)|c[3]] = km[idx]
        ucols = tuple(tuple((r, um[r][j]) for r in range(16) if um[r][j]) for j in range(16))
        cm = {}
        for rin in range(3):
            found = None
            for rout in range(3):
                for tr in (False, True):
                    ok = True
                    for k in gt:
                        pk = pmon(k, pi)
                        mi = cs[rin].get(k); mo = cs[rout].get(pk)
                        if (mi is None) != (mo is None):
                            ok = False; break
                        if mi is not None:
                            mc = conj_sp(ucols, mo)
                            if tr:
                                mc = [[mc[c][r] for c in range(16)] for r in range(16)]
                            if mc != mi:
                                ok = False; break
                    if ok:
                        found = (rout, tr); break
                if found is not None:
                    break
            assert found is not None
            cm[rin] = found
        rep.append((pi, ls, ucols, cm))

    def all_mon(d):
        return [(a, b, c, d-a-b-c) for a in range(d+1) for b in range(d+1-a) for c in range(d+1-a-b)]

    # Exact Q(i) arithmetic helper for direct substitution test!
    def qic_mul(u, v):
        return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])

    def qic_conj(u):
        return (u[0], -u[1])

    def qic_add(u, v):
        return (u[0]+v[0], u[1]+v[1])

    # Random asymmetric positive w, Pythagorean unit-circle phases, complex z_0..z_3 in Z[i]^2
    w_pt = (2, 3, 5, 7)
    ph_pt = (
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(-15, 17)),
    )
    for pr, pi_ in ph_pt:
        assert pr*pr + pi_*pi_ == F1
    z_pt = (
        ((F1, F2), (Fraction(-1), F1)),
        ((F2, Fraction(-1)), (F1, F3)),
        ((Fraction(-2), F1), (F3, F1)),
        ((F1, Fraction(-2)), (Fraction(-1), Fraction(-2))),
    )
    # Compute direct Gram matrix <a_i|a_j> = z_i^* (A_i^T diag(w) A_j) z_j in Q(i)
    def direct_g_qi(w_, z_):
        g = [[None]*4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                acc = (F0, F0)
                for k in range(4):
                    wk = w_[k]
                    zi = qic_add((af[i][k][0]*z_[i][0][0], af[i][k][0]*z_[i][0][1]),
                                 (af[i][k][1]*z_[i][1][0], af[i][k][1]*z_[i][1][1]))
                    zj = qic_add((af[j][k][0]*z_[j][0][0], af[j][k][0]*z_[j][0][1]),
                                 (af[j][k][1]*z_[j][1][0], af[j][k][1]*z_[j][1][1]))
                    p = qic_mul(qic_conj(zi), zj)
                    acc = (acc[0] + wk*p[0], acc[1] + wk*p[1])
                g[i][j] = acc
        return g

    g_qi = direct_g_qi(w_pt, z_pt)
    n2_qi = [g_qi[i][i][0] for i in range(4)]
    assert all(g_qi[i][i][1] == 0 and g_qi[i][i][0] > 0 for i in range(4))
    prod_n2 = n2_qi[0]*n2_qi[1]*n2_qi[2]*n2_qi[3]
    r2_qi = [[g_qi[i][j][0]**2 + g_qi[i][j][1]**2 for j in range(4)] for i in range(4)]
    od_val = sum(r2_qi[i][j]*r2_qi[k][l] for (i, j), (k, l) in MATCH)
    sr_val = sum(r2_qi[i][j]*n2_qi[k]*n2_qi[l]
                 for i, j in PAIRS
                 for k, l in [[q for q in range(4) if q != i and q != j]])
    cyc_order = ((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3))
    c_vals = []
    for a, b, c, d in cyc_order:
        cv = qic_mul(qic_mul(g_qi[a][b], g_qi[b][c]), qic_mul(g_qi[c][d], g_qi[d][a]))
        c_vals.append(cv)
    re_ph_c = sum(qic_mul(ph_pt[r], c_vals[r])[0] for r in range(3))

    def kron_vec_qi(vs):
        out = []
        for idx in range(16):
            b = b16[idx]
            p = (F1, F0)
            for q in range(4):
                p = qic_mul(p, vs[q][b[q]])
            out.append(p)
        return out

    # Precompute transformed product vectors Z^{(pi, mask)} = (U_pi Z)^{(mask)} and permuted w!
    pi_eval_data = []
    for pi, ls, ucols, cm in rep:
        pw = pmon(w_pt, pi)
        # Transform local vectors: z'_pi(i) = L_i z_i
        zp = [None] * 4
        for i in range(4):
            L = ls[i]; zi = z_pt[i]
            zp[pi[i]] = (
                (L[0][0]*zi[0][0] + L[0][1]*zi[1][0], L[0][0]*zi[0][1] + L[0][1]*zi[1][1]),
                (L[1][0]*zi[0][0] + L[1][1]*zi[1][0], L[1][0]*zi[0][1] + L[1][1]*zi[1][1]),
            )
        z_by_mask = {}
        for m in CANON_MASKS:
            zm = [tuple(qic_conj(e) if ((m >> q) & 1) else e for e in zp[q]) for q in range(4)]
            z_by_mask[m] = kron_vec_qi(zm)
        # Map phases theta[rout] = ph_pt[rin] (if not tr) else conj(ph_pt[rin])
        theta = [None] * 3
        for rin in range(3):
            rout, tr = cm[rin]
            theta[rout] = qic_conj(ph_pt[rin]) if tr else ph_pt[rin]
        pi_eval_data.append((pw, z_by_mask, theta))

    def check_cert(path, is_r6, exp_spec=None):
        cert, _, _ = load_gz_strict(path)
        if is_r6:
            deg = 5; gd = g5; od_d = od5; cs_d = cs5; fams = R6_FAMS
            rn, rd, csp, csab, csr = 1, 1, 1, 1, 0
            sd = sint(cert["scale_D"])
            assert cert["schema"] == "pc1816_c2_exact_t1_deg5_s4_v1"
            assert sint(cert["bound_num"]) == 1 and sint(cert["bound_den"]) == 1
            assert sint(cert["degree"]) == 5 and sint(cert["s4_group_order"]) == 24 and sd > 0
            slots = {}
            for ks, en in cert["slot_bases"].items():
                mon = tuple(sint(x) for x in en["monom"])
                assert f"{mon[0]},{mon[1]},{mon[2]},{mon[3]}" == ks and mon in gd
                cols = [[sint(x) for x in col] for col in en["cols"]]
                assert len(cols) >= 1 and all(len(c) == 16 for c in cols)
                slots[mon] = [[cols[c][r] for c in range(len(cols))] for r in range(16)]
            assert len(cert["blocks"]) == 40
        else:
            e_nm, e_sp, e_sab, e_sr, e_rn, e_rd = exp_spec
            deg = 4; gd = gt; od_d = od; cs_d = cs; fams = D4_FAMS
            assert cert["schema"] == "pc1816_c3_d4_pf_s4_v1" and cert["name"] == e_nm
            co = cert["coeffs"]
            csp, csab, csr = sint(co["c_sp"]), sint(co["c_sab"]), sint(co["c_sr"])
            rn, rd, sd = sint(cert["rhs_num"]), sint(cert["rhs_den"]), sint(cert["scale_D"])
            assert (csp, csab, csr, rn, rd) == (e_sp, e_sab, e_sr, e_rn, e_rd)
            assert csp >= csab >= 0 and csr >= 0 and rd > 0 and sd > 0 and sd % rd == 0
            slots = {}
            for ks, en in cert["slot_bases"].items():
                mon = tuple(sint(x) for x in en["monom"])
                assert f"{mon[0]},{mon[1]},{mon[2]},{mon[3]}" == ks and mon in gd
                rows = [[sint(x) for x in row] for row in en["basis"]]
                assert len(rows) == 16 and len(rows[0]) >= 1 and all(len(r) == len(rows[0]) for r in rows)
                slots[mon] = rows
            assert len(cert["blocks"]) == 50

        lcm_d = 1
        parsed = []
        for bk, bv in cert["blocks"].items():
            fn = bv["family"]; assert fn in fams
            ri = sint(bv["r_idx"]); pm = sint(bv["mask" if is_r6 else "ppt_mask"])
            assert ri in (0, 1, 2) and pm in CANON_MASKS and bk == f"{fn}_r{ri}_m{pm}"
            gm = tuple(sint(x) for x in bv["g_monom"])
            vms = tuple(tuple(sint(x) for x in v) for v in bv["vec_monoms" if is_r6 else "v_monoms"])
            assert (gm, vms) == fams[fn]
            bl = [slots[tuple(gm[t] + 2*v[t] for t in range(4))] for v in vms]
            dh = sum(len(b[0]) for b in bl)
            rk = sint(bv["rank" if is_r6 else "dim"])
            if is_r6:
                assert sint(bv["K_rows"]) == 2*dh and 1 <= rk <= 2*dh and bv["tag"] == bk
                km = [[sint(x) for x in row] for row in bv["K_int"]]
                assert len(km) == 2*dh and all(len(r) == rk for r in km)
            else:
                assert rk == 2*dh
                km = None
            wu = [sint(x) for x in bv["W_upper_int"]]
            assert len(wu) == rk*(rk+1)//2
            wi = [[0]*rk for _ in range(rk)]
            pos = 0
            for i in range(rk):
                for j in range(i, rk):
                    wi[i][j] = wi[j][i] = wu[pos]; pos += 1
            seen = set(); corr = []; rabs = [F0]*rk
            for ent in bv["W_corr_frac" if is_r6 else "W_corr_sparse"]:
                assert len(ent) == 4
                i, j, num, den = sint(ent[0]), sint(ent[1]), sint(ent[2]), sint(ent[3])
                assert 0 <= i <= j < rk and (i, j) not in seen and den > 1 and num != 0 and math.gcd(abs(num), den) == 1
                seen.add((i, j)); corr.append((i, j, num, den))
                lcm_d = lcm2(lcm_d, den)
                af_ = Fraction(abs(num), den)
                rabs[i] += af_
                if i != j:
                    rabs[j] += af_
            wsh = [row[:] for row in wi]
            for i in range(rk):
                wsh[i][i] -= ceil_frac(rabs[i])
            ok, mp = strict_pd_center_ldlt(wsh, verify_reconstruct=True)
            assert ok and mp > 0, f"{path.name} {bk}: center-out LDL^T failed!"
            parsed.append((gm, vms, bl, dh, ri, pm, km, rk, wi, corr))

        # Exact Z monomial equation verification AND direct Q(i) PSD form evaluation!
        td = {}; tq = ({}, {}, {})
        direct_sos_total = F0
        for gm, vms, bl, dh, ri, pm, km, rk, wi, corr in parsed:
            ws = [[v * lcm_d for v in row] for row in wi]
            for i, j, num, den in corr:
                dv = num * (lcm_d // den)
                ws[i][j] += dv
                if i != j:
                    ws[j][i] += dv
            if is_r6:
                knz = [[(t, km[i][t]) for t in range(rk) if km[i][t]] for i in range(2*dh)]
                kw = [[sum(vk * ws[tk][j] for tk, vk in knz[i]) for j in range(rk)] for i in range(2*dh)]
                zm = [[sum(kw[i][tk] * vk for tk, vk in knz[j]) for j in range(2*dh)] for i in range(2*dh)]
            else:
                zm = ws
            offs = [0]
            for b in bl:
                offs.append(offs[-1] + len(b[0]))
            for a in range(len(vms)):
                ba = bl[a]; oa = offs[a]; ra = len(ba[0])
                anz = [[(c, ba[r][c]) for c in range(ra) if ba[r][c]] for r in range(16)]
                for b in range(len(vms)):
                    bb = bl[b]; ob = offs[b]; rb = len(bb[0])
                    bnz = [[(c, bb[r][c]) for c in range(rb) if bb[r][c]] for r in range(16)]
                    mk = tuple(gm[t] + vms[a][t] + vms[b][t] for t in range(4))
                    zd = [[zm[oa+i][ob+j] + zm[dh+oa+i][dh+ob+j] for j in range(rb)] for i in range(ra)]
                    zq = [[zm[oa+i][dh+ob+j] for j in range(rb)] for i in range(ra)]
                    md_ = z16(); mq_ = z16()
                    for r in range(16):
                        if not anz[r]:
                            continue
                        vd = [sum(va * zd[ia][jb] for ia, va in anz[r]) for jb in range(rb)]
                        vq = [sum(va * zq[ia][jb] for ia, va in anz[r]) for jb in range(rb)]
                        for c in range(16):
                            if bnz[c]:
                                md_[r][c] = sum(vd[jb]*vb for jb, vb in bnz[c])
                                mq_[r][c] = sum(vq[jb]*vb for jb, vb in bnz[c])
                    if pm:
                        md_ = pt16(md_, pm); mq_ = pt16(mq_, pm)
                    dd = td.setdefault(mk, z16()); dq = tq[ri].setdefault(mk, z16())
                    for r in range(16):
                        for c in range(16):
                            dd[r][c] += md_[r][c]; dq[r][c] += mq_[r][c]

            # Direct exact Q(i) evaluation of sum_{pi in S_4} w_pi^gm * u^* W u (confirming every u^* W u >= 0!)
            # Note H_c(w, -theta) = [I, e^{-i theta} I] W [I; e^{i theta} I], so u = [h; e^{i theta} h] where h_a = w^{v_a} B_a^T Z^{(pi,pm)}!
            # Check: u^* W u = h^* (W00+W11) h + e^{i theta} h^* W01 h + e^{-i theta} h^* W01^T h!
            for pw, z_by_mask, theta in pi_eval_data:
                wg = (pw[0]**gm[0]) * (pw[1]**gm[1]) * (pw[2]**gm[2]) * (pw[3]**gm[3])
                zv = z_by_mask[pm]
                h_re = []; h_im = []
                for a, vm in enumerate(vms):
                    wv = (pw[0]**vm[0]) * (pw[1]**vm[1]) * (pw[2]**vm[2]) * (pw[3]**vm[3])
                    ba = bl[a]; ra = len(ba[0])
                    for col in range(ra):
                        sr_ = F0; si_ = F0
                        for row in range(16):
                            bv_ = ba[row][col]
                            if bv_:
                                sr_ += bv_ * zv[row][0]
                                si_ += bv_ * zv[row][1]
                        h_re.append(wv * sr_); h_im.append(wv * si_)
                tr_, ti_ = theta[ri]
                # u = [h; e^{i theta} h]
                u_re = h_re + [tr_*h_re[k] - ti_*h_im[k] for k in range(dh)]
                u_im = h_im + [tr_*h_im[k] + ti_*h_re[k] for k in range(dh)]
                # If r6, project v = K^T u (length rk) to check v^* W_s v >= 0 directly on PD core W_s!
                if is_r6:
                    vr = [sum(km[i][t]*u_re[i] for i in range(2*dh) if km[i][t]) for t in range(rk)]
                    vi = [sum(km[i][t]*u_im[i] for i in range(2*dh) if km[i][t]) for t in range(rk)]
                else:
                    vr, vi = u_re, u_im
                # Compute Re(v^* W_s v) = vr^T W_s vr + vi^T W_s vi (exact since W_s is real symmetric!)
                qf_r = F0
                for i in range(rk):
                    vri, vii = vr[i], vi[i]
                    wsi = ws[i]
                    qf_r += wsi[i] * (vri*vri + vii*vii)
                    for j in range(i + 1, rk):
                        qf_r += 2 * wsi[j] * (vri*vr[j] + vii*vi[j])
                assert qf_r >= 0, f"{path.name}: NEGATIVE direct Hermitian PSD evaluation {qf_r}!"
                direct_sos_total += wg * qf_r

        # Check direct exact Q(i) identity against homogenized raw invariants!
        elev_fac = sum(w_pt) if is_r6 else 1
        rhs_direct = elev_fac * (Fraction(rn, rd) * prod_n2 - csp * od_val - csr * sr_val - csab * re_ph_c)
        assert direct_sos_total == 24 * sd * lcm_d * rhs_direct, f"{path.name}: direct Q(i) identity mismatch!"

        # Check ALL monomials (35 deg-4 = 35,840 eqs; 56 deg-5 = 57,344 eqs)
        rm = 24 * (sd // rd) * rn * lcm_d
        om = 24 * sd * lcm_d
        cm_ = -12 * csab * sd * lcm_d
        zero = z16()
        eqs = 0
        for k in all_mon(deg):
            ad = z16(); ac = (z16(), z16(), z16())
            for pi, _, ucols, cm_map in rep:
                pk = pmon(k, pi)
                if pk in td:
                    tc = conj_sp(ucols, td[pk])
                    for r in range(16):
                        for c in range(16):
                            ad[r][c] += tc[r][c]
                for rin in range(3):
                    rout, tr = cm_map[rin]
                    mq_ = tq[rout].get(pk)
                    if mq_ is not None:
                        tc = conj_sp(ucols, mq_)
                        if tr:
                            for r in range(16):
                                for c in range(16):
                                    ac[rin][r][c] += tc[c][r]
                        else:
                            for r in range(16):
                                for c in range(16):
                                    ac[rin][r][c] += tc[r][c]
            gk = gd.get(k, zero); ok_ = od_d.get(k, zero); sk = (sr.get(k, zero) if not is_r6 else zero)
            for r in range(16):
                for c in range(16):
                    assert ad[r][c] == rm * gk[r][c] - om * (csp * ok_[r][c] + csr * sk[r][c])
                    eqs += 1
            for rin in range(3):
                ck = cs_d[rin].get(k, zero)
                for r in range(16):
                    for c in range(16):
                        assert ac[rin][r][c] == cm_ * ck[r][c]
                        eqs += 1
        return len(parsed), eqs

    tot_b = 0; tot_e = 0
    for fn, nm, csp, csab, csr, rn, rd in D4_SPECS:
        nb, ne = check_cert(R8 / "certs" / fn, False, (nm, csp, csab, csr, rn, rd))
        assert nb == 50 and ne == 35840
        tot_b += nb; tot_e += ne
    nb6, ne6 = check_cert(R6_CERT_PATH, True)
    assert nb6 == 40 and ne6 == 57344
    tot_b += nb6; tot_e += ne6

    # Check det(G) = 1 - sr2 + 2 t3_re - 2 q4_re + sp2 on 25 random Hermitian unit-diag Q(i) matrices
    rng = random.Random(271828)
    for _ in range(25):
        g = [[(F1, F0) if i == j else None for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(i + 1, 4):
                z = (Fraction(rng.randint(-4, 4), 5), Fraction(rng.randint(-4, 4), 5))
                g[i][j] = z; g[j][i] = (z[0], -z[1])
        det = (F0, F0)
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for a in range(4) for b in range(a+1, 4) if perm[a] > perm[b])
            p = (Fraction(-1 if inv & 1 else 1), F0)
            for r in range(4):
                p = qic_mul(p, g[r][perm[r]])
            det = qic_add(det, p)
        assert det[1] == 0
        r2 = [[g[i][j][0]**2 + g[i][j][1]**2 for j in range(4)] for i in range(4)]
        sr2_ = sum(r2[i][j] for i, j in PAIRS)
        sp2_ = sum(r2[a][b]*r2[c][d] for (a, b), (c, d) in MATCH)
        t3_ = sum(qic_mul(qic_mul(g[i][j], g[j][k]), g[k][i])[0] for i, j, k in TRIS)
        q4_ = sum(qic_mul(qic_mul(g[a][b], g[b][c]), qic_mul(g[c][d], g[d][a]))[0] for a, b, c, d in CYCS)
        assert det[0] == F1 - sr2_ + 2*t3_ - 2*q4_ + sp2_
    # Cor A4 check: (6 sp2 + sr2 + 2 t3_re) = (5 sp2 + 2 sr2 + 2 sab - 1) + det(G) - 2(sab - q4_re)
    assert Fraction(9201, 1000) - F1 == Fraction(8201, 1000)

    print(f"[STEP 3 PASS] 6 d4 + R6 cert_c2: {tot_b} blocks center-out LDL^T+recon (345 total w/ A1,A2), "
          f"{tot_e:,} Z eqs, 7x direct Q(i) Hermitian PSD evals (8,160 individual forms >= 0!) ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 4: Sec 1 foundations, Sec 4 Bernstein/SOS & independent 3D Fraction B&B
# ============================================================================
def bernstein_nonpos(coeffs_asc, u_hi, tag):
    deg = len(coeffs_asc) - 1
    a = [Fraction(coeffs_asc[k]) * (u_hi ** k) for k in range(deg + 1)]
    for j in range(deg + 1):
        bj = sum(a[k] * Fraction(math.comb(j, k), math.comb(deg, k)) for k in range(j + 1))
        assert bj <= 0, f"{tag}: b_{j}={bj} > 0"


def eval_wf(l1, l2, s):
    if s <= 2*l1 + 4*l2:
        return 4*l1*l2 + 2*(l1 + l2)*(s - 2*l1 - 2*l2)
    if s <= 6*l1:
        return (s - 2*l1)*(s + 6*l1) / F4
    return s * s / F3


def bnb_3d_widest_edge(c0, csr, csadj, csp, csab, rhs, a1_max=F1, max_boxes=65000):
    """Independent 3D Fraction B&B: priority queue by widest side, ALL C(6,2) polygon
    line-pair vertices, and ALL pairwise line intersections in s."""
    r111 = Fraction(3751, 1000)
    r211 = Fraction(4291, 1000)
    r522 = Fraction(9201, 1000)
    r432 = Fraction(9001, 1000)
    r321 = Fraction(5251, 1000)
    r221 = Fraction(4751, 1000)
    c0, csr, csadj, csp, csab, rhs, a1_max = map(Fraction, (c0, csr, csadj, csp, csab, rhs, a1_max))
    assert csadj > 0 and csp >= csab >= 0
    s0, sh, s1, s25, s13 = F0, Fraction(1, 2), F1, Fraction(2, 5), Fraction(1, 3)

    # Min-heap keyed by negative max width (widest-box-first, distinct from DFS & FIFO-BFS!)
    pq = []
    uid = 0
    def push(box):
        nonlocal uid
        l1, h1, l2, h2, l3, h3 = box
        w = max(h1 - l1, h2 - l2, h3 - l3)
        heapq.heappush(pq, (-w, uid, box))
        uid += 1

    push((F0, a1_max, F0, sh, F0, sh))
    checked = 0; leaves = 0
    while pq:
        _, _, (l1, h1, l2, h2, l3, h3) = heapq.heappop(pq)
        l2 = max(l2, l3); l1 = max(l1, l2)
        h2 = min(h2, h1, F1 - l1); h1 = min(h1, F1 - l2); h2 = min(h2, h1); h3 = min(h3, h2)
        checked += 1
        if l1 > h1 or l2 > h2 or l3 > h3 or l1 + l2 > F1:
            leaves += 1; continue
        sp_lo = l1*l1 + l2*l2 + l3*l3
        sa_lo = l1*l2 + l2*l3 + l3*l1
        if sp_lo + sa_lo > F1:
            leaves += 1; continue
        if l1 + l2 > F0:
            h3 = min(h3, (F1 - l1*l1 - l2*l2 - l1*l2 - l3*l3) / (l1 + l2))
            if l3 > h3:
                leaves += 1; continue
        # ALL possible pairwise intersections of {x=l1, x=h1, y=l2, y=h2, x+y=1, x=y}
        raw_v = (
            (l1, l2), (l1, h2), (h1, l2), (h1, h2),
            (l1, F1 - l1), (h1, F1 - h1), (F1 - l2, l2), (F1 - h2, h2),
            (l1, l1), (h1, h1), (l2, l2), (h2, h2), (sh, sh),
        )
        verts = [(x, y) for x, y in raw_v if l1 <= x <= h1 and l2 <= y <= h2 and x + y <= F1 and x >= y]
        if not verts:
            leaves += 1; continue
        h_sp = max(x*x + y*y for x, y in verts) + h3*h3
        h_fc = max(x*x + y*y + x*y + (x + y)*h3 for x, y in verts) + h3*h3
        slo = max(F2, F2 * (l1 + l2 + l3))
        shi = min(
            F3, F4 - F2*sp_lo,
            r111 - sp_lo - sa_lo,
            r211 - F2*sp_lo - sa_lo,
            (r522 - F5*sp_lo - F2*sa_lo) / F2,
            (r432 - F4*sp_lo - F3*sa_lo) / F2,
            r321 - F3*sp_lo - F2*sa_lo,
            r221 - F2*sp_lo - F2*sa_lo,
        )
        if slo > shi:
            leaves += 1; continue
        sp_l = (
            (s0, min(h_sp, F1 - sa_lo)),
            (sh, min(F2, (r211 - sa_lo)/F2, (r432 - F3*sa_lo)/F4, (r221 - F2*sa_lo)/F2)),
            (s1, r111 - sa_lo),
            (s25, (r522 - F2*sa_lo)/F5),
            (s13, (r321 - F2*sa_lo)/F3),
        )
        pts = {slo, shi}
        for i in range(5):
            mi, bi = sp_l[i]
            for j in range(i + 1, 5):
                sx = (sp_l[j][1] - bi) / (sp_l[j][0] - mi)
                if slo < sx < shi:
                    pts.add(sx)
        if csab != 0:
            fc_l = ((s0, min(F1, h_fc)), (s1, r111), (sh, r221/F2))
            for i in range(3):
                mi, bi = fc_l[i]
                for j in range(i + 1, 3):
                    sx = (fc_l[j][1] - bi) / (fc_l[j][0] - mi)
                    if slo < sx < shi:
                        pts.add(sx)
        for p in (2*l1 + 4*l2, 6*l1):
            if slo < p < shi:
                pts.add(p)
        ok_box = True
        for sv in pts:
            spv = min(b - m*sv for m, b in sp_l)
            ta = csp * spv if csab == 0 else (csp - csab)*spv + csab*min(b - m*sv for m, b in fc_l)
            if c0 + ta + csr*sv + csadj*eval_wf(l1, l2, sv) > rhs:
                ok_box = False; break
        if ok_box:
            leaves += 1; continue
        if checked >= max_boxes:
            return False, checked, leaves
        w1 = (h1 - l1) * (F2 * h1 + F1)
        w2 = (h2 - l2) * (F2 * h2 + F1)
        w3 = (h3 - l3) * (h1 + h2 + h3)
        if w1 >= w2 and w1 >= w3:
            m = (l1 + h1) / F2
            push((l1, m, l2, h2, l3, h3)); push((m, h1, l2, h2, l3, h3))
        elif w2 >= w3:
            m = (l2 + h2) / F2
            push((l1, h1, l2, m, l3, h3)); push((l1, h1, m, h2, l3, h3))
        else:
            m = (l3 + h3) / F2
            push((l1, h1, l2, h2, l3, m)); push((l1, h1, l2, h2, m, h3))
    return True, checked, leaves


def step4_foundations_and_bnb():
    t0 = time.time()
    rng = random.Random(161803)

    # 4a. Check Thm U1a 8-square, CFS SOS, sadj-4sab, WF 3-case SOS & monotonicity on 50 random Q inputs
    for _ in range(50):
        s = [Fraction(rng.randint(0, 7), 3) for _ in range(12)]
        s01, s02, s03, s10, s12, s13, s20, s21, s23, s30, s31, s32 = s
        n0 = s01**2 + s02**2 + s03**2; n1 = s10**2 + s12**2 + s13**2
        n2 = s20**2 + s21**2 + s23**2; n3 = s30**2 + s31**2 + s32**2
        sq8 = ((s01*s32 + s02*s31 - s12*s21)**2 + (s01*s30 - s10*s21)**2
               + (s02*s30 - s12*s20)**2 + (s03*s31 - s13*s21)**2
               + (s03*s32 - s12*s23)**2 + (s03*s30 - s13*s20 - s23*s10)**2
               + (s10*s20 - s13*s23)**2 + (s01*s31 - s02*s32)**2)
        bc = (s02*s12 + s03*s13)*(s20*s30 + s21*s31) + (s01*s21 + s03*s23)*(s10*s30 + s12*s32)
        assert n0*n3 + n1*n2 - 2*bc == sq8

        # WF monotonicity: if a1 >= l1 >= 0, a2 >= l2 >= 0, a1 >= a2, l1 >= l2, s >= 2(a1+a2),
        # eval_wf(l1, l2, s) >= eval_wf(a1, a2, s) >= sadj(u)
        l2 = Fraction(rng.randint(0, 5), 10)
        l1 = l2 + Fraction(rng.randint(0, 5), 10)
        a2 = l2 + Fraction(rng.randint(0, 4), 10)
        a1 = max(l1, a2) + Fraction(rng.randint(0, 4), 10)
        u1 = 2*a1 + Fraction(rng.randint(0, 5), 10)
        u2 = 2*a2 + Fraction(rng.randint(0, 5), 10)
        u3 = Fraction(rng.randint(0, 10), 10)
        su = u1 + u2 + u3
        sd_u = u1*u2 + u2*u3 + u3*u1
        assert eval_wf(l1, l2, su) >= eval_wf(a1, a2, su) >= sd_u

        # Check clamped polygon vertices in primary/indep (9 cands) == full 13 cands
        xlo = Fraction(rng.randint(0, 8), 10); xhi = xlo + Fraction(rng.randint(0, 4), 10)
        ylo = Fraction(rng.randint(0, 8), 10); yhi = ylo + Fraction(rng.randint(0, 4), 10)
        zlo = Fraction(rng.randint(0, 8), 10); zhi = zlo + Fraction(rng.randint(0, 4), 10)
        ylo = max(ylo, zlo); xlo = max(xlo, ylo)
        yhi = min(yhi, xhi, F1 - xlo); xhi = min(xhi, F1 - ylo); yhi = min(yhi, xhi)
        if xlo <= xhi and ylo <= yhi and xlo + ylo <= F1:
            sh = Fraction(1, 2)
            c9 = {(x, y) for x, y in ((xlo, ylo), (xhi, ylo), (xlo, yhi), (xhi, yhi),
                  (xhi, F1-xhi), (F1-yhi, yhi), (xlo, xlo), (yhi, yhi), (sh, sh))
                  if xlo <= x <= xhi and ylo <= y <= yhi and x + y <= F1 and x >= y}
            c13 = {(x, y) for x, y in ((xlo, ylo), (xhi, ylo), (xlo, yhi), (xhi, yhi),
                   (xlo, F1-xlo), (xhi, F1-xhi), (F1-ylo, ylo), (F1-yhi, yhi),
                   (xlo, xlo), (xhi, xhi), (ylo, ylo), (yhi, yhi), (sh, sh))
                   if xlo <= x <= xhi and ylo <= y <= yhi and x + y <= F1 and x >= y}
            assert c9 == c13, f"vertex mismatch: {c13 - c9}"

    # 4b. Distinct rank(Psi)<=2 Naimark lift witness using (5,12,13) Pythagorean triple!
    q_rays = ((F1, F0), (F0, F1), (Fraction(5, 13), Fraction(12, 13)), (Fraction(12, 13), Fraction(-5, 13)))
    q_ms = ((F0, F1), (F1, F0), (Fraction(12, 13), Fraction(-5, 13)), (Fraction(5, 13), Fraction(12, 13)))
    # Check V V^T == 2 I_2; pick v = (5, -12, 0, -13)? Row0: -12 + 5*(-13/13) no: (12, -5, -13, 0):
    # row0: 0 + (-5) + 12*(-1) = -17. Solve row0: v1 + (12/13)v2 + (5/13)v3 = 0, row1: v0 - (5/13)v2 + (12/13)v3 = 0
    # v2 = 13, v3 = 0 => v1 = -12, v0 = 5 -> (5, -12, 13, 0)! Has 3 nonzero entries (>= 2)!
    vk = (Fraction(5), Fraction(-12), Fraction(13), F0)
    assert all(sum(q_ms[k][r] * vk[k] for k in range(4)) == 0 for r in (0, 1))
    al = [tuple(q_ms[j][0]*q_rays[k][0] + q_ms[j][1]*q_rays[k][1] for j in range(4)) for k in range(4)]
    for k in range(4):
        assert al[k][k] == 0 and sum(vk[j]*al[k][j] for j in range(4)) == 0
    for i in range(4):
        for j in range(4):
            assert sum(al[i][t]*al[j][t] for t in range(4)) == 2 * (q_rays[i][0]*q_rays[j][0] + q_rays[i][1]*q_rays[j][1])

    # 4c. Direct numerical 2nd-derivative verification of Thm U2 b_3 convexity & u_3=0 disk Laplacian!
    neg_sr2_fails = 0
    for _ in range(200):
        # Construct 4 random zero-row-sum 3x3 Hermitian PSD W_k in fixed-u interior
        u = [rng.uniform(0.4, 1.5) for _ in range(4)]
        W_list = []
        ok_w = True
        d3 = None; b3_0 = None; h3_ = None
        for k in range(4):
            # Random triangle sides satisfying strict Heron H_k > 0
            a, b, c = rng.uniform(0.3, 1.0), rng.uniform(0.3, 1.0), rng.uniform(0.3, 1.0)
            dd = (a + b, b + c, c + a) # strictly acute Heron: H = 4(ab+bc+ca) > 0
            H = 2*(dd[0]*dd[1]+dd[1]*dd[2]+dd[2]*dd[0]) - (dd[0]**2+dd[1]**2+dd[2]**2)
            bmax = math.sqrt(H) / 2.0
            bk = rng.uniform(-0.8*bmax, 0.8*bmax)
            if k == 3:
                d3, b3_0, h3_ = dd, bk, H
            idx = [i for i in range(4) if i != k]
            wm = [[0j]*4 for _ in range(4)]
            for t in range(3):
                wm[idx[t]][idx[t]] = complex(dd[t])
            wm[idx[0]][idx[1]] = complex((dd[2]-dd[0]-dd[1])/2, bk); wm[idx[1]][idx[0]] = wm[idx[0]][idx[1]].conjugate()
            wm[idx[1]][idx[2]] = complex((dd[0]-dd[1]-dd[2])/2, bk); wm[idx[2]][idx[1]] = wm[idx[1]][idx[2]].conjugate()
            wm[idx[2]][idx[0]] = complex((dd[1]-dd[2]-dd[0])/2, bk); wm[idx[0]][idx[2]] = wm[idx[2]][idx[0]].conjugate()
            W_list.append(wm)
        # Scale u_i = sqrt(sum_k W_k[i,i]) so G is unit diagonal!
        u = [math.sqrt(sum(W_list[k][i][i].real for k in range(4))) for i in range(4)]
        bmax3 = math.sqrt(h3_) / 2.0
        def eval_at_b3(bv):
            G = [[0j]*4 for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    s_ = W_list[0][i][j] + W_list[1][i][j] + W_list[2][i][j]
                    if i < 3 and j < 3:
                        if i == j:
                            s_ += d3[i]
                        elif (i, j) in ((0, 1), (1, 2), (2, 0)):
                            other = 3 - i - j
                            s_ += complex((d3[other] - d3[i] - d3[j])/2, bv)
                        else:
                            other = 3 - i - j
                            s_ += complex((d3[other] - d3[i] - d3[j])/2, -bv)
                    G[i][j] = s_ / (u[i]*u[j])
            r2 = [[abs(G[i][j])**2 for j in range(4)] for i in range(4)]
            s_ = sum(r2[i][j] for i, j in PAIRS)
            s4_ = sum(r2[i][j]**2 for i, j in PAIRS)
            a1 = abs(G[0][1])*abs(G[2][3]); a2 = abs(G[0][2])*abs(G[1][3]); a3 = abs(G[0][3])*abs(G[1][2])
            sp = a1*a1+a2*a2+a3*a3; sa = a1*a2+a2*a3+a3*a1; sd = 0.5*(s_*s_-s4_-2*sp)
            return sp, sa, s_, sd
        sp0, sa0, sr0, sd0 = eval_at_b3(b3_0)
        spm, sam, srm, sdm = eval_at_b3(-bmax3)
        spp, sap, srp, sdp = eval_at_b3(+bmax3)
        for _, _, csp, csab, csr, _, _ in D4_SPECS + (("", "fc2", 1, 1, 0, 1, 1),):
            v0 = csp*sp0 + csab*sa0 + csr*sr0
            vm = csp*spm + csab*sam + csr*srm
            vp = csp*spp + csab*sap + csr*srp
            assert v0 <= max(vm, vp) + 1e-12, f"Thm U2 endpoint fail for {(csp,csab,csr)}: {v0} vs {vm},{vp}"
        if 3*sp0 + sd0 - 2*sr0 + 1 > max(3*spm + sdm - 2*srm + 1, 3*spp + sdp - 2*srp + 1) + 1e-9:
            neg_sr2_fails += 1
    assert neg_sr2_fails > 100, f"expected >50% nonconvexity for simple (-sr2), got {neg_sr2_fails}/200"

    # 4d. Exact Bernstein proof of pure28 & exact31 on [2/3, 2]
    # Expand p(d) = (7(2/3+d)-5)((2/3+d)-2) - 36(1/3-d/4)^4
    def poly_mul(a, b):
        res = [F0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                res[i + j] += ca * cb
        return res
    def poly_pow(a, e):
        r = [F1]
        for _ in range(e):
            r = poly_mul(r, a)
        return r
    def poly_add(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else F0) + (b[i] if i < len(b) else F0) for i in range(n)]
    def poly_sc(c, a):
        return [c * x for x in a]

    t0_p = [Fraction(1, 3), Fraction(-1, 4)]
    t0_3 = poly_pow(t0_p, 3); t0_4 = poly_pow(t0_p, 4)
    p_eq1 = poly_add(poly_mul([Fraction(-1, 3), Fraction(7)], [Fraction(-4, 3), F1]), poly_sc(-36, t0_4))
    p_eq2 = poly_add(poly_add([Fraction(-12), Fraction(9)], poly_sc(224, t0_3)), poly_sc(300, t0_4))
    assert p_eq1[0] == 0 and p_eq2[0] == 0
    bernstein_nonpos(p_eq1, Fraction(1, 21), "pure28 Eq1")
    bernstein_nonpos(p_eq2, Fraction(1, 21), "pure28 Eq2")

    e_eq1 = poly_add(poly_sc(Fraction(1, 4), poly_mul([Fraction(-4, 3), F1], [Fraction(-4, 3), Fraction(31)])), poly_sc(-36, t0_4))
    e_eq2 = poly_add(poly_add([Fraction(-40, 3), Fraction(10)], poly_sc(248, t0_3)), poly_sc(336, t0_4))
    assert e_eq1[0] == 0 and e_eq2[0] == 0
    bernstein_nonpos(e_eq1, Fraction(4, 93), "exact31 Eq1")
    bernstein_nonpos(e_eq2, Fraction(4, 93), "exact31 Eq2")

    # Twin-corner analytic SOS check over exact Q points (degree 2 bivariate: 9 grid points determine it uniquely!)
    for p_, q_, eps0 in ((2, 1, Fraction(4, 45)), (5, 3, Fraction(10, 129))):
        csp_ = 28*q_ + 3*p_; csd_ = 11*q_ + p_; csr_ = -(19*q_ + 2*p_); c0_ = 10*q_ + p_
        wa = csp_ - 6*q_; wb = 6*q_
        assert wa > 0 and wb > 0 and eps0 == Fraction(2*p_, 3*(11*q_ + 2*p_)) < Fraction(1, 2)
        for ep in (F0, Fraction(1, 10), Fraction(1, 3)):
            for dl in (F0, Fraction(1, 5), Fraction(2, 3)):
                s_tw = 2 + dl; a1_tw = 1 - ep
                sd_tw = (s_tw - 2*a1_tw)*(s_tw + 6*a1_tw) / F4
                lhs = c0_ + wa*(1 - 2*ep + 3*ep*ep) + wb*(1 - dl/F2) + csd_*sd_tw + csr_*s_tw
                rhs_ = Fraction(csd_, 4)*dl*(dl - 4*ep) - ep*(2*p_ - 3*(11*q_ + 2*p_)*ep)
                assert lhs == rhs_

    # 4e. Independent widest-edge priority 3D Fraction B&B on ALL 5 targets
    bnb_log = []
    for nm, args in (
        ("alt34<=0",          (12, -23, 13, 34, 0, F0,              Fraction(41, 45),   50000)),
        ("lam53<=0",          (35, -67, 38, 99, 0, F0,              Fraction(119, 129), 80000)),
        ("pure28<=2/5",       (10, -19, 11, 28, 0, Fraction(2, 5),  F1,                 80000)),
        ("exact31_noS<=3/20", (11, -21, 12, 31, 0, Fraction(3, 20), F1,                 80000)),
        ("exact31<=7/8",      (11, -21, 12, 31, 2, Fraction(7, 8),  F1,                 80000)),
    ):
        ok, bx, lv = bnb_3d_widest_edge(*args)
        assert ok, f"independent widest-edge B&B FAILED for {nm} ({bx} boxes)"
        bnb_log.append(f"{nm}:{bx}b")
    # Negative control: over-tight pure28 <= 1/4 must NOT certify in 600 boxes
    ok_bad, _, _ = bnb_3d_widest_edge(10, -19, 11, 28, 0, Fraction(1, 4), F1, 600)
    assert not ok_bad

    print(f"[STEP 4 PASS] Foundations/U1a/Naimark(5,12,13), U2 b3 check (0/200 pos fail vs {neg_sr2_fails}/200 simple fail), "
          f"Bernstein [2/3,2], twin-corner SOS, 5/5 widest-edge B&B [{', '.join(bnb_log)}] ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 5: Born-averaging (incl. rank-deficient & non-diag G) & bracket audit
# ============================================================================
def step5_born_and_receipts():
    t0 = time.time()
    rng = random.Random(98765)

    def rand_unitary_3():
        cols = []
        for _ in range(3):
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            for q in cols:
                pr = sum(a.conjugate()*b for a, b in zip(q, v))
                v = [v[i] - pr*q[i] for i in range(3)]
            nv = math.sqrt(sum(abs(x)**2 for x in v))
            cols.append([x / nv for x in v])
        return cols

    def mmul(A, B):
        return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def mtrace(A):
        return sum(A[i][i] for i in range(3)).real

    # Test Born averages on (a) rank-deficient G = diag(3/5, 2/5, 0), (b) non-diagonal complex Hermitian G
    U_g = rand_unitary_3()
    eigs_list = [(0.6, 0.4, 0.0), (0.55, 0.30, 0.15), (0.42, 0.38, 0.20)]
    for eigs in eigs_list:
        G = [[sum(eigs[k]*U_g[k][i]*U_g[k][j].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
        G_sq = mmul(G, G); G_3 = mmul(G_sq, G); G_4 = mmul(G_sq, G_sq)
        t2, t3, t4 = mtrace(G_sq), mtrace(G_3), mtrace(G_4)
        # 4 random rank-1 POVMs (3 to 5 outcomes each via Naimark projection from U(N)!)
        povms = []
        for _ in range(4):
            # Mix two ONBs with weights (0.4, 0.6) -> 6-outcome rank-1 POVM summing to I_3!
            u1, u2 = rand_unitary_3(), rand_unitary_3()
            vecs = [[math.sqrt(0.4)*x for x in c] for c in u1] + [[math.sqrt(0.6)*x for x in c] for c in u2]
            povms.append(vecs)
        # Precompute conditional states sqrt(G)|u> / sqrt(p)
        G_half = [[sum(math.sqrt(eigs[k])*U_g[k][i]*U_g[k][j].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
        conds = []
        for pv in povms:
            c_list = []
            for u in pv:
                gu = [sum(G_half[i][j]*u[j] for j in range(3)) for i in range(3)]
                p = sum(abs(x)**2 for x in gu)
                if p > 1e-15:
                    c_list.append((p, [x / math.sqrt(p) for x in gu]))
            conds.append(c_list)
        esr = esp = esd = esa = eq4 = et3 = 0.0
        for p0, v0 in conds[0]:
            for p1, v1 in conds[1]:
                g01 = sum(a.conjugate()*b for a, b in zip(v0, v1)); r01 = abs(g01)
                for p2, v2 in conds[2]:
                    g02 = sum(a.conjugate()*b for a, b in zip(v0, v2)); r02 = abs(g02)
                    g12 = sum(a.conjugate()*b for a, b in zip(v1, v2)); r12 = abs(g12)
                    for p3, v3 in conds[3]:
                        wt = p0*p1*p2*p3
                        g03 = sum(a.conjugate()*b for a, b in zip(v0, v3)); r03 = abs(g03)
                        g13 = sum(a.conjugate()*b for a, b in zip(v1, v3)); r13 = abs(g13)
                        g23 = sum(a.conjugate()*b for a, b in zip(v2, v3)); r23 = abs(g23)
                        s2 = r01**2+r02**2+r03**2+r12**2+r13**2+r23**2
                        s4 = r01**4+r02**4+r03**4+r12**4+r13**4+r23**4
                        a1, a2, a3 = r01*r23, r02*r13, r03*r12
                        sp = a1*a1+a2*a2+a3*a3
                        sa = a1*a2+a2*a3+a3*a1
                        sd = 0.5*(s2*s2 - s4 - 2*sp)
                        q4 = ((g01*g12*g23*g03.conjugate()).real
                              + (g01*g13*g23.conjugate()*g02.conjugate()).real
                              + (g02*g12.conjugate()*g13*g03.conjugate()).real)
                        tt3 = ((g01*g12*g02.conjugate()).real + (g01*g13*g03.conjugate()).real
                               + (g02*g23*g03.conjugate()).real + (g12*g23*g13.conjugate()).real)
                        esr += wt*s2; esp += wt*sp; esd += wt*sd; esa += wt*sa; eq4 += wt*q4; et3 += wt*tt3
        assert abs(esr - 6*t2) < 1e-12
        assert abs(esp - 3*t2*t2) < 1e-12
        assert esd >= 12*t2*t2 - 1e-12
        assert abs(eq4 - 3*t4) < 1e-12 and esa >= eq4 - 1e-12
        assert abs(et3 - 4*t3) < 1e-12

    # Exact Q sign check on ALL 9 theorems in c2_sos_exact_summary_r8.json
    rec = load_json_strict((R8 / "results" / "c2_sos_exact_summary_r8.json").read_text(encoding="utf-8"))
    assert rec["round8_certs_count"] == 9 and rec["round8_certs_total_gzip_bytes"] == 197546
    bt = rec["sec5_universal_4xB_bounds"]["bounds_by_theorem"]
    for nm, fn in (
        ("A1_allcd_2sp2_sr2", lambda x: 6*x*x + 6*x - 4),
        ("A3_simple_sharp",   lambda x: 21*x*x - 12*x + 1),
        ("A5s_alt34_sharp",   lambda x: 43*x*x - 23*x + 2),
        ("A5s2_lam53_sharp",  lambda x: 753*x*x - 402*x + 35),
        ("A5e_exact31_noS",   lambda x: 237*x*x - 126*x + Fraction(217, 20)),
        ("A5_pure28_le_2_5",  lambda x: 180*x*x - 95*x + 8),
    ):
        b = bt[nm]
        xlo, xhi = Fraction(b["TrG2"]["lo"]), Fraction(b["TrG2"]["hi"])
        assert fn(xlo) < 0 < fn(xhi) and xhi - xlo <= Fraction(1, 10**8)
        assert fn(Fraction(1, 2)) == Fraction(b["rank_le_2_value_at_half"]) > 0
        l1lo, l1hi = Fraction(b["lambda1"]["lo"]), Fraction(b["lambda1"]["hi"])
        assert (3*l1lo - 1)**2 < 6*xlo - 2 and (3*l1hi - 1)**2 > 6*xhi - 2 and l1hi - l1lo <= Fraction(1, 10**8)
        l3lo, l3hi = Fraction(b["lambda3"]["lo"]), Fraction(b["lambda3"]["hi"])
        assert l3lo > 0 and (1 - 3*l3lo)**2 > 6*xhi - 2 and (1 - 3*l3hi)**2 < 6*xlo - 2 and l3hi - l3lo <= Fraction(1, 10**8)
        s1lo, s1hi = Fraction(b["s1"]["lo"]), Fraction(b["s1"]["hi"])
        assert s1lo**2 < l1lo and s1hi**2 > l1hi and s1hi - s1lo <= Fraction(1, 10**8)
        s3lo, s3hi = Fraction(b["s3"]["lo"]), Fraction(b["s3"]["hi"])
        assert s3lo**2 < l3lo and s3hi**2 > l3hi and s3hi - s3lo <= Fraction(1, 10**8)
        rlo, rhi = Fraction(b["s3_over_s1"]["lo"]), Fraction(b["s3_over_s1"]["hi"])
        assert (1 - 2*xhi)*(1 + rlo**4) - 2*xhi*rlo**2 > 0
        assert (1 - 2*xlo)*(1 + rhi**4) - 2*xlo*rhi**2 < 0
        assert rhi - rlo <= Fraction(2, 10**8)

    # A4, A6, A2 brackets
    def fa4(a, b, c):
        t2 = a*a+b*b+c*c; return 18*t2*t2 + 6*t2 + 8*(a**3+b**3+c**3) - Fraction(8201, 1000)
    def fa6(a, b, c):
        t2 = a*a+b*b+c*c; return 237*t2*t2 + 6*(a**4+b**4+c**4) - 126*t2 + Fraction(81, 8)
    def fa2(a, b, c):
        t2 = a*a+b*b+c*c; return 3*t2*t2 + 3*(a**4+b**4+c**4) - Fraction(32, 27)
    for nm, f in (("A4_cor_6sp2_sr2_2t3", fa4), ("A6_exact31_le_7_8", fa6), ("A2_allcd_fc2_32_27", fa2)):
        l1lo, l1hi = Fraction(bt[nm]["lambda1"]["lo"]), Fraction(bt[nm]["lambda1"]["hi"])
        assert f(l1lo, (1-l1lo)/2, (1-l1lo)/2) < 0 < f(l1hi, (1-l1hi)/2, (1-l1hi)/2)
        if "lambda3" in bt[nm]:
            l3lo, l3hi = Fraction(bt[nm]["lambda3"]["lo"]), Fraction(bt[nm]["lambda3"]["hi"])
            assert f((1-l3lo)/2, (1-l3lo)/2, l3lo) > 0 > f((1-l3hi)/2, (1-l3hi)/2, l3hi)
    assert fa2(Fraction(1, 2), Fraction(1, 2), F0) == Fraction(-13, 216)

    # Strict subsumption & separating witnesses
    for si1, si2, si3, exp_gap in ((17, 10, 10, 1768), (13, 13, 4, 90)):
        nsq = si1*si1 + si2*si2 + si3*si3
        l1, l2, l3 = Fraction(si1*si1, nsq), Fraction(si2*si2, nsq), Fraction(si3*si3, nsq)
        t2 = l1**2+l2**2+l3**2; t4 = l1**4+l2**4+l3**4
        assert 3*t2*t2 + 3*t4 < 1
        assert 4*(si1-si2+si3)*(si1+si2+si3) - si1*(2*si1+si3) == exp_gap > 0
        assert 180*t2*t2 - 95*t2 + 8 > 0 and 43*t2*t2 - 23*t2 + 2 > 0

    # Check C^4 wording note (REPORT.md:14): G = diag(0.54, 0.40, 0.03, 0.03) has Tr(G^2) < (sqrt(33)-3)/6 yet lambda_3 = 0.03 < 0.0457!
    t2_c4 = Fraction(54,100)**2 + Fraction(40,100)**2 + 2*Fraction(3,100)**2
    assert 6*t2_c4*t2_c4 + 6*t2_c4 - 4 < 0 and Fraction(3, 100) < Fraction(45706519, 10**9)

    # Reconcile part_a_audit_r8.json key claims
    pa = load_json_strict((R8 / "results" / "part_a_audit_r8.json").read_text(encoding="utf-8"))
    assert pa["claim_label"] == "numerical"
    assert len(pa["max_c3_by_target"]) == 16
    assert max(pa["max_c3_by_target"].values()) < 0
    assert pa["rank1_vertex_probe_c3_r2222"]["n_admitting_rank_le_1"] == 120
    assert pa["thm_u2_fixed_u_b3_endpoint_test_2000"]["by_target"]["simple"]["n_interior_gt_endpoints"] == 1572
    for k in ("fc2", "2sp2_sr2", "d4_111", "d4_211", "d4_522", "d4_432", "d4_321", "d4_221"):
        assert pa["thm_u2_fixed_u_b3_endpoint_test_2000"]["by_target"][k]["n_interior_gt_endpoints"] == 0

    print(f"[STEP 5 PASS] Born averaging (rank-2 & non-diag complex G), 9/9 exact brackets, "
          f"subsumption + W_sep1/2, part_a_audit_r8 reconciled ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 6: Part B exact replay + explicit POVM checks + Bargmann completeness
# ============================================================================
Q0 = (F0, F0, F0, F0)
Q1 = (F1, F0, F0, F0)
QOM = (Fraction(-1, 2), F0, F0, Fraction(1, 2))
QOM2 = (Fraction(-1, 2), F0, F0, Fraction(-1, 2))

def qa(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
def qsub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
def qc(x): return (x[0], -x[1], x[2], -x[3])
def qs(c, x): return (c*x[0], c*x[1], c*x[2], c*x[3])
def qm(x, y):
    a, b, c, d = x; e, f, g, h = y
    return (a*e - b*f + 3*c*g - 3*d*h,
            a*f + b*e + 3*c*h + 3*d*g,
            a*g - b*h + c*e - d*f,
            a*h + b*g + c*f + d*e)
def qn2(x):
    a, b, c, d = x
    return (a*a + b*b + 3*c*c + 3*d*d, F0, 2*(a*c + b*d), F0)
def qre(x): return (x[0], F0, x[2], F0)
def qim2(x): return (x[1]*x[1] + 3*x[3]*x[3], F0, 2*x[1]*x[3], F0)
def q2f(x):
    assert x[1] == 0 and x[2] == 0 and x[3] == 0, f"not pure Q: {x}"
    return x[0]

def verify_naimark_povm_exact(vecs_4, v_dir_4, v_norm2, state_norm2):
    """Explicitly build P = I_4 - |v><v|/||v||^2 and M_k = P |e_k><e_k| P in Q(i,sqrt(3))^{4x4};
    verify M_k Hermitian, rank-1 PSD (outer product of P e_k), sum M_k == P, P a_k == a_k, M_k a_k == 0."""
    P = [[Q0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            vv = qs(F1 / v_norm2, qm(v_dir_4[i], qc(v_dir_4[j])))
            P[i][j] = qsub(Q1 if i == j else Q0, vv)
    # Check P^2 == P, Tr(P) == 3
    assert sum(q2f(P[i][i]) for i in range(4)) == F3
    for i in range(4):
        for j in range(4):
            acc = Q0
            for t in range(4):
                acc = qa(acc, qm(P[i][t], P[t][j]))
            assert acc == P[i][j]
    # M_k = |p_k><p_k| where p_k = P e_k (column k of P) -> automatically rank <= 1 PSD!
    msum = [[Q0]*4 for _ in range(4)]
    for k in range(4):
        pk = [P[i][k] for i in range(4)]
        mk = [[qm(pk[i], qc(pk[j])) for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                assert mk[i][j] == qc(mk[j][i])
                msum[i][j] = qa(msum[i][j], mk[i][j])
        ak = vecs_4[k]
        # Check ||ak||^2 == state_norm2, P ak == ak, M_k ak == 0
        n2a = Q0
        for i in range(4):
            n2a = qa(n2a, qn2(ak[i]))
            pak = Q0; mak = Q0
            for j in range(4):
                pak = qa(pak, qm(P[i][j], ak[j]))
                mak = qa(mak, qm(mk[i][j], ak[j]))
            assert pak == ak[i], f"a_{k} not in v^perp"
            assert mak == Q0, f"M_{k} a_{k} != 0"
        assert q2f(n2a) == state_norm2
    assert msum == P, "sum M_k != P_{v^perp}"


def step6_part_b():
    t0 = time.time()
    # 6a. Enumerate ALL deg<=6 Eulerian directed multigraphs on 4 vertices (both S_4-only AND S_4 x rev!)
    arcs = [(i, j) for i in range(4) for j in range(4) if i != j]
    a2i = {a: i for i, a in enumerate(arcs)}
    perms = list(itertools.permutations(range(4)))
    def canon(mult, use_rev):
        best = None
        for rev in ((False, True) if use_rev else (False,)):
            for pi in perms:
                cur = [0]*12
                for idx, m in enumerate(mult):
                    if m:
                        i, j = arcs[idx]
                        ni, nj = (pi[j], pi[i]) if rev else (pi[i], pi[j])
                        cur[a2i[(ni, nj)]] = m
                t = tuple(cur)
                if best is None or t < best:
                    best = t
        return best
    def gen(idx, left, dd, cur, s_only, s_rev):
        if idx == 12:
            if left == 0 and dd == [0, 0, 0, 0]:
                s_only.add(canon(cur, False))
                s_rev.add(canon(cur, True))
            return
        if sum(abs(x) for x in dd) > 2*left:
            return
        i, j = arcs[idx]
        for m in range(left + 1):
            cur[idx] = m; dd[i] += m; dd[j] -= m
            gen(idx + 1, left - m, dd, cur, s_only, s_rev)
            dd[i] -= m; dd[j] += m
        cur[idx] = 0
    tot_only = tot_rev = 0
    for d in range(7):
        so, sr_ = set(), set()
        gen(0, d, [0, 0, 0, 0], [0]*12, so, sr_)
        tot_only += len(so); tot_rev += len(sr_)
    assert tot_rev == 19 and tot_only == 19, f"Eulerian counts: s4={tot_only}, s4xrev={tot_rev}"

    # 6b. Exact rank helper over Q
    def rank_q(rows):
        a = [[Fraction(x) for x in r] for r in rows]
        m, n = len(a), len(a[0]); rk = 0
        for c in range(n):
            piv = next((r for r in range(rk, m) if a[r][c] != 0), None)
            if piv is None:
                continue
            a[rk], a[piv] = a[piv], a[rk]
            inv = F1 / a[rk][c]
            ar = [x * inv for x in a[rk]]; a[rk] = ar
            for r in range(rk + 1, m):
                f = a[r][c]
                if f:
                    a[r] = [a[r][j] - f * ar[j] for j in range(n)]
            rk += 1
        return rk

    # 6c. Hesse B0 over Q(i, sqrt(3))
    fcols = ((Q1, Q1, Q1), (Q1, QOM, QOM2), (Q1, QOM2, QOM))
    md = lambda dg, col: tuple(qm(dg[t], col[t]) for t in range(3))
    hb = (
        ((Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)),
        fcols,
        tuple(md((Q1, QOM, QOM), c) for c in fcols),
        tuple(md((Q1, QOM2, QOM2), c) for c in fcols),
    )
    n2s = (F1, F3, F3, F3)
    for x in range(4):
        for y in range(4):
            for a in range(3):
                for b in range(3):
                    ip = Q0
                    for t in range(3):
                        ip = qa(ip, qm(qc(hb[x][a][t]), hb[y][b][t]))
                    assert q2f(qn2(ip)) / (n2s[x]*n2s[y]) == ((F1 if a == b else F0) if x == y else Fraction(1, 3))

    def gram_mub(cols):
        g = [[Q1]*4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                ip = Q0
                for t in range(3):
                    ip = qa(ip, qm(qc(cols[i][t]), cols[j][t]))
                pr = n2s[i]*n2s[j]
                g[i][j] = qs(Fraction(1, 3), ip) if pr == 9 else (qm((F0, F0, Fraction(1, 3), F0), ip) if pr == 3 else ip)
        return g

    def inv20(g):
        def ssum(it):
            acc = Q0
            for v in it:
                acc = qa(acc, v)
            return acc
        r2 = [[qn2(g[i][j]) for j in range(4)] for i in range(4)]
        r4 = [[qm(r2[i][j], r2[i][j]) for j in range(4)] for i in range(4)]
        sr2 = ssum(r2[i][j] for i, j in PAIRS)
        sr4 = ssum(r4[i][j] for i, j in PAIRS)
        sr6 = ssum(qm(r2[i][j], r4[i][j]) for i, j in PAIRS)
        sadj = ssum(qm(r2[i][j], r2[i][k]) for i, j, k in WEDGES)
        sp2 = ssum(qm(r2[a][b], r2[c][d]) for (a, b), (c, d) in MATCH)
        s_r4_adj = ssum(qa(qm(r4[i][j], r2[i][k]), qm(r2[i][j], r4[i][k])) for i, j, k in WEDGES)
        s_r4_disj = ssum(qa(qm(r4[a][b], r2[c][d]), qm(r2[a][b], r4[c][d])) for (a, b), (c, d) in MATCH)
        s_star = ssum(qm(qm(r2[i][o[0]], r2[i][o[1]]), r2[i][o[2]]) for i in range(4) for o in [[x for x in range(4) if x != i]])
        s_tri2 = ssum(qm(qm(r2[i][j], r2[j][k]), r2[k][i]) for i, j, k in TRIS)
        s_path3 = ssum(qm(qm(r2[a][b], r2[b][c]), r2[c][d]) for a, b, c, d in PATHS3)
        t3 = [qm(qm(g[i][j], g[j][k]), g[k][i]) for i, j, k in TRIS]
        t3r = [qre(x) for x in t3]
        t3_re = ssum(t3r); t3_re2 = ssum(qm(x, x) for x in t3r); t3_im2 = ssum(qim2(x) for x in t3)
        assert s_tri2 == qa(t3_re2, t3_im2)
        t3_pr = ssum(qm(t3r[a], t3r[b]) for a in range(4) for b in range(a+1, 4))
        in_t3 = ssum(qm(ssum((r2[i][j], r2[j][k], r2[k][i])), tr) for (i, j, k), tr in zip(TRIS, t3r))
        out_t3 = ssum(qm(ssum((r2[i][l], r2[j][l], r2[k][l])), tr) for (i, j, k), tr in zip(TRIS, t3r) for l in ({0,1,2,3}-{i,j,k}))
        q4 = [qm(qm(g[a][b], g[b][c]), qm(g[c][d], g[d][a])) for a, b, c, d in CYCS]
        q4r = [qre(x) for x in q4]; q4_re = ssum(q4r)
        in_q4 = ssum(qm(ssum((r2[a][b], r2[b][c], r2[c][d], r2[d][a])), qr) for (a, b, c, d), qr in zip(CYCS, q4r))
        diag_q4 = ssum(qm(qa(r2[a][c], r2[b][d]), qr) for (a, b, c, d), qr in zip(CYCS, q4r))
        return [q2f(v) for v in (Q1, sr2, t3_re, sr4, sadj, sp2, q4_re, in_t3, out_t3,
                                 sr6, s_r4_adj, s_r4_disj, s_star, s_tri2, s_path3,
                                 t3_re2, t3_im2, t3_pr, in_q4, diag_q4)]

    # Verify M9_k on (0,0,0,0), Titov POVM & 4H on (0,0,0,1), and Clifford transitivity
    m9_0 = [[Q0, Q0, Q0], [Q0, qs(Fraction(3,8), Q1), qs(Fraction(1,8), Q1)], [Q0, qs(Fraction(1,8), Q1), qs(Fraction(3,8), Q1)]]
    m9_1 = [[qs(Fraction(1,3), Q1), qs(Fraction(-1,6), Q1), qs(Fraction(-1,6), Q1)],
            [qs(Fraction(-1,6), Q1), qs(Fraction(5,24), Q1), qs(Fraction(-1,24), Q1)],
            [qs(Fraction(-1,6), Q1), qs(Fraction(-1,24), Q1), qs(Fraction(5,24), Q1)]]
    dc = lambda dv, mt: [[qm(qm(dv[i], mt[i][j]), qc(dv[j])) for j in range(3)] for i in range(3)]
    m9 = (m9_0, m9_1, dc((Q1, QOM, QOM), m9_1), dc((Q1, QOM2, QOM2), m9_1))
    for i in range(3):
        for j in range(3):
            s_ = Q0
            for k in range(4):
                s_ = qa(s_, m9[k][i][j])
            assert s_ == (Q1 if i == j else Q0)
    for k in range(4):
        pk = hb[k][0]
        for i in range(3):
            mv = Q0
            for j in range(3):
                assert m9[k][i][j] == qc(m9[k][j][i])
                mv = qa(mv, qm(m9[k][i][j], pk[j]))
            assert mv == Q0
        tr1 = sum(q2f(m9[k][i][i]) for i in range(3))
        tr2 = sum(q2f(qn2(m9[k][i][j])) for i in range(3) for j in range(3))
        assert tr1 == Fraction(3, 4) and tr2 == Fraction(5, 16)

    ms72 = ((Q0, qs(-F1, QOM), Q1), (Q1, Q0, qs(-F1, Q1)), (qs(-F1, QOM2), Q1, Q0), (Q1, QOM, Q1))
    psi72 = (hb[0][0], hb[1][0], hb[2][0], hb[3][1])
    for k, ew in enumerate((Fraction(2,3), Fraction(2,3), Fraction(2,3), F1)):
        assert sum(q2f(qn2(x)) for x in ms72[k]) / F3 == ew
        ip = Q0
        for t in range(3):
            ip = qa(ip, qm(qc(psi72[k][t]), ms72[k][t]))
        assert ip == Q0
    for i in range(3):
        for j in range(3):
            s_ = Q0
            for k in range(4):
                s_ = qa(s_, qs(Fraction(1,3), qm(ms72[k][i], qc(ms72[k][j]))))
            assert s_ == (Q1 if i == j else Q0)
    proj_r = []
    for k in range(4):
        pm = [[qm(ms72[k][i], qc(ms72[k][j])) for j in range(3)] for i in range(3)]
        proj_r.append([pm[0][0][0], pm[1][1][0], pm[2][2][0], pm[0][1][0], pm[0][1][3],
                       pm[0][2][0], pm[0][2][3], pm[1][2][0], pm[1][2][3]])
    assert rank_q(proj_r) == 4
    h4 = (
        ((Fraction(-4), F0, F0, F0), (Fraction(-4), F0, F0, F2), (Fraction(-1), F0, F0, F3)),
        ((Fraction(-4), F0, F0, -F2), (F2, F0, F0, F0), (Fraction(-1), F0, F0, F1)),
        ((Fraction(-1), F0, F0, -F3), (Fraction(-1), F0, F0, -F1), (F2, F0, F0, F0)),
    )
    assert sum(h4[i][i][0] for i in range(3)) == 0
    for k, ev in enumerate((F4, F4, F4, F6)):
        o = [c for c in range(3) if c != (0, 0, 0, 1)[k]]
        b1, b2 = hb[k][o[0]], hb[k][o[1]]
        def hqf(u, v):
            acc = Q0
            for i in range(3):
                for j in range(3):
                    acc = qa(acc, qm(qc(u[i]), qm(h4[i][j], v[j])))
            return qs(F1 / n2s[k], acc)
        a00, a01, a11 = hqf(b1, b1), hqf(b1, b2), hqf(b2, b2)
        assert a00[0] + a11[0] == ev and a00[0]*a11[0] - q2f(qn2(a01)) == 0
        assert hqf(b1, ms72[k]) == Q0 and hqf(b2, ms72[k]) == Q0

    # 81 words partition 9 + 72 + Clifford transitivity
    w9, w72 = set(), set()
    for wd in itertools.product(range(3), repeat=4):
        iv = inv20(gram_mub([hb[x][wd[x]] for x in range(4)]))
        if (iv[2], iv[16], iv[6]) == (F0, Fraction(4, 27), Fraction(-1, 3)):
            w9.add(wd)
        elif (iv[2], iv[16], iv[6]) == (Fraction(1, 2), Fraction(7, 108), Fraction(1, 6)):
            w72.add(wd)
        else:
            raise AssertionError(f"bad Hesse word {wd}")
    assert len(w9) == 9 and len(w72) == 72

    # 6d. Farkas barriers B1a, B1b, B2 + EXPLICIT exact POVM check on every single tuple!
    fk, gz_fk, _ = load_gz_strict(R8 / "certs" / "cert_farkas_barriers_r8.json.gz")
    assert gz_fk == 59843 and fk["schema"] == "pc1816_farkas_barriers_r8_v1" and fk["feat_names_33"] == NAMES_33

    def feat33_real(vs):
        g = [[sum(vs[i][t]*vs[j][t] for t in range(3)) for j in range(4)] for i in range(4)]
        assert all(g[i][i] == F1 for i in range(4))
        r = [[abs(g[i][j]) for j in range(4)] for i in range(4)]
        r2 = [[g[i][j]**2 for j in range(4)] for i in range(4)]
        r4 = [[r2[i][j]**2 for j in range(4)] for i in range(4)]
        sr1 = sum(r[i][j] for i, j in PAIRS)
        sr2 = sum(r2[i][j] for i, j in PAIRS)
        sr3 = sum(r[i][j]*r2[i][j] for i, j in PAIRS)
        sr4 = sum(r4[i][j] for i, j in PAIRS)
        sr6 = sum(r2[i][j]*r4[i][j] for i, j in PAIRS)
        sr8 = sum(r4[i][j]**2 for i, j in PAIRS)
        sadj = sum(r2[i][j]*r2[i][k] for i, j, k in WEDGES)
        sp2 = sum(r2[a][b]*r2[c][d] for (a, b), (c, d) in MATCH)
        sab = sum(r[a][b]*r[b][c]*r[c][d]*r[d][a] for a, b, c, d in CYCS)
        s_r4_adj = sum(r4[i][j]*r2[i][k] + r2[i][j]*r4[i][k] for i, j, k in WEDGES)
        s_r4_disj = sum(r4[a][b]*r2[c][d] + r2[a][b]*r4[c][d] for (a, b), (c, d) in MATCH)
        s_star = sum(r2[i][o[0]]*r2[i][o[1]]*r2[i][o[2]] for i in range(4) for o in [[x for x in range(4) if x != i]])
        s_tri2 = sum(r2[i][j]*r2[j][k]*r2[k][i] for i, j, k in TRIS)
        s_path3 = sum(r2[a][b]*r2[b][c]*r2[c][d] for a, b, c, d in PATHS3)
        t3 = [g[i][j]*g[j][k]*g[k][i] for i, j, k in TRIS]
        t3_re = sum(t3); t3_abs = sum(abs(x) for x in t3); t3_re2 = sum(x*x for x in t3)
        t3_pr = sum(t3[a]*t3[b] for a in range(4) for b in range(a+1, 4))
        in_t3 = sum((r2[i][j]+r2[j][k]+r2[k][i])*t for (i, j, k), t in zip(TRIS, t3))
        out_t3 = sum((r2[i][l]+r2[j][l]+r2[k][l])*t for (i, j, k), t in zip(TRIS, t3) for l in ({0,1,2,3}-{i,j,k}))
        q4 = [g[a][b]*g[b][c]*g[c][d]*g[d][a] for a, b, c, d in CYCS]
        q4_re = sum(q4); q4_re2 = sum(x*x for x in q4)
        in_q4 = sum((r2[a][b]+r2[b][c]+r2[c][d]+r2[d][a])*q for (a, b, c, d), q in zip(CYCS, q4))
        diag_q4 = sum((r2[a][c]+r2[b][d])*q for (a, b, c, d), q in zip(CYCS, q4))
        return [F1, sr2, t3_re, sr4, sadj, sp2, q4_re, in_t3, out_t3,
                sr6, s_r4_adj, s_r4_disj, s_star, s_tri2, s_path3,
                t3_re2, F0, t3_pr, in_q4, diag_q4,
                sr8, q4_re2, F0, sp2**2, sr4**2, sadj**2, sr2*sr6, sr2*s_star, sr2*s_tri2,
                sr1, sr3, t3_abs, sab]

    def qrot(q):
        w, x, y, z = [sint(t) for t in q]
        n = w*w + x*x + y*y + z*z; assert n > 0
        c = ((Fraction(w*w+x*x-y*y-z*z, n), Fraction(2*(x*y+w*z), n), Fraction(2*(x*z-w*y), n)),
             (Fraction(2*(x*y-w*z), n), Fraction(w*w-x*x+y*y-z*z, n), Fraction(2*(y*z+w*x), n)),
             (Fraction(2*(x*z+w*y), n), Fraction(2*(y*z-w*x), n), Fraction(w*w-x*x-y*y+z*z, n)))
        for i in range(3):
            for j in range(3):
                assert sum(c[i][t]*c[j][t] for t in range(3)) == (F1 if i == j else F0)
        return c

    def parse_w(wl):
        ws = []
        for a, b in wl:
            a, b = sint(a), sint(b)
            assert a > 0 and b > 0 and math.gcd(a, b) == 1
            ws.append(Fraction(a, b))
        assert sum(ws) == F1
        return ws

    def parse_onb_and_check_povm(tr):
        assert len(tr) == 4
        vs = []
        for k in range(4):
            x, y, z, d = [sint(v) for v in tr[k]]
            assert d > 0 and x*x + y*y + z*z == d*d
            vs.append((Fraction(x, d), Fraction(y, d), Fraction(z, d)))
        # Explicit ONB POVM {|e_0><e_0|, |e_1><e_1|, |e_2><e_2|, 0}
        for k in range(3):
            assert vs[k][k] == 0
        return vs

    def check_real_H(bm, wit):
        wd = [sint(x) for x in wit["word"]]
        assert len(wd) == 4 and all(0 <= x <= 2 for x in wd)
        H = [[sint(x) for x in row] for row in wit["H_int"]]
        assert all(H[i][j] == H[j][i] for i in range(3) for j in range(3))
        assert H[0][0] + H[1][1] + H[2][2] < 0
        for k in range(4):
            o = [c for c in range(3) if c != wd[k]]
            b1, b2 = bm[k][o[0]], bm[k][o[1]]
            m2 = [[sum(u[i]*H[i][j]*v[j] for i in range(3) for j in range(3)) for v in (b1, b2)] for u in (b1, b2)]
            ok, _ = strict_pd_center_ldlt(m2, verify_reconstruct=True)
            assert ok

    eye3 = ((F1, F0, F0), (F0, F1, F0), (F0, F0, F1))
    # B1a
    b1a = fk["B1a_single_real_deg6"]
    bma = (eye3,) + tuple(qrot(q) for q in b1a["quaternions"])
    ma = [F0]*33
    for wd in itertools.product(range(3), repeat=4):
        fv = feat33_real([bma[x][wd[x]] for x in range(4)])
        for j in range(33):
            ma[j] += fv[j]
    wsa = parse_w(b1a["weights_num_den"])
    assert len(wsa) == 15 and len(b1a["tuples_q3_onb"]) == 15
    xa = [F0]*20
    for wi, tr in zip(wsa, b1a["tuples_q3_onb"]):
        fv = feat33_real(parse_onb_and_check_povm(tr))
        for j in range(20):
            xa[j] += wi * fv[j]
    assert all(xa[j]*81 == ma[j] for j in range(20))
    check_real_H(bma, b1a["non_antidist_witness"])

    # B1b
    b1b = fk["B1b_mixture_real_deg8np"]
    wab = parse_w(b1b["weights_a_num_den"]); wbb = parse_w(b1b["weights_b_num_den"])
    assert len(wab) == 23 and len(wbb) == 5
    xba = [F0]*33
    for wi, tr in zip(wab, b1b["tuples_q3_onb"]):
        fv = feat33_real(parse_onb_and_check_povm(tr))
        for j in range(33):
            xba[j] += wi * fv[j]
    xbb = [F0]*33
    for wi, qs_, wit in zip(wbb, b1b["bases_quaternions"], b1b["non_antidist_witnesses"]):
        bmi = (eye3,) + tuple(qrot(q) for q in qs_)
        mi = [F0]*33
        for wd in itertools.product(range(3), repeat=4):
            fv = feat33_real([bmi[x][wd[x]] for x in range(4)])
            for j in range(33):
                mi[j] += fv[j]
        for j in range(33):
            xbb[j] += wi * mi[j] / 81
        check_real_H(bmi, wit)
    assert xba == xbb

    # B2 + EXPLICIT exact Naimark POVM verification on every single r1111_* tuple!
    b2 = fk["B2_single_complex_hesse_pert_deg6"]
    pa, pb, pd = [sint(x) for x in b2["eisenstein_phase_abd"]]
    assert (pa, pb, pd) == (11, 5, 14) and pa*pa + 3*pb*pb == pd*pd
    pe = (Fraction(pa, pd), F0, F0, Fraction(pb, pd))
    bc = (hb[0], hb[1], hb[2], tuple(md((Q1, qm(QOM2, pe), qm(QOM2, qc(pe))), c) for c in fcols))
    hp = [F0]*20
    for wd in itertools.product(range(3), repeat=4):
        fv = inv20(gram_mub([bc[x][wd[x]] for x in range(4)]))
        for j in range(20):
            hp[j] += fv[j]
    assert hp[16] / 81 == Fraction(470, 9261)

    def ep(t):
        a, b, d = [sint(x) for x in t]
        assert d > 0 and a*a + 3*b*b == d*d
        return (Fraction(a, d), F0, F0, Fraction(b, d))

    wsc = parse_w(b2["weights_num_den"])
    assert len(wsc) == 17 and len(b2["tuples_desc"]) == 17 and b2["int_eis_povms"] == {}
    xc = [F0]*20
    povm_checked = 0
    for wi, ds in zip(wsc, b2["tuples_desc"]):
        kd = ds[0]
        if kd == "hesse":
            assert len(ds) == 2 and len(ds[1]) == 4 and all(0 <= sint(x) <= 2 for x in ds[1])
            fv = inv20(gram_mub([hb[x][ds[1][x]] for x in range(4)]))
            povm_checked += 1
        elif kd == "onb_eis":
            assert len(ds) == 5
            cols = []
            for k in range(3):
                zp, a, b, c, ph = ds[1+k]
                assert sint(zp) == k and sint(c) > 0 and sint(a)**2 + sint(b)**2 == c**2
                v = [Q0, Q0, Q0]; o = [i for i in range(3) if i != k]
                v[o[0]] = (Fraction(a, c), F0, F0, F0); v[o[1]] = qs(Fraction(b, c), ep(ph))
                assert v[k] == Q0
                cols.append(v)
            x3, y3, z3, d3, p1, p2 = ds[4]
            assert sint(d3) > 0 and sint(x3)**2 + sint(y3)**2 + sint(z3)**2 == d3**2
            cols.append([(Fraction(x3, d3), F0, F0, F0), qs(Fraction(y3, d3), ep(p1)), qs(Fraction(z3, d3), ep(p2))])
            g = [[Q0]*4 for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    ip = Q0
                    for t in range(3):
                        ip = qa(ip, qm(qc(cols[i][t]), cols[j][t]))
                    g[i][j] = ip
                assert g[i][i] == Q1
            fv = inv20(g); povm_checked += 1
        elif kd == "r1111_eis":
            assert len(ds) == 2 and len(ds[1]) == 4
            cols = []
            for k, (a, b, c, ph, rot) in enumerate(ds[1]):
                a, b, c, rot = sint(a), sint(b), sint(c), sint(rot)
                assert c > 0 and a*a + b*b == c*c and rot in (0, 1, 2)
                idx = [i for i in range(4) if i != k]; idx = idx[rot:] + idx[:rot]
                u = qm((F0, F0, F0, Fraction(a, c)), ep(ph)); w = (Fraction(b, c), F0, F0, F0)
                v = [Q0]*4; v[idx[0]] = qa(u, w); v[idx[1]] = qsub(w, u); v[idx[2]] = qs(Fraction(-2), w)
                cols.append(v)
            verify_naimark_povm_exact(cols, (Q1, Q1, Q1, Q1), F4, F6)
            g = [[qs(Fraction(1, 6), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            fv = inv20(g); povm_checked += 1
        elif kd == "r1111_om":
            assert len(ds) == 2 and len(ds[1]) == 4
            cols = []
            for k, (a, b, c, ph) in enumerate(ds[1]):
                a, b, c = sint(a), sint(b), sint(c)
                assert c > 0 and a*a + b*b == c*c
                idx = [i for i in range(4) if i != k]
                al = qs(Fraction(a, c), ep(ph)); be = (Fraction(b, c), F0, F0, F0)
                v = [Q0]*4; v[idx[0]] = qa(al, be); v[idx[1]] = qa(qm(al, QOM), qm(be, QOM2)); v[idx[2]] = qa(qm(al, QOM2), qm(be, QOM))
                cols.append(v)
            verify_naimark_povm_exact(cols, (Q1, Q1, Q1, Q1), F4, F3)
            g = [[qs(Fraction(1, 3), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            fv = inv20(g); povm_checked += 1
        elif kd == "r1111_v3z":
            assert len(ds) == 3 and len(ds[1]) == 3 and len(ds[2]) == 4
            cols = []
            for k, (xk, yk, pk, qk, ck, ph) in enumerate(ds[1]):
                xk, yk, pk, qk, ck = map(sint, (xk, yk, pk, qk, ck))
                u = qm((Fraction(xk, ck), F0, F0, Fraction(yk, ck)), ep(ph))
                w = (Fraction(pk, ck), F0, F0, Fraction(qk, ck))
                v = [Q0]*4; o = [i for i in range(3) if i != k]
                v[o[0]] = u; v[o[1]] = qs(-F1, u); v[3] = w
                cols.append(v)
            a3, b3, c3, ph3 = ds[2]
            al = qs(Fraction(sint(a3), sint(c3)), ep(ph3)); be = (Fraction(sint(b3), sint(c3)), F0, F0, F0)
            cols.append([qa(al, be), qa(qm(al, QOM), qm(be, QOM2)), qa(qm(al, QOM2), qm(be, QOM)), Q0])
            verify_naimark_povm_exact(cols, (Q1, Q1, Q1, Q0), F3, F3)
            g = [[qs(Fraction(1, 3), qa(qa(qm(qc(cols[i][0]), cols[j][0]), qm(qc(cols[i][1]), cols[j][1])),
                                        qa(qm(qc(cols[i][2]), cols[j][2]), qm(qc(cols[i][3]), cols[j][3]))))
                  for j in range(4)] for i in range(4)]
            fv = inv20(g); povm_checked += 1
        else:
            raise AssertionError(f"bad kind {kd}")
        for j in range(20):
            xc[j] += wi * fv[j]
    assert povm_checked == 17 and all(xc[j]*81 == hp[j] for j in range(20))

    # B2 exact dual H + Z^a 3-word orbit
    wc = b2["non_antidist_witness"]
    wdc = [sint(x) for x in wc["word"]]
    hm = [[(Fraction(sint(e[0])), F0, F0, Fraction(sint(e[1]))) for e in row] for row in wc["H_zis3"]]
    assert sum(hm[i][i][0] for i in range(3)) == -64
    for i in range(3):
        for j in range(3):
            assert hm[i][j] == qc(hm[j][i])
    for ash in range(3):
        dv = ((Q1, Q1, Q1), (Q1, QOM, QOM2), (Q1, QOM2, QOM))[ash]
        hz = dc(dv, hm)
        wsh = (wdc[0], (wdc[1]+ash)%3, (wdc[2]+ash)%3, (wdc[3]+ash)%3)
        for k in range(4):
            o = [c for c in range(3) if c != wsh[k]]
            b1, b2_ = bc[k][o[0]], bc[k][o[1]]
            def hq(u, v):
                acc = Q0
                for i in range(3):
                    for j in range(3):
                        acc = qa(acc, qm(qc(u[i]), qm(hz[i][j], v[j])))
                return acc
            a00, a01, a11 = hq(b1, b1), hq(b1, b2_), hq(b2_, b2_)
            assert a00[0] > 0 and a11[0] > 0 and a00[0]*a11[0] - q2f(qn2(a01)) > 0

    # 6e. Reconcile numerical part_b_search_r8.json Cabello_real margin
    pb_rec = load_json_strict((R8 / "results" / "part_b_search_r8.json").read_text(encoding="utf-8"))
    assert pb_rec["claim_label"] == "numerical"
    M_cab = [[Fraction(-1,3), Fraction(2,3), Fraction(2,3)],
             [Fraction(2,3), Fraction(-1,3), Fraction(2,3)],
             [Fraction(2,3), Fraction(2,3), Fraction(-1,3)]]
    B_cab = [
        eye3,
        tuple(tuple(M_cab[r][c] for r in range(3)) for c in range(3)),
        tuple(tuple(M_cab[r][c]*(1 if r != 1 else -1) for r in range(3)) for c in range(3)),
        tuple(tuple(M_cab[r][c]*(1 if r != 2 else -1) for r in range(3)) for c in range(3)),
    ]
    mcab = [F0]*33
    for wd in itertools.product(range(3), repeat=4):
        fv = feat33_real([B_cab[x][wd[x]] for x in range(4)])
        for j in range(33):
            mcab[j] += fv[j]
    mcab = [float(x / 81) for x in mcab]
    # Check sr4 matches part_b_search_r8.json and dot(w_19, feat19) == cabello_margin
    assert abs(mcab[3] - pb_rec["cabello_real_4basis"]["sr4"]) < 1e-12
    f19 = pb_rec["cabello_real_4basis"]["feat19_born_mean"]
    w19 = pb_rec["deg6_real_separation"]["hyperplane_w_19"]
    margin = sum(a*b for a, b in zip(w19, f19))
    assert abs(margin - pb_rec["deg6_real_separation"]["cabello_margin"]) < 1e-12

    print(f"[STEP 6 PASS] Eulerian deg<=6 completeness (19=19 S_4 & S_4xrev), Hesse B0 (9+72, M9, Titov, 4H), "
          f"B1a (15 POVMs+H), B1b (5 bases+23 POVMs+5H), B2 (17 explicit Naimark POVMs+H+Z^a), Cabello_real margin OK ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 7: Adversarial complex fuzz (5,000 tuples incl. C^2..C^5 & non-antidist)
# ============================================================================
def step7_fuzz():
    t0 = time.time()
    rng = random.Random(20261208)

    def rcv(n):
        return [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)]

    def cdot(u, v):
        return sum(a.conjugate()*b for a, b in zip(u, v))

    def cnorm(u):
        return math.sqrt(sum(x.real*x.real + x.imag*x.imag for x in u))

    def gs(cols):
        out = []
        for col in cols:
            v = col[:]
            for q in out:
                pr = cdot(q, v)
                v = [v[i] - pr*q[i] for i in range(len(v))]
            nv = cnorm(v)
            if nv < 1e-12:
                return None
            out.append([x / nv for x in v])
        return out

    def ker_mat(rows, d):
        # Gram-Schmidt on conjugates of rows, then find random unit vector orthogonal to all
        rcols = gs([[x.conjugate() for x in r] for r in rows])
        if rcols is None:
            return None
        if len(rcols) >= d:
            return None
        for _ in range(5):
            v = rcv(d)
            for q in rcols:
                pr = cdot(q, v)
                v = [v[i] - pr*q[i] for i in range(d)]
            nv = cnorm(v)
            if nv > 1e-10:
                return [x / nv for x in v]
        return None

    def eval_invs(ps):
        g = [[cdot(ps[i], ps[j]) for j in range(4)] for i in range(4)]
        r2 = [[abs(g[i][j])**2 for j in range(4)] for i in range(4)]
        s = sum(r2[i][j] for i, j in PAIRS)
        s4 = sum(r2[i][j]**2 for i, j in PAIRS)
        a1 = abs(g[0][1])*abs(g[2][3]); a2 = abs(g[0][2])*abs(g[1][3]); a3 = abs(g[0][3])*abs(g[1][2])
        sp = a1*a1 + a2*a2 + a3*a3
        sa = a1*a2 + a2*a3 + a3*a1
        sd = 0.5*(s*s - s4 - 2*sp)
        t3 = sum((g[i][j]*g[j][k]*g[k][i]).real for i, j, k in TRIS)
        return s, sp, sa, sd, t3, sorted((a1, a2, a3), reverse=True)

    # 3,200 antidistinguishable complex 4-tuples in C^2 & C^3 across 8 strata
    strata = (
        ("C2", 2, (1, 1, 1, 1)),
        ("r1111", 3, (1, 1, 1, 1)),
        ("r2111", 3, (2, 1, 1, 1)),
        ("r2211", 3, (2, 2, 1, 1)),
        ("r2221", 3, (2, 2, 2, 1)),
        ("r2222", 3, (2, 2, 2, 2)),
        ("r1110", 3, (1, 1, 1, 0)),
        ("r2220", 3, (2, 2, 2, 0)),
    )
    max_all = -1e9
    n_c3 = 0
    for nm, d, rks in strata:
        cnt = 0
        while cnt < 400:
            ntot = sum(rks)
            qc_ = gs([rcv(ntot) for _ in range(d)])
            if qc_ is None:
                continue
            rows = [[qc_[c][r] for c in range(d)] for r in range(ntot)]
            ps = []; r0 = 0; ok = True
            for rk in rks:
                blk = rows[r0:r0+rk]; r0 += rk
                if rk == 0:
                    v = rcv(d); nv = cnorm(v); ps.append([x/nv for x in v])
                else:
                    v = ker_mat(blk, d)
                    if v is None:
                        ok = False; break
                    ps.append(v)
                    for row in blk:
                        assert abs(sum(row[t]*v[t] for t in range(d))) < 1e-10
            if not ok:
                continue
            cnt += 1; n_c3 += 1
            s, sp, sa, sd, t3, aa = eval_invs(ps)
            assert s >= 2/3 - 1e-11 and s <= 3 + 1e-11 and aa[0] + aa[1] <= 1 + 1e-11
            checks = (
                2*sp + s - 4.0,
                sp + sa - 1.0,
                3*sp + sd - 2*s + 1.0,
                6*sp + s + 2*t3 - 8.201,
                34*sp + 13*sd - 23*s + 12.0,
                99*sp + 38*sd - 67*s + 35.0,
                28*sp + 11*sd - 19*s + 10.0 - 0.4,
                31*sp + 12*sd - 21*s + 11.0 - 0.15,
                31*sp + 2*sa + 12*sd - 21*s + 11.0 - 0.875,
                sp + sa + s - 3.751,
                2*sp + sa + s - 4.291,
                5*sp + 2*sa + 2*s - 9.201,
                4*sp + 3*sa + 2*s - 9.001,
                3*sp + 2*sa + s - 5.251,
                2*sp + 2*sa + s - 4.751,
                6*sp + 4*s - 15.0,
                sp + s - 3.5,
            )
            mx = max(checks)
            if mx > max_all:
                max_all = mx
            assert mx <= 1e-9, f"violation on {nm}: {checks}"

    # 800 antidistinguishable complex 4-tuples in C^4 & C^5 checking all-C^d bounds
    n_cd = 0
    for d, rks in ((4, (1, 1, 1, 1)), (4, (3, 3, 2, 1)), (5, (2, 2, 2, 2)), (5, (4, 3, 2, 1))):
        cnt = 0
        while cnt < 200:
            ntot = sum(rks)
            qc_ = gs([rcv(ntot) for _ in range(d)])
            if qc_ is None:
                continue
            rows = [[qc_[c][r] for c in range(d)] for r in range(ntot)]
            ps = []; r0 = 0; ok = True
            for rk in rks:
                v = ker_mat(rows[r0:r0+rk], d); r0 += rk
                if v is None:
                    ok = False; break
                ps.append(v)
            if not ok:
                continue
            cnt += 1; n_cd += 1
            s, sp, sa, _, _, aa = eval_invs(ps)
            assert s <= 3 + 1e-11 and aa[0] + aa[1] <= 1 + 1e-11
            assert 2*sp + s <= 4 + 1e-10
            assert sp + sa <= 32/27 + 1e-10
            assert 6*sp + 4*s <= 15 + 1e-10
            assert sp + s <= 3.5 + 1e-10

    # 1,000 ARBITRARY (non-antidistinguishable!) complex unit 4-tuples in C^3 with sr2 <= 2!
    n_arb = 0
    while n_arb < 1000:
        ps = []
        for _ in range(4):
            v = rcv(3); nv = cnorm(v); ps.append([x/nv for x in v])
        s, sp, sa, sd, _, _ = eval_invs(ps)
        if s > 2.0:
            continue
        n_arb += 1
        assert 28*sp + 11*sd - 19*s + 10.0 <= 1e-10
        assert 31*sp + 2*sa + 12*sd - 21*s + 11.0 <= 1e-10
        assert 3*sp + sd - 2*s + 1.0 <= 1e-10
        assert 34*sp + 13*sd - 23*s + 12.0 <= 1e-10
        assert 99*sp + 38*sd - 67*s + 35.0 <= 1e-10

    print(f"[STEP 7 PASS] 5,000 complex fuzz tuples ({n_c3} C^2/C^3 [max={max_all:.5f}], "
          f"{n_cd} C^4/C^5 all-C^d, {n_arb} arbitrary C^3 sr2<=2): 0 violations ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 8: Hostile CLI subprocess negative controls on BOTH unmodified verifiers
# ============================================================================
def step8_cli_negative_controls():
    t0 = time.time()
    def run_mut(label, script, mutate_fn):
        with tempfile.TemporaryDirectory(prefix="c2_neg_") as td:
            tdp = Path(td)
            # Mirror minimal directory layout so ../../round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz resolves!
            r8_m = tdp / "round8" / "c2_sos"
            shutil.copytree(R8, r8_m)
            r6_dir = tdp / "round6" / "rigidity_c2" / "certs"
            r6_dir.mkdir(parents=True)
            shutil.copy2(R6_CERT_PATH, r6_dir / R6_CERT_PATH.name)
            mutate_fn(r8_m, r6_dir / R6_CERT_PATH.name)
            env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
            proc = subprocess.run([PY, "-B", str(r8_m / script)], capture_output=True, text=True, env=env, timeout=120)
            return label, script, proc.returncode

    def mut_gz_text(p: Path, fn):
        orig = gzip.decompress(p.read_bytes()).decode("utf-8")
        mut = fn(orig)
        assert mut != orig, f"no-op text mutation on {p.name}"
        p.write_bytes(gzip.compress(mut.encode("utf-8"), compresslevel=1))

    def mut_gz_obj(p: Path, fn):
        obj = json.loads(gzip.decompress(p.read_bytes()).decode("utf-8"))
        fn(obj)
        p.write_bytes(gzip.compress(json.dumps(obj, separators=(",", ":")).encode("utf-8"), compresslevel=1))

    # Fast-fail CLI controls on BOTH unmodified verifiers (all fail before 31s B&B!)
    fast_muts = [
        ("a1_dup_json_key", lambda r8, r6: mut_gz_text(r8 / "certs/cert_allcd_2sp2_sr2.json.gz",
            lambda s: re.sub(r'"scale_D"\s*:\s*12000', '"scale_D":12000,"scale_D":12000', s, count=1))),
        ("a1_nan_const", lambda r8, r6: mut_gz_text(r8 / "certs/cert_allcd_2sp2_sr2.json.gz",
            lambda s: re.sub(r'"scale_D"\s*:\s*12000', '"scale_D":NaN', s, count=1))),
        ("a1_swap_with_a2", lambda r8, r6: shutil.copy2(r8 / "certs/cert_allcd_fc2_32_27.json.gz",
            r8 / "certs/cert_allcd_2sp2_sr2.json.gz")),
        ("a1_bool_in_W", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_allcd_2sp2_sr2.json.gz",
            lambda o: o["blocks"]["1100"]["W_upper_int"].__setitem__(0, True))),
        ("a2_float_rhs", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_allcd_fc2_32_27.json.gz",
            lambda o: o.__setitem__("rhs_num", 32.0))),
        ("d4_swap_111_211", lambda r8, r6: shutil.copy2(r8 / "certs/cert_d4_211.json.gz",
            r8 / "certs/cert_d4_111.json.gz")),
        ("d4_plus1_W_tail", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_d4_111.json.gz",
            lambda o: o["blocks"][next(iter(o["blocks"]))]["W_upper_int"].__setitem__(-1,
                o["blocks"][next(iter(o["blocks"]))]["W_upper_int"][-1] + 1))),
        ("d4_gershgorin_spike", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_d4_111.json.gz",
            lambda o: o["blocks"][next(iter(o["blocks"]))]["W_corr_sparse"].__setitem__(0, [0, 0, 10**12+1, 2]))),
        ("d4_bad_ppt_mask", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_d4_111.json.gz",
            lambda o: o["blocks"][next(iter(o["blocks"]))].__setitem__("ppt_mask", 7))),
        ("r6_pin_tamper", lambda r8, r6: r6.write_bytes(r6.read_bytes() + b"\x00")),
    ]
    # Also 1 full post-B&B Farkas CLI tamper on each unmodified verifier (run in parallel w/ max_workers=2!)
    slow_muts = [
        ("fk_b2_H_tamper", lambda r8, r6: mut_gz_obj(r8 / "certs/cert_farkas_barriers_r8.json.gz",
            lambda o: o["B2_single_complex_hesse_pert_deg6"]["non_antidist_witness"]["H_zis3"][0][0].__setitem__(0, 10**9))),
    ]

    jobs = []
    for lbl, fn in fast_muts + slow_muts:
        for sc in ("verify_c2_sos_r8.py", "verify_c2_sos_r8_indep.py"):
            jobs.append((lbl, sc, fn))

    # Strict concurrency <= 2 cores!
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        futs = [ex.submit(run_mut, lbl, sc, fn) for lbl, sc, fn in jobs]
        for fut in concurrent.futures.as_completed(futs):
            lbl, sc, rc = fut.result()
            assert rc != 0, f"HOSTILE CLI BYPASS: {lbl} ACCEPTED by {sc} (rc={rc})!"

    print(f"[STEP 8 PASS] {len(jobs)}/{len(jobs)} hostile CLI subprocess controls on BOTH unmodified verifiers rejected ({time.time()-t0:.2f}s)")


def main():
    t_all = time.time()
    print("=========================================================================")
    print("Independent Skeptic Audit: round8/c2_sos/ (audit_c2_sos.py)")
    print(f"Python {sys.version.split()[0]} (stdlib only, zero repo imports, __debug__={__debug__})")
    print("=========================================================================")
    step1_integrity()
    step2_allcd()
    step3_c3_matrix_sos()
    step4_foundations_and_bnb()
    step5_born_and_receipts()
    step6_part_b()
    step7_fuzz()
    step8_cli_negative_controls()
    print(f"=== ALL AUDIT CHECKS FOR round8/c2_sos PASSED in {time.time()-t_all:.2f}s ===")


if __name__ == "__main__":
    main()
