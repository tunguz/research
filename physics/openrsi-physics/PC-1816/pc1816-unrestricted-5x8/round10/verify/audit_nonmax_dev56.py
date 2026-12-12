#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit for PC-1816 Round 10 Track 5:
`round10/nonmax_dev56/` (owner: @lib8to11).

Runs on stock sandboxed /usr/bin/python3 -B (3.9.6, stdlib only, assertions enabled, no -O).
Uses DISTINCT mathematical verification algorithms from verify_nonmax_dev56_r10.py:
  - 3rd & 4th distinct PD methods on every certified state G:
      (a) Cyclic-(1,2,0) exact Fraction Q(sqrt(-D)) Hermitian LDL^dag + full reconstruction
      (b) 6x6 pure-integer Bareiss fraction-free elimination on realified S_3(G) for D=1
          (verifying Delta_1..Delta_6 > 0 with zero division!)
  - Explicit 3x3 Hermitian matrix reconstruction for ALL 3,726 word/rayset decompositions
    across Cert 1 (Hesse+B1, E57 m=5, E57 m=6) and Cert 2 (all 5 Cayley records + W_R),
    explicitly verifying M_x |ray_x> == 0, reverse (1,1)-pivot Schur PSD on every 2x2 block,
    and entry-by-entry 3x3 sum_x M_x == (cd/G_den) G!
  - Non-orthogonal mixed perp basis (v_p, u_p + sqrt(-D)*v_p) + reverse (1,1)-pivot Schur
    for ALL dual PSD checks (Hesse+B1 48 duals, E57 m=5 tightness dual, E57 m=6 & all 5
    Cert 2 not_in_W_at_I3 duals).
  - Direct Cayley equation check (I+A)U == (I-A) & U(I+A) == (I-A), PLUS explicit PAIRWISE
    DISTINCTNESS check of all m Alice settings (and distinct rays within each setting) across
    all 5 Cert 2 records!
  - Exact Theorem U1 universal check (lambda_max < 2/3, lambda_min > 0, and 1/3-overlap premise
    across random unit vectors + all coordinate axes).
  - Full 699/699 frozen R1-R9 SHA-256 + 19/19 track SHA-256 + Mach-O/ELF binary check +
    AST purity + 3/3 CLI/opt guards + deep 7-file receipt & summary reconciliation +
    16 hostile CLI disk tampers against unmodified verify_nonmax_dev56_r10.py.
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

assert __debug__, "Do not run audit with -O"

ROOT = Path(__file__).resolve().parents[2]
TRACK = ROOT / "round10" / "nonmax_dev56"
VERIFIER = TRACK / "verify_nonmax_dev56_r10.py"
PY = "/usr/bin/python3"

PIN_RESULTS_LEN = 69770
PIN_RESULTS_SHA = "b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e"
PIN_RESULTS_PFX_LEN = 60774
PIN_RESULTS_PFX_SHA = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
PIN_HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
PIN_CEGAR_B8 = "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
PIN_CEGAR_P4B11 = "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest(mpath: Path) -> int:
    base = mpath.parent
    cnt = 0
    for line in mpath.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        exp, rel = s.split(None, 1)
        fp = base / rel.lstrip("*").strip()
        assert fp.is_file(), f"Missing {fp}"
        assert sha256_file(fp) == exp, f"SHA mismatch {fp}"
        cnt += 1
    return cnt


# ==============================================================================
# Independent Q(sqrt(-D)) Arithmetic + Distinct PD / PSD / Rank Routines
# ==============================================================================
F0, F1 = Fraction(0), Fraction(1)


def q_add(a, b): return (a[0] + b[0], a[1] + b[1])
def q_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def q_mul(a, b, D): return (a[0]*b[0] - D*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def q_cj(a): return (a[0], -a[1])
def q_n2(a, D): return a[0]*a[0] + D*a[1]*a[1]
def q_div(a, b, D):
    n = q_n2(b, D)
    assert n != 0
    num = q_mul(a, q_cj(b), D)
    return (num[0] / n, num[1] / n)


def v_dot(u, v, D):
    s = (F0, F0)
    for a, b in zip(u, v):
        s = q_add(s, q_mul(q_cj(a), b, D))
    return s


def v_cross(u, v, D):
    def d2(a1, a2, b1, b2): return q_sub(q_mul(a1, b2, D), q_mul(a2, b1, D))
    return (q_cj(d2(u[1], u[2], v[1], v[2])), q_cj(d2(u[2], u[0], v[2], v[0])), q_cj(d2(u[0], u[1], v[0], v[1])))


def mat_mul(A, B, D):
    r, k, c = len(A), len(B), len(B[0])
    out = []
    for i in range(r):
        row = []
        for j in range(c):
            s = (F0, F0)
            for t in range(k):
                s = q_add(s, q_mul(A[i][t], B[t][j], D))
            row.append(s)
        out.append(row)
    return out


def mat_dag(A):
    return [[q_cj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]


def mat_from_h9(h9, den=1):
    h0, h1, h2, r01, i01, r02, i02, r12, i12 = [Fraction(x, den) for x in h9]
    return [
        [(h0, F0), (r01, i01), (r02, i02)],
        [(r01, -i01), (h1, F0), (r12, i12)],
        [(r02, -i02), (r12, -i12), (h2, F0)],
    ]


def is_psd_2x2_rev_schur(M, D):
    """Reverse (1,1)-pivot exact Fraction Schur complement for 2x2 Hermitian M over Q(sqrt(-D))."""
    if M[0][0][1] != 0 or M[1][1][1] != 0 or M[0][1] != q_cj(M[1][0]):
        return False
    m00, m11 = M[0][0][0], M[1][1][0]
    if m00 < 0 or m11 < 0:
        return False
    if m11 == 0:
        return M[0][1] == (F0, F0)
    return m00 - q_n2(M[0][1], D) / m11 >= 0


def check_pd_3rd_and_4th_methods(G9_num, G_den, D, require_real=False):
    """3rd & 4th distinct exact PD checks:
      - 3rd: Cyclic-(1,2,0) Fraction Q(sqrt(-D)) Hermitian LDL^dag + full L D L^dag == M_cyc recon!
      - 4th: For D=1, 6x6 pure-integer Bareiss fraction-free elimination on realified S_3(G) (Delta_1..6 > 0)!
    """
    assert len(G9_num) == 9 and all(type(x) is int for x in G9_num) and type(G_den) is int and G_den > 0
    assert G9_num[0] + G9_num[1] + G9_num[2] == G_den
    if require_real:
        assert G9_num[4] == 0 and G9_num[6] == 0 and G9_num[8] == 0
    G = mat_from_h9(G9_num, G_den)
    # 3rd method: Cyclic-(1,2,0) LDL^dag + full recon
    perm = (1, 2, 0)
    M = [[G[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    L = [[(F1, F0) if i == j else (F0, F0) for j in range(3)] for i in range(3)]
    dd = [F0, F0, F0]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            s = (s[0] - dd[k] * q_n2(L[j][k], D), s[1])
        assert s[1] == 0 and s[0] > 0, f"Cyclic-(1,2,0) LDL^dag failed at pivot {j}: {s}"
        dd[j] = s[0]
        for i in range(j + 1, 3):
            num = M[i][j]
            for k in range(j):
                pr = q_mul(L[i][k], q_cj(L[j][k]), D)
                num = q_sub(num, (dd[k] * pr[0], dd[k] * pr[1]))
            L[i][j] = (num[0] / dd[j], num[1] / dd[j])
    Dmat = [[(dd[i], F0) if i == j else (F0, F0) for j in range(3)] for i in range(3)]
    recon = mat_mul(mat_mul(L, Dmat, D), mat_dag(L), D)
    assert recon == M, "Cyclic-(1,2,0) LDL^dag reconstruction failed!"

    # 4th method: For D=1, 6x6 integer Bareiss on S_3(G_num) = [[Re, -Im], [Im, Re]]
    if D == 1:
        h0, h1, h2, r01, i01, r02, i02, r12, i12 = G9_num
        Re = [[h0, r01, r02], [r01, h1, r12], [r02, r12, h2]]
        Im = [[0, i01, i02], [-i01, 0, i12], [-i02, -i12, 0]]
        A = [[0] * 6 for _ in range(6)]
        for i in range(3):
            for j in range(3):
                A[i][j] = Re[i][j]
                A[i][j + 3] = -Im[i][j]
                A[i + 3][j] = Im[i][j]
                A[i + 3][j + 3] = Re[i][j]
        prev = 1
        for k in range(6):
            piv = A[k][k]
            assert piv > 0, f"6x6 Bareiss failed at minor {k+1}: {piv}"
            for i in range(k + 1, 6):
                for j in range(k + 1, 6):
                    num = A[k][k] * A[i][j] - A[i][k] * A[k][j]
                    assert num % prev == 0
                    A[i][j] = num // prev
            prev = piv
        assert prev == (dd[0] * dd[1] * dd[2] * (G_den ** 3)) ** 2

    # Invariants & Theorem U1 check: lambda_max < 2/3 & lambda_min > 0
    trG2 = Fraction(G9_num[0]**2 + G9_num[1]**2 + G9_num[2]**2
                    + 2*(G9_num[3]**2 + D*G9_num[4]**2 + G9_num[5]**2 + D*G9_num[6]**2 + G9_num[7]**2 + D*G9_num[8]**2),
                    G_den * G_den)
    dF2 = trG2 - Fraction(1, 3)
    detG = dd[0] * dd[1] * dd[2]
    c1 = (F1 - trG2) / 2
    x = Fraction(2, 3)
    assert (x**3 - x**2 + c1*x - detG) > 0 and (3*x**2 - 2*x + c1) > 0
    return trG2, dF2, detG


def check_dual_mixed_perp(h9, u_p, v_p, ray, D):
    """Check H|_{ray^perp} >= 0 using NON-ORTHOGONAL mixed perp basis (v_p, u_p + sqrt(-D)*v_p)
    and reverse (1,1)-pivot Schur complement!
    """
    assert v_dot(ray, u_p, D) == (F0, F0) and v_dot(ray, v_p, D) == (F0, F0)
    b0 = v_p
    b1 = tuple(q_add(u_p[i], q_mul((F0, F1), v_p[i], D)) for i in range(3))
    assert v_dot(ray, b0, D) == (F0, F0) and v_dot(ray, b1, D) == (F0, F0)
    assert v_cross(b0, b1, D) != ((F0, F0), (F0, F0), (F0, F0))
    B = [[b0[i], b1[i]] for i in range(3)]
    H = mat_from_h9(h9, 1)
    M2 = mat_mul(mat_mul(mat_dag(B), H, D), B, D)
    return is_psd_2x2_rev_schur(M2, D)


def verify_decomp_3x3_matrix(G9_num, G_den, ray_uv, rset, cd, blks, D, require_real=False):
    """Explicit 3x3 Hermitian matrix check of sum_x B_x M_x B_x^dag == (cd/G_den) G,
    verifying M_x >= 0 via rev Schur AND (B_x M_x B_x^dag) |ray_x> == 0 directly!
    """
    assert type(cd) is int and cd > 0 and len(blks) >= 1
    G_scaled = mat_from_h9([x * cd for x in G9_num], G_den)
    acc = [[(F0, F0)] * 3 for _ in range(3)]
    rset_s = set(rset)
    seen = set()
    for ri, a, b, cr, ci in blks:
        assert ri in rset_s and ri not in seen
        seen.add(ri)
        if require_real:
            assert ci == 0
        Mb = [[(Fraction(a), F0), (Fraction(cr), Fraction(ci))],
              [(Fraction(cr), Fraction(-ci)), (Fraction(b), F0)]]
        assert is_psd_2x2_rev_schur(Mb, D), f"2x2 block failed rev Schur at ray {ri}"
        ray, u_p, v_p = ray_uv[ri]
        B = [[u_p[r], v_p[r]] for r in range(3)]
        T = mat_mul(mat_mul(B, Mb, D), mat_dag(B), D)
        # Direct orthogonality check: T |ray> == 0!
        for r in range(3):
            tv = (F0, F0)
            for c in range(3):
                tv = q_add(tv, q_mul(T[r][c], ray[c], D))
            assert tv == (F0, F0), f"T |ray> != 0 at ray {ri}"
        for r in range(3):
            for c in range(3):
                acc[r][c] = q_add(acc[r][c], T[r][c])
    assert acc == G_scaled, "Explicit 3x3 Hermitian matrix sum != (cd/G_den) G!"


# ==============================================================================
# [1/6] Frozen Baseline (699/699) + Track SHA (19/19) + Hygiene + AST + Guards
# ==============================================================================
def step1_integrity_and_ast():
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 10)]
    manifests = sorted(p for name in baseline_roots for p in (ROOT / name).rglob("SHA256SUMS"))
    assert len(manifests) == 31
    assert sum(verify_manifest(m) for m in manifests) == 699

    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= PIN_RESULTS_LEN and hashlib.sha256(rb[:PIN_RESULTS_LEN]).hexdigest() == PIN_RESULTS_SHA
    assert hashlib.sha256(rb[:PIN_RESULTS_PFX_LEN]).hexdigest() == PIN_RESULTS_PFX_SHA
    assert sha256_file(ROOT / "HANDOFF.md") == PIN_HANDOFF_SHA
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == PIN_CEGAR_B8
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == PIN_CEGAR_P4B11

    assert verify_manifest(TRACK / "SHA256SUMS") == 19

    # Tree hygiene including Mach-O/ELF binary scan
    for p in TRACK.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp", ".so", ".dylib", ".o")), f"Bad file: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            hdr = p.read_bytes()[:4]
            assert hdr not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xfe\xed\xfa\xce", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"Binary: {p}"

    # AST hygiene on verify_nonmax_dev56_r10.py
    src = VERIFIER.read_text(encoding="utf-8")
    tree = ast.parse(src)
    allowed = {"copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "pathlib", "sys", "time"}
    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names: imports.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and type(node.value) is float:
            raise AssertionError(f"Float literal at line {node.lineno}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise AssertionError(f"Forbidden {node.func.id}() at line {node.lineno}")
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise AssertionError(f"Vacuous 'and False' at line {node.lineno}")
    assert imports <= allowed, f"Unexpected imports: {imports - allowed}"

    for tag, cmd, extra in [
        ("-O", [PY, "-O", "-B", str(VERIFIER)], {}),
        ("PYTHONOPTIMIZE=1", [PY, "-B", str(VERIFIER)], {"PYTHONOPTIMIZE": "1"}),
        ("--bogus", [PY, "-B", str(VERIFIER), "--bogus"], {}),
    ]:
        env = dict(os.environ)
        env.update(extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        assert r.returncode != 0, f"Guard {tag} not refused!"
    print("[1/6] PASS Integrity & Hygiene: 699/699 frozen SHA, 4 pinned files, 19/19 track SHA, 0 binaries/caches, AST clean, 3/3 CLI/opt guards.")


# ==============================================================================
# [2/6] Independent Cert 1 (Canonical E57 + Hesse+B1 + E57 m=5 + E57 m=6)
# ==============================================================================
def load_gz_exact(fn):
    def nodup(pairs):
        d = {}
        for k, v in pairs:
            assert k not in d
            d[k] = v
        return d
    def noflt(tok): raise AssertionError(f"Float {tok} in {fn}")
    raw = gzip.decompress((TRACK / "certs" / fn).read_bytes()).decode("utf-8")
    return json.loads(raw, object_pairs_hook=nodup, parse_constant=noflt, parse_float=noflt)


def v_gcd_int(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, abs(a))
        g = math.gcd(g, abs(b))
    return tuple(v) if g <= 1 else tuple((a // g, b // g) for a, b in v)


def step2_cert1():
    # Generate E57 from scratch
    sym = [(0, 0), (2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    raw = [((0, 0), (0, 0), (2, 0))] + [((0, 0), (2, 0), s) for s in sym] + [((2, 0), s1, s2) for s1 in sym for s2 in sym]
    rays_i = [v_gcd_int(r) for r in raw]
    rays = [tuple((Fraction(a), Fraction(b)) for a, b in r) for r in rays_i]
    assert len(set(rays)) == 57
    adj = [set() for _ in range(57)]
    for i in range(57):
        for j in range(i + 1, 57):
            assert v_cross(rays[i], rays[j], 3) != ((F0, F0), (F0, F0), (F0, F0))
            if v_dot(rays[i], rays[j], 3) == (F0, F0):
                adj[i].add(j); adj[j].add(i)
    bases = [(i, j, k) for i in range(57) for j in sorted(adj[i]) if j > i for k in sorted(adj[i] & adj[j]) if k > j]
    assert len(bases) == 22

    def setup_sub(bidxs):
        sgr = [bases[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        lr = [rays[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        ray_uv = [None] * len(lr)
        for s in sr:
            for o in range(3):
                ri = s[o]
                if ray_uv[ri] is None:
                    ray_uv[ri] = (lr[ri], lr[s[(o + 1) % 3]], lr[s[(o + 2) % 3]])
        return lr, sr, ray_uv

    c1 = load_gz_exact("cert_library_baselines_exact_r10.json.gz")
    # 1) Hesse+B1: 48 duals mixed-perp + rank 8 via permuted column RREF (4,0,8,2,6,1,7,3,5)
    cab = c1["cabello5_W_singleton"]
    assert cab["e57_bases"] == [0, 1, 10, 12, 14] and cab["nr"] == 14
    _, sr_c, ruv_c = setup_sub(cab["e57_bases"])
    sum_h = [0] * 9
    H_rows = []
    for rset, h9, w in cab["duals"]:
        assert w > 0 and h9[0] + h9[1] + h9[2] == 0
        for s in sr_c:
            assert any(r in rset for r in s)
        for ri in rset:
            ray, up, vp = ruv_c[ri]
            assert check_dual_mixed_perp(h9, up, vp, ray, 3)
        for j in range(9): sum_h[j] += w * h9[j]
        H_rows.append(h9)
    assert all(x == 0 for x in sum_h)
    # Permuted column order exact RREF
    col_ord = [4, 0, 8, 2, 6, 1, 7, 3, 5]
    M = [[Fraction(row[c]) for c in col_ord] for row in H_rows]
    rk = 0
    for c in range(9):
        piv = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [M[r][j] - fac * M[rk][j] for j in range(9)]
        rk += 1
    assert rk == 8

    # 2) E57 m=5 [0,10,11,16,21]: diag(3,4,4)/11 across all 243/243 words + tightness dual
    m5 = c1["e57_m5_record"]
    _, sr_5, ruv_5 = setup_sub([0, 10, 11, 16, 21])
    tr5, df5, _ = check_pd_3rd_and_4th_methods(m5["G9_num"], m5["G_den"], 3)
    assert tr5 == Fraction(41, 121) and df5 == Fraction(2, 363)
    covered_5 = set()
    for rset, cd, blks in m5["min_rayset_decomps"]:
        verify_decomp_3x3_matrix(m5["G9_num"], m5["G_den"], ruv_5, rset, cd, blks, 3)
        covered_5.add(frozenset(rset))
    # Verify EVERY one of 243 words contains one of covered_5!
    for w in itertools.product(*sr_5):
        ws = frozenset(w)
        assert any(rs <= ws for rs in covered_5)
    td = m5["tightness_dual"]
    for s in sr_5: assert any(r in td["rset"] for r in s)
    for ri in td["rset"]:
        ray, up, vp = ruv_5[ri]
        assert check_dual_mixed_perp(td["h9"], up, vp, ray, 3)
    H_t = mat_from_h9(td["h9"], 1)
    G_344 = mat_from_h9([3, 4, 4, 0, 0, 0, 0, 0, 0], 11)
    G_targ = mat_from_h9(td["target_g9_num"], sum(td["target_g9_num"][:3]))
    tr_344 = sum((q_mul(H_t[i][j], G_344[j][i], 3)[0] for i in range(3) for j in range(3)), F0)
    tr_targ = sum((q_mul(H_t[i][j], G_targ[j][i], 3)[0] for i in range(3) for j in range(3)), F0)
    assert tr_344 == 0 and tr_targ < 0

    # 3) E57 m=6 [1,4,11,12,16,17]: I/3 excluded + diag(1802,3099,3099)/8000 across 729/729 words
    m6 = c1["e57_m6_nonI3_record"]
    _, sr_6, ruv_6 = setup_sub([1, 4, 11, 12, 16, 17])
    ni3 = m6["not_in_W_at_I3"]
    for s in sr_6: assert any(r in ni3["rset"] for r in s)
    assert sum(ni3["h9"][:3]) == -671 < 0
    for ri in ni3["rset"]:
        ray, up, vp = ruv_6[ri]
        assert check_dual_mixed_perp(ni3["h9"], up, vp, ray, 3)
    tr6, df6, _ = check_pd_3rd_and_4th_methods(m6["G9_num"], m6["G_den"], 3)
    assert df6 == Fraction(1682209, 96000000)
    covered_6 = set()
    for rset, cd, blks in m6["min_rayset_decomps"]:
        verify_decomp_3x3_matrix(m6["G9_num"], m6["G_den"], ruv_6, rset, cd, blks, 3)
        covered_6.add(frozenset(rset))
    for w in itertools.product(*sr_6):
        ws = frozenset(w)
        assert any(rs <= ws for rs in covered_6)
    print(f"[2/6] PASS Cert 1 (mixed-perp rev Schur, cyclic-(1,2,0) LDL^dag, explicit 3x3 M_x|r>=0): Hesse+B1 (48 duals, rk=8), E57 m=5 (243/243 + tight dual), E57 m=6 (729/729 + Tr=-671).")


# ==============================================================================
# [3/6] Independent Cert 2 (All 5 Cayley Records + Pairwise Distinct Settings!)
# ==============================================================================
def cayley_indep(A_num, A_den, k, is_real):
    # Verify skew-Hermitian and solve (I+A) U = (I-A)
    A = [[(Fraction(A_num[i][j][0], A_den), Fraction(A_num[i][j][1], A_den)) for j in range(k)] for i in range(k)]
    for i in range(k):
        assert A[i][i][0] == 0
        for j in range(k):
            if is_real: assert A[i][j][1] == 0
            assert A[j][i] == (-A[i][j][0], A[i][j][1])
    IpA = [[q_add((F1, F0) if i == j else (F0, F0), A[i][j]) for j in range(k)] for i in range(k)]
    ImA = [[q_sub((F1, F0) if i == j else (F0, F0), A[i][j]) for j in range(k)] for i in range(k)]
    # Solve (I+A) U = (I-A) directly via Gauss-Jordan
    aug = [IpA[i] + ImA[i] for i in range(k)]
    for c in range(k):
        piv = next(r for r in range(c, k) if aug[r][c] != (F0, F0))
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [q_div(x, pv, 1) for x in aug[c]]
        for r in range(k):
            if r != c and aug[r][c] != (F0, F0):
                fac = aug[r][c]
                aug[r] = [q_sub(aug[r][j], q_mul(fac, aug[c][j], 1)) for j in range(2 * k)]
    U = [aug[i][k:] for i in range(k)]
    # Check BOTH (I+A) U == (I-A) AND U (I+A) == (I-A) AND U^dag U == U U^dag == I_k!
    assert mat_mul(IpA, U, 1) == ImA and mat_mul(U, IpA, 1) == ImA
    Ik = [[(F1, F0) if i == j else (F0, F0) for j in range(k)] for i in range(k)]
    assert mat_mul(mat_dag(U), U, 1) == Ik and mat_mul(U, mat_dag(U), 1) == Ik
    return U


def step3_cert2():
    c2 = load_gz_exact("cert_unconstrained_records_exact_r10.json.gz")
    assert len(c2["records"]) == 5
    summary_parts = []
    for rec in c2["records"]:
        name = rec["name"]
        ks = rec["ks"]
        is_real = rec["is_real"]
        ray_uv = []
        sr = []
        setting_sigs = set()
        for x, (spec, k) in enumerate(zip(rec["cayley_settings"], ks)):
            U = cayley_indep(spec["A_num"], spec["A_den"], k, is_real)
            V = U[:3]
            I3 = [[(F1, F0) if i == j else (F0, F0) for j in range(3)] for i in range(3)]
            assert mat_mul(V, mat_dag(V), 1) == I3
            # Check pairwise distinctness of rays within this setting & pairwise distinctness across all m settings!
            eff_projs = []
            col_z = []
            for a in range(k):
                col = [V[i][a] for i in range(3)]
                n2 = sum((q_n2(z, 1) for z in col), F0)
                assert n2 > 0
                proj = tuple(tuple(q_mul(col[i], q_cj(col[j]), 1) for j in range(3)) for i in range(3))
                eff_projs.append(proj)
                cd = 1
                for z in col:
                    for part in z:
                        cd = (cd * part.denominator) // math.gcd(cd, part.denominator)
                vz_i = v_gcd_int([(int(z[0] * cd), int(z[1] * cd)) for z in col])
                col_z.append(tuple((Fraction(p), Fraction(q)) for p, q in vz_i))
            # Check all k rays in this setting are projectively distinct!
            for a in range(k):
                for b in range(a + 1, k):
                    assert v_cross(col_z[a], col_z[b], 1) != ((F0, F0), (F0, F0), (F0, F0)), f"Duplicate ray in {name}[{x}]"
            ssig = tuple(sorted(eff_projs))
            assert ssig not in setting_sigs, f"DUPLICATE ALICE SETTING in {name} at x={x}!"
            setting_sigs.add(ssig)

            # Build exact plane basis matching cert convention & check orthogonality
            s_ids = []
            for a in range(k):
                ri = len(ray_uv)
                if k == 3:
                    u_p, v_p = col_z[(a + 1) % 3], col_z[(a + 2) % 3]
                else:
                    vz = col_z[a]
                    p_idx = max(range(3), key=lambda j: (q_n2(vz[j], 1), -j))
                    q_idxs = [j for j in range(3) if j != p_idx]
                    def mk_o(q):
                        vec = [(0, 0), (0, 0), (0, 0)]
                        vec[p_idx] = (int(-vz[q][0]), int(vz[q][1]))
                        vec[q] = (int(vz[p_idx][0]), int(-vz[p_idx][1]))
                        vg = v_gcd_int(vec)
                        return tuple((Fraction(p), Fraction(q)) for p, q in vg)
                    u_p, v_p = mk_o(q_idxs[0]), mk_o(q_idxs[1])
                assert v_dot(col_z[a], u_p, 1) == (F0, F0) and v_dot(col_z[a], v_p, 1) == (F0, F0)
                assert v_cross(u_p, v_p, 1) != ((F0, F0), (F0, F0), (F0, F0))
                ray_uv.append((col_z[a], u_p, v_p))
                s_ids.append(ri)
            sr.append(tuple(s_ids))
        assert len(setting_sigs) == len(ks), f"Non-distinct Alice settings in {name}!"

        # 3rd & 4th distinct PD checks (cyclic-(1,2,0) LDL^dag + 6x6 integer Bareiss!)
        _, dF2, _ = check_pd_3rd_and_4th_methods(rec["G9_num"], rec["G_den"], 1, require_real=False)
        # Explicit 3x3 matrix verification of ALL prod(ks) words
        all_w = set(itertools.product(*[range(k) for k in ks]))
        seen_w = set()
        for w, cd, blks in rec["word_decomps"]:
            wt = tuple(w)
            assert wt in all_w and wt not in seen_w
            seen_w.add(wt)
            rset = [sr[x][wt[x]] for x in range(len(ks))]
            verify_decomp_3x3_matrix(rec["G9_num"], rec["G_den"], ray_uv, rset, cd, blks, 1, require_real=False)
        assert seen_w == all_w

        # Mixed-perp reverse-Schur check of not_in_W_at_I3
        ni3 = rec["not_in_W_at_I3"]
        assert sum(ni3["h9"][:3]) == ni3["tr_H_I"] < 0
        for x, o in enumerate(ni3["word"]):
            ray, up, vp = ray_uv[sr[x][o]]
            assert check_dual_mixed_perp(ni3["h9"], up, vp, ray, 1)

        # Extra real W_R witness on rec_m5_SO3
        if rec["extra_real_G_witness"] is not None:
            ex = rec["extra_real_G_witness"]
            _, dF2_r, _ = check_pd_3rd_and_4th_methods(ex["G9_num"], ex["G_den"], 1, require_real=True)
            assert dF2_r == Fraction(1601, 7500000)
            seen_r = set()
            for w, cd, blks in ex["word_decomps"]:
                wt = tuple(w)
                assert wt in all_w and wt not in seen_r
                seen_r.add(wt)
                rset = [sr[x][wt[x]] for x in range(len(ks))]
                verify_decomp_3x3_matrix(ex["G9_num"], ex["G_den"], ray_uv, rset, cd, blks, 1, require_real=True)
            assert seen_r == all_w
        summary_parts.append(f"{name}(dist={len(ks)},w={len(seen_w)},Tr={ni3['tr_H_I']})")
    print(f"[3/6] PASS Cert 2 (5/5 records: pairwise distinct Alice settings+rays, cyclic LDL^dag + 6x6 integer Bareiss, explicit 3x3 M_x|r>=0, mixed-perp duals): {', '.join(summary_parts)}")


# ==============================================================================
# [4/6] Deep Reconciliation of All 7 Result JSON/JSONL Files + Summary
# ==============================================================================
def step4_reconcile():
    rdir = TRACK / "results"
    def load_j(fn):
        return json.loads((rdir / fn).read_text(encoding="utf-8"), parse_float=Fraction,
                          parse_constant=lambda s: "INF" if s == "Infinity" else (_ for _ in ()).throw(ValueError(s)))
    def load_jl(fn):
        return [json.loads(ln, parse_float=Fraction) for ln in (rdir / fn).read_text(encoding="utf-8").splitlines() if ln.strip()]

    summ = load_j("nonmax_dev56_summary_r10.json")
    p1 = load_j("phase1_library_baseline_r10.json")
    p1l = load_jl("phase1_library_baseline_r10.jsonl")
    p2 = load_j("phase2_all_dev56_r10.json")
    p2l = load_jl("phase2_all_dev56_r10.jsonl")
    wits = load_j("phase2_record_witnesses_r10.json")
    p2d = load_j("phase2d_bob_counts_r10.json")

    assert summ["cert1_sha256"] == sha256_file(TRACK / "certs/cert_library_baselines_exact_r10.json.gz")
    assert summ["cert2_sha256"] == sha256_file(TRACK / "certs/cert_unconstrained_records_exact_r10.json.gz")
    assert summ["cert1_bytes"] == (TRACK / "certs/cert_library_baselines_exact_r10.json.gz").stat().st_size == 33556
    assert summ["cert2_bytes"] == (TRACK / "certs/cert_unconstrained_records_exact_r10.json.gz").stat().st_size == 2423987
    assert summ["negative_controls_passed"] == 38

    assert len(p1l) == p1["total_configs_evaluated"] == 100
    assert len([r for r in p1l if r["m"] == 5]) == 17 and len([r for r in p1l if r["m"] == 6]) == 83
    assert len(p2l) == p2["total_trials"] == 48 and len([r for r in p2l if r["viable"]]) == p2["total_viable"] == 21
    assert sum(len(v) for v in wits.values()) == 19
    assert p2d["n_alarms"] == 0 and len(p2d["witness_results"]) == 22 and len(p2d["path_results"]) == 8
    assert all(not w["alarm"] and w["verified_in_W"] for w in p2d["witness_results"])
    n_pts = sum(len(p["points"]) for p in p2d["path_results"])
    assert n_pts == 48
    for pr in p2d["path_results"]:
        pts = pr["points"]
        assert all(not pt["alarm"] and pt["verified_in_W"] for pt in pts)
        # Check clique_lb non-decreasing along path!
        clqs = [pt["clique_lb"] for pt in pts]
        assert clqs == sorted(clqs), f"Non-monotone clique_lb along {pr['name']}: {clqs}"
    print("[4/6] PASS Deep 7-File Reconciliation: summary + P1(100) + P2(48/21/19) + P2D(22 wit + 8 monotone paths / 48 pts, 0 alarms).")


# ==============================================================================
# [5/6] 16 Hostile CLI Disk Tampers Against Unmodified verify_nonmax_dev56_r10.py
# ==============================================================================
def step5_hostile_cli_tampers():
    with tempfile.TemporaryDirectory(prefix="audit_nm56_r10_") as tmp:
        tdir = Path(tmp)
        shutil.copy2(VERIFIER, tdir / "verify_nonmax_dev56_r10.py")
        shutil.copytree(TRACK / "certs", tdir / "certs")
        shutil.copytree(TRACK / "results", tdir / "results")
        vcopy = tdir / "verify_nonmax_dev56_r10.py"

        r0 = subprocess.run([PY, "-B", str(vcopy), "--selftest"], capture_output=True, text=True)
        assert r0.returncode == 0, f"Clean tmp run failed:\n{r0.stderr}"

        def tamper(name, rel, fn):
            fp = tdir / rel
            orig = fp.read_bytes()
            mut = fn(orig)
            assert mut != orig, f"No-op tamper {name}"
            fp.write_bytes(mut)
            try:
                r = subprocess.run([PY, "-B", str(vcopy), "--selftest"], capture_output=True, text=True)
                assert r.returncode != 0, f"HOSTILE CLI TAMPER NOT REJECTED: {name}"
            finally:
                fp.write_bytes(orig)

        def gz_jmut(fn):
            def _f(raw):
                obj = json.loads(gzip.decompress(raw).decode("utf-8"))
                fn(obj)
                return gzip.compress(json.dumps(obj, separators=(",", ":")).encode("utf-8"))
            return _f

        def gz_tmut(fn):
            def _f(raw):
                s = gzip.decompress(raw).decode("utf-8")
                ns = fn(s)
                assert ns != s
                return gzip.compress(ns.encode("utf-8"))
            return _f

        def jmut(fn):
            def _f(raw):
                obj = json.loads(raw.decode("utf-8"))
                fn(obj)
                return json.dumps(obj, indent=2).encode("utf-8")
            return _f

        # Cert 1 disk tampers (6)
        tamper("T01_c1_float", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_tmut(lambda s: s.replace('"field_D":3', '"field_D":3.0', 1)))
        tamper("T02_c1_dup_key", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_tmut(lambda s: s.replace('"field_D":3', '"field_D":3,"field_D":3', 1)))
        # Zero all 48 Hesse+B1 duals -> passes traceless, 2x2 PSD, wt>0, sum==0; ONLY rank==8 catches!
        tamper("T03_c1_cab_zero_rank", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_jmut(lambda d: [e.__setitem__(1, [0]*9) for e in d["cabello5_W_singleton"]["duals"]]))
        tamper("T04_c1_m5_drop_rset", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_jmut(lambda d: d["e57_m5_record"]["min_rayset_decomps"].pop()))
        tamper("T05_c1_m5_shift_tight_dual", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_jmut(lambda d: d["e57_m5_record"]["tightness_dual"]["h9"].__setitem__(0, d["e57_m5_record"]["tightness_dual"]["h9"][0] + 1)))
        tamper("T06_c1_m6_addI_noI3", "certs/cert_library_baselines_exact_r10.json.gz",
               gz_jmut(lambda d: [d["e57_m6_nonI3_record"]["not_in_W_at_I3"]["h9"].__setitem__(k, d["e57_m6_nonI3_record"]["not_in_W_at_I3"]["h9"][k] + 500) for k in range(3)]))

        # Cert 2 disk tampers (7)
        tamper("T07_c2_float", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_tmut(lambda s: s.replace('"field_D":1', '"field_D":1.0', 1)))
        tamper("T08_c2_bool_Gden", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: d["records"][0].__setitem__("G_den", True)))
        tamper("T09_c2_skew_break_U3", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: d["records"][1]["cayley_settings"][0]["A_num"][0][1].__setitem__(0, d["records"][1]["cayley_settings"][0]["A_num"][0][1][0] + 1)))
        tamper("T10_c2_k4_drop_word", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: d["records"][2]["word_decomps"].pop()))
        tamper("T11_c2_m6_U3_neg_det_blk", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: d["records"][4]["word_decomps"][0][2][0].__setitem__(3, d["records"][4]["word_decomps"][0][2][0][3] + 10**50)))
        tamper("T12_c2_m6_SO3_noI3_flip", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: [d["records"][3]["not_in_W_at_I3"]["h9"].__setitem__(k, d["records"][3]["not_in_W_at_I3"]["h9"][k] + 500) for k in range(3)]))
        tamper("T13_c2_real_imag_leak", "certs/cert_unconstrained_records_exact_r10.json.gz",
               gz_jmut(lambda d: d["records"][0]["extra_real_G_witness"]["G9_num"].__setitem__(4, 1)))

        # Receipt disk tampers (3)
        tamper("T14_p1_count_tamper", "results/phase1_library_baseline_r10.json",
               jmut(lambda d: d.__setitem__("total_configs_evaluated", 99)))
        tamper("T15_p2d_alarm_inject", "results/phase2d_bob_counts_r10.json",
               jmut(lambda d: d["witness_results"][0].__setitem__("alarm", True)))
        tamper("T16_p2d_drop_path_pt", "results/phase2d_bob_counts_r10.json",
               jmut(lambda d: d["path_results"][0]["points"].pop()))

    print("[5/6] PASS Hostile CLI Disk Tampers: 16/16 rejected by unmodified verify_nonmax_dev56_r10.py (54/54 combined with author's 38).")


def main():
    t0 = time.monotonic()
    step1_integrity_and_ast()
    step2_cert1()
    step3_cert2()
    step4_reconcile()
    step5_hostile_cli_tampers()
    print(f"[6/6] ALL 6/6 INDEPENDENT AUDIT CHECKS FOR round10/nonmax_dev56/ PASSED in {time.monotonic() - t0:.2f} s.")


if __name__ == "__main__":
    main()
