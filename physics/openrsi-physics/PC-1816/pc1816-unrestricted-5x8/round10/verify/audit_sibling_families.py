#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit for PC-1816 Round 10 Track 3:
`round10/sibling_families/` (owner: @sum14_pair).

Runs on stock sandboxed /usr/bin/python3 -B (3.9.6, stdlib only, assertions enabled, no -O).
Uses DISTINCT mathematical verification algorithms from verify_sibling_families_r10.py:
  - Reverse-(2,1,0) exact Fraction Hermitian LDL^dag + full L D L^dag == M_rev
    reconstruction over Q(i, sqrt(3)) for all 5 3x3 Farkas dual sums in Cert 1.
  - Reverse (1,1)-pivot exact Fraction Schur complement on a NON-ORTHOGONAL mixed
    perp basis (b_1, b_0 + i*b_1) for all 2x2 plane PD/PSD checks across Certs 1-4.
  - Direct unitary conjugation D_g B_{1+j} == B_{1+perm[j]} & D_g G D_g^dag == G
    for all W-membership orbit expansions (243, 243+243, 2187 words).
  - Reverse column-order (8..0) exact Q(sqrt(3)) RREF for rank-8 (Cert 2) & rank-7 (Cert 3).
  - Explicit exact Z[i, sqrt(3)] counterexamples showing U ~ F_3 =/=> I_3/3 in W_C at n=1, 2
    (checking Theorem S2 scope!).
  - Full 699/699 frozen prior-round SHA-256 baseline + 15/15 track SHA-256 + tree hygiene
    + AST hygiene + CLI/optimize guards + deep 4-file JSON reconciliation + 16 hostile
    CLI disk tampers against unmodified verify_sibling_families_r10.py.
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

assert __debug__, "Do not run audit with -O"

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
TRACK_DIR = os.path.join(REPO_ROOT, "round10", "sibling_families")
VERIFIER_PY = os.path.join(TRACK_DIR, "verify_sibling_families_r10.py")

PINNED_FILES = {
    "HANDOFF.md": (27349, "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"),
    "nonmax/results/cegar_B8_state.json": (None, "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"),
    "nonmax/results/cegar_P4B11_state.json": (None, "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"),
}


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# Independent Q(i, sqrt(3)) Field Arithmetic (exact Fraction 4-tuples)
# (a, b, c, d) = a + b*i + c*sqrt(3) + d*i*sqrt(3)
# ==============================================================================
F0 = Fraction(0)
F1 = Fraction(1)
Q0 = (F0, F0, F0, F0)
Q1 = (F1, F0, F0, F0)
QI = (F0, F1, F0, F0)


def q_of_int(t):
    return (Fraction(t[0]), Fraction(t[1]), Fraction(t[2]), Fraction(t[3]))


def q_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def q_mul(x, y):
    a0, b0, c0, d0 = x
    a1, b1, c1, d1 = y
    return (
        a0 * a1 - b0 * b1 + 3 * c0 * c1 - 3 * d0 * d1,
        a0 * b1 + b0 * a1 + 3 * c0 * d1 + 3 * d0 * c1,
        a0 * c1 - b0 * d1 + c0 * a1 - d0 * b1,
        a0 * d1 + b0 * c1 + c0 * b1 + d0 * a1,
    )


def q_conj(x):
    return (x[0], -x[1], x[2], -x[3])


def q_scale(k, x):
    return (k * x[0], k * x[1], k * x[2], k * x[3])


def q_is_zero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


def q_is_real(x):
    return x[1] == 0 and x[3] == 0


def q_real_sign(x):
    assert q_is_real(x), f"Expected real Q(sqrt(3)), got {x}"
    a, c = x[0], x[2]
    if a == 0 and c == 0:
        return 0
    if a >= 0 and c >= 0:
        return 1
    if a <= 0 and c <= 0:
        return -1
    diff = a * a - 3 * c * c
    if a > 0:
        return 1 if diff > 0 else (-1 if diff < 0 else 0)
    return 1 if diff < 0 else (-1 if diff > 0 else 0)


def q_inv_real(x):
    """Exact inverse of nonzero (a, 0, c, 0) in Q(sqrt(3))."""
    assert q_is_real(x) and not q_is_zero(x)
    a, c = x[0], x[2]
    den = a * a - 3 * c * c
    assert den != 0
    return (a / den, F0, -c / den, F0)


def q_inv(x):
    """Exact inverse of nonzero x in Q(i, sqrt(3)): x^-1 = x^* / |x|^2."""
    assert not q_is_zero(x)
    n2 = q_mul(x, q_conj(x))
    assert q_is_real(n2) and q_real_sign(n2) > 0
    return q_mul(q_conj(x), q_inv_real(n2))


def q_dot(u, v):
    s = Q0
    for uk, vk in zip(u, v):
        s = q_add(s, q_mul(q_conj(uk), vk))
    return s


def q_herm_cross(u, v):
    """Hermitian cross product conj(u x v), orthogonal to both u and v under <.|.>."""
    c0 = q_sub(q_mul(u[1], v[2]), q_mul(u[2], v[1]))
    c1 = q_sub(q_mul(u[2], v[0]), q_mul(u[0], v[2]))
    c2 = q_sub(q_mul(u[0], v[1]), q_mul(u[1], v[0]))
    cr = (q_conj(c0), q_conj(c1), q_conj(c2))
    assert q_is_zero(q_dot(u, cr)) and q_is_zero(q_dot(v, cr)), "Hermitian cross orthogonality bug!"
    return cr


def q_parallel(u, v):
    cr = q_herm_cross(u, v)
    return all(q_is_zero(t) for t in cr)


def q_mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [
        [
            sum((q_mul(A[i][t], B[t][j]) for t in range(k)), Q0)
            if False
            else _q_sum([q_mul(A[i][t], B[t][j]) for t in range(k)])
            for j in range(c)
        ]
        for i in range(r)
    ]


def _q_sum(xs):
    s = Q0
    for x in xs:
        s = q_add(s, x)
    return s


def q_mat_dag(A):
    r, c = len(A), len(A[0])
    return [[q_conj(A[i][j]) for i in range(r)] for j in range(c)]


def q_is_herm(M):
    n = len(M)
    for i in range(n):
        if not q_is_real(M[i][i]):
            return False
        for j in range(i + 1, n):
            if M[i][j] != q_conj(M[j][i]):
                return False
    return True


def q_mixed_perp_basis(B_rays, a_idx):
    """DISTINCT non-orthogonal mixed perp basis (b_1, b_0 + i*b_1) spanning B_rays[a_idx]^perp.
    Explicitly verifies orthogonality to B_rays[a_idx] and linear independence!
    """
    others = [B_rays[j] for j in range(3) if j != a_idx]
    b0, b1 = others[0], others[1]
    v0 = b1
    v1 = tuple(q_add(b0[r], q_mul(QI, b1[r])) for r in range(3))
    assert q_is_zero(q_dot(B_rays[a_idx], v0)) and q_is_zero(q_dot(B_rays[a_idx], v1))
    assert not q_parallel(v0, v1)
    return [[v0[r], v1[r]] for r in range(3)]


def q_is_pd_2x2_rev_schur(M):
    """2nd distinct 2x2 PD test: reverse (1,1)-pivot Schur complement m11 > 0 & m00 - |m01|^2/m11 > 0."""
    if not q_is_herm(M):
        return False
    m00, m01, m11 = M[0][0], M[0][1], M[1][1]
    if q_real_sign(m11) <= 0:
        return False
    schur = q_sub(m00, q_mul(q_mul(m01, q_conj(m01)), q_inv_real(m11)))
    return q_is_real(schur) and q_real_sign(schur) > 0


def q_is_psd_2x2_rev_schur(M):
    """2nd distinct 2x2 PSD test: reverse (1,1)-pivot Schur complement."""
    if not q_is_herm(M):
        return False
    m00, m01, m11 = M[0][0], M[0][1], M[1][1]
    s00 = q_real_sign(m00)
    s11 = q_real_sign(m11)
    if s00 < 0 or s11 < 0:
        return False
    if s11 == 0:
        return q_is_zero(m01)
    schur = q_sub(m00, q_mul(q_mul(m01, q_conj(m01)), q_inv_real(m11)))
    return q_is_real(schur) and q_real_sign(schur) >= 0


def q_is_pd_3x3_rev_ldlt(M):
    """2nd distinct 3x3 PD test: Reverse-(2,1,0) exact Fraction Hermitian LDL^dag
    with full L * D * L^dag == M_rev reconstruction check!
    """
    if not q_is_herm(M):
        return False
    perm = (2, 1, 0)
    A = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    L = [[Q1 if i == j else Q0 for j in range(3)] for i in range(3)]
    D = [Q0, Q0, Q0]
    for k in range(3):
        s = A[k][k]
        for j in range(k):
            s = q_sub(s, q_mul(q_mul(L[k][j], q_conj(L[k][j])), D[j]))
        if not q_is_real(s) or q_real_sign(s) <= 0:
            return False
        D[k] = s
        inv_dk = q_inv_real(D[k])
        for i in range(k + 1, 3):
            t = A[i][k]
            for j in range(k):
                t = q_sub(t, q_mul(q_mul(L[i][j], q_conj(L[k][j])), D[j]))
            L[i][k] = q_mul(t, inv_dk)
    # Full exact reconstruction L * D * L^dag == A
    Dmat = [[D[i] if i == j else Q0 for j in range(3)] for i in range(3)]
    recon = q_mat_mul(q_mat_mul(L, Dmat), q_mat_dag(L))
    for i in range(3):
        for j in range(3):
            assert recon[i][j] == A[i][j], f"LDL^dag reconstruction failed at ({i},{j})"
    return True


def q_rref_rank_rev_cols(H_list):
    """2nd distinct exact Q(sqrt(3)) rank: reverse column order col=8..0!"""
    rows = []
    for H in H_list:
        rows.append([
            (H[0][0][0], H[0][0][2]),
            (H[1][1][0], H[1][1][2]),
            (H[2][2][0], H[2][2][2]),
            (H[0][1][0], H[0][1][2]),
            (H[0][1][1], H[0][1][3]),
            (H[0][2][0], H[0][2][2]),
            (H[0][2][1], H[0][2][3]),
            (H[1][2][0], H[1][2][2]),
            (H[1][2][1], H[1][2][3]),
        ])
    def r_zero(x): return x[0] == 0 and x[1] == 0
    def r_mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def r_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def r_inv(x):
        d = x[0]*x[0] - 3*x[1]*x[1]
        assert d != 0
        return (x[0]/d, -x[1]/d)
    rk = 0
    nr = len(rows)
    for col in range(8, -1, -1):
        piv = -1
        for r in range(rk, nr):
            if not r_zero(rows[r][col]):
                piv = r
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        invp = r_inv(rows[rk][col])
        rows[rk] = [r_mul(x, invp) for x in rows[rk]]
        for r in range(nr):
            if r != rk and not r_zero(rows[r][col]):
                f = rows[r][col]
                rows[r] = [r_sub(rows[r][j], r_mul(f, rows[rk][j])) for j in range(9)]
        rk += 1
    return rk


def unpack_herm(p):
    assert type(p) is list and len(p) == 18 and all(type(x) is int for x in p)
    h00 = (Fraction(p[0]), F0, Fraction(p[1]), F0)
    h11 = (Fraction(p[2]), F0, Fraction(p[3]), F0)
    h22 = (Fraction(p[4]), F0, Fraction(p[5]), F0)
    h01 = (Fraction(p[6]), Fraction(p[7]), Fraction(p[8]), Fraction(p[9]))
    h02 = (Fraction(p[10]), Fraction(p[11]), Fraction(p[12]), Fraction(p[13]))
    h12 = (Fraction(p[14]), Fraction(p[15]), Fraction(p[16]), Fraction(p[17]))
    return [
        [h00, h01, h02],
        [q_conj(h01), h11, h12],
        [q_conj(h02), q_conj(h12), h22],
    ]


def unpack_vec(raw):
    assert type(raw) is list and len(raw) == 3
    out = []
    for e in raw:
        assert type(e) is list and len(e) == 4 and all(type(x) is int for x in e)
        out.append(q_of_int(e))
    return tuple(out)


def phase_unit(k, n):
    """Exact UNIT phase zeta_n^k in Q(i, sqrt(3)) for n in {3, 4, 6}."""
    k %= n
    half = Fraction(1, 2)
    if n == 3:
        return [(F1, F0, F0, F0), (-half, F0, F0, half), (-half, F0, F0, -half)][k]
    if n == 4:
        return [(F1, F0, F0, F0), (F0, F1, F0, F0), (-F1, F0, F0, F0), (F0, -F1, F0, F0)][k]
    if n == 6:
        return [
            (F1, F0, F0, F0), (half, F0, F0, half), (-half, F0, F0, half),
            (-F1, F0, F0, F0), (-half, F0, F0, -half), (half, F0, F0, -half),
        ][k]
    raise AssertionError(f"bad n={n}")


def build_bases_indep(n, elems, U_cols):
    # Verify U_cols is orthogonal with uniform nonzero norm^2
    n0 = q_dot(U_cols[0], U_cols[0])
    assert q_is_real(n0) and q_real_sign(n0) > 0
    for i in range(3):
        assert q_dot(U_cols[i], U_cols[i]) == n0
        for j in range(i + 1, 3):
            assert q_is_zero(q_dot(U_cols[i], U_cols[j]))
    bases = [[(Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)]]
    for el in elems:
        ph = [phase_unit(e, n) for e in el]
        B = [tuple(q_mul(ph[r], u[r]) for r in range(3)) for u in U_cols]
        # Verify orthogonality
        for i in range(3):
            for j in range(i + 1, 3):
                assert q_is_zero(q_dot(B[i], B[j]))
        bases.append(B)
    # Pairwise distinctness of bases
    for b1 in range(len(bases)):
        for b2 in range(b1 + 1, len(bases)):
            same = all(any(q_parallel(u, v) for v in bases[b2]) for u in bases[b1])
            assert not same, f"Duplicate bases {b1}, {b2}"
    return bases


def exact_U_F3():
    half = Fraction(1, 2)
    w = (-half, F0, F0, half)
    w2 = (-half, F0, F0, -half)
    return [(Q1, Q1, Q1), (Q1, w, w2), (Q1, w2, w)]


def exact_U_H0():
    return [
        (q_of_int((1, 0, 0, 0)), q_of_int((2, 0, 0, 0)), q_of_int((2, 0, 0, 0))),
        (q_of_int((2, 0, 0, 0)), q_of_int((1, 0, 0, 0)), q_of_int((-2, 0, 0, 0))),
        (q_of_int((2, 0, 0, 0)), q_of_int((-2, 0, 0, 0)), q_of_int((1, 0, 0, 0))),
    ]


def exact_U_Qi_ckm(ca, sa, da, cb, sb, db, cc, sc, dc):
    def f(x): return (Fraction(x), F0, F0, F0)
    M1 = [
        [f(cb * ca), f(cb * sa), f(sb * da)],
        [f(-db * sa), f(db * ca), Q0],
        [f(-sb * ca), f(-sb * sa), f(cb * da)],
    ]
    M2 = [M1[0], [q_mul(QI, x) for x in M1[1]], M1[2]]
    R23 = [
        [f(dc), Q0, Q0],
        [Q0, f(cc), f(sc)],
        [Q0, f(-sc), f(cc)],
    ]
    U = q_mat_mul(R23, M2)
    return [tuple(U[r][c] for r in range(3)) for c in range(3)]


# ==============================================================================
# Step 1: Frozen Baseline (699/699) + Track SHA (15/15) + Hygiene + AST + Guards
# ==============================================================================
def audit_integrity_and_hygiene():
    root_p = Path(REPO_ROOT)
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 10)]
    manifests = sorted(p for name in baseline_roots for p in (root_p / name).rglob("SHA256SUMS"))
    assert len(manifests) == 31, f"Expected 31 frozen manifests, got {len(manifests)}"
    total_frozen = 0
    for mpath in manifests:
        mdir = str(mpath.parent)
        with open(str(mpath), "r", encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                exp_sha, fname = line.split(None, 1)
                fpath = os.path.join(mdir, fname.lstrip("*"))
                assert os.path.isfile(fpath), f"Missing frozen file: {fpath}"
                assert sha256_file(fpath) == exp_sha, f"Frozen SHA mismatch: {fpath}"
                total_frozen += 1
    assert total_frozen == 699, f"Expected 699 frozen SHA entries, got {total_frozen}"
    res_bytes = (root_p / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= 69770
    assert hashlib.sha256(res_bytes[:69770]).hexdigest() == "b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e"
    assert hashlib.sha256(res_bytes[:60774]).hexdigest() == "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"

    for rel, (exp_sz, exp_sha) in PINNED_FILES.items():
        p = os.path.join(REPO_ROOT, rel)
        assert os.path.isfile(p)
        if exp_sz is not None:
            assert os.path.getsize(p) == exp_sz, f"Size mismatch on {rel}"
        assert sha256_file(p) == exp_sha, f"SHA mismatch on {rel}"

    # Track SHA256SUMS (15/15)
    t_manifest = os.path.join(TRACK_DIR, "SHA256SUMS")
    t_count = 0
    with open(t_manifest, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            exp_sha, fname = line.split(None, 1)
            fpath = os.path.join(TRACK_DIR, fname.lstrip("*"))
            assert os.path.isfile(fpath), f"Missing track file: {fpath}"
            assert sha256_file(fpath) == exp_sha, f"Track SHA mismatch: {fpath}"
            t_count += 1
    assert t_count == 15, f"Expected 15 track SHA entries, got {t_count}"

    # Tree hygiene on round10/sibling_families
    for root, dirs, files in os.walk(TRACK_DIR):
        assert "__pycache__" not in dirs, f"__pycache__ found in {root}"
        for fn in files:
            assert not fn.endswith((".pyc", ".tmp", ".so", ".dylib", ".o")), f"Bad artifact {fn}"
            fp = os.path.join(root, fn)
            with open(fp, "rb") as fh:
                hdr = fh.read(4)
            assert hdr not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\x7fELF", b"\xca\xfe\xba\xbe"), \
                f"Compiled binary found: {fp}"

    # AST hygiene on verify_sibling_families_r10.py (incl. 0 vacuous 'and False')
    src = open(VERIFIER_PY, "r", encoding="utf-8").read()
    tree = ast.parse(src)
    stdlib_allowed = {"copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "sys", "time"}
    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imports.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and type(node.value) is float:
            raise AssertionError(f"Float literal at line {node.lineno}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise AssertionError(f"Vacuous 'and False' at line {node.lineno}")
    assert imports <= stdlib_allowed, f"Unexpected imports: {imports - stdlib_allowed}"

    # Regression check: Theorem S2 necessity scope fixed (no false '<=>' for general n >= 1)
    rep_src = open(os.path.join(TRACK_DIR, "REPORT.md"), "r", encoding="utf-8").read()
    assert r"W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(U)) \iff" not in rep_src, "False S2 <=> still in REPORT.md"
    assert "I_3/3 in W_C <=> U ~ F_3" not in src, "False S2 <=> still in verify_sibling_families_r10.py"
    assert "I_3/3 in W_C => U ~ F_3" in src, "Missing S2 => in verify_sibling_families_r10.py"

    # CLI/optimize guards
    for desc, cmd, env_extra in [
        ("-O", ["/usr/bin/python3", "-O", "-B", VERIFIER_PY], {}),
        ("PYTHONOPTIMIZE=1", ["/usr/bin/python3", "-B", VERIFIER_PY], {"PYTHONOPTIMIZE": "1"}),
        ("--bogus", ["/usr/bin/python3", "-B", VERIFIER_PY, "--bogus"], {}),
    ]:
        env = dict(os.environ)
        env.update(env_extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        assert r.returncode != 0, f"Guard {desc} failed to reject!"
    print(f"[1/8] PASS Integrity & Hygiene: 699/699 frozen SHA, 4 pinned files, 15/15 track SHA, 0 binaries/caches, AST clean (0 floats, 0 vacuous 'and False'), 3/3 CLI/opt guards.")


# ==============================================================================
# Step 2: Independent Theorem S1 Classification & F_3 Dichotomy
# ==============================================================================
def audit_theorem_s1():
    def norm(t, n): return (0, (t[1] - t[0]) % n, (t[2] - t[0]) % n)
    def add(x, y, n): return (0, (x[1] + y[1]) % n, (x[2] + y[2]) % n)
    def perm(x, p, n): return norm((x[p[0]], x[p[1]], x[p[2]]), n)

    s3 = list(itertools.permutations((0, 1, 2)))
    classes = {}
    exp_sg = {3: 4, 4: 7, 5: 6, 6: 12}
    exp_cl = {3: 2, 4: 3, 5: 2, 6: 3}
    tot_sg = 0
    for n in (3, 4, 5, 6):
        univ = [(0, a, b) for a in range(n) for b in range(n)]
        sgs = set()
        # Generate every subgroup of (Z/nZ)^2 of order n (all have <= 2 generators)
        for g1 in univ[1:]:
            for g2 in univ:
                sg = {(0, 0, 0), g1, g2}
                while True:
                    nxt = {add(x, y, n) for x in sg for y in sg}
                    if nxt == sg or len(nxt) > n:
                        if len(nxt) <= n:
                            sg = nxt
                        else:
                            sg = set()
                        break
                    sg = nxt
                if len(sg) == n:
                    sgs.add(frozenset(sg))
        assert len(sgs) == exp_sg[n], f"Order {n}: {len(sgs)} != {exp_sg[n]}"
        tot_sg += len(sgs)
        # Check -H == H (conjugation closure) on every subgroup
        for sg in sgs:
            assert {(0, (-x[1]) % n, (-x[2]) % n) for x in sg} == sg
        orbs = {}
        for sg in sorted(sgs, key=lambda s: sorted(s)):
            canon = min(tuple(sorted(perm(x, p, n) for x in sg)) for p in s3)
            orbs.setdefault(canon, set()).add(sg)
        assert len(orbs) == exp_cl[n]
        for idx, (canon, members) in enumerate(sorted(orbs.items())):
            stab = sum(1 for p in s3 if frozenset(perm(x, p, n) for x in canon) == frozenset(canon))
            assert stab * len(members) == 6
            rep = None
            for im in {frozenset(perm(x, p, n) for x in canon) for p in s3}:
                if (0, 0, 1) in im:
                    rep = tuple(sorted(im))
                    break
            if rep is None:
                for im in {frozenset(perm(x, p, n) for x in canon) for p in s3}:
                    if (0, 1, 2) in im:
                        rep = tuple(sorted(im))
                        break
            if rep is None:
                rep = canon
            classes[f"H_{n}_{idx}"] = {"order": n, "elems": rep, "orbit": len(members), "stab": stab}
    assert tot_sg == 29 and len(classes) == 10

    # Check Stab_{PT_6(3)}(F_3) == H_3_1 and basis counts + ray bijection H_6_1(F_3) ~= P12(F7)
    U_F3 = exact_U_F3()
    stab = set()
    for a in range(6):
        for b in range(6):
            ph = [phase_unit(0, 6), phase_unit(a, 6), phase_unit(b, 6)]
            img = [tuple(q_mul(ph[r], u[r]) for r in range(3)) for u in U_F3]
            if all(any(q_parallel(v, u) for u in U_F3) for v in img):
                stab.add((0, a, b))
    assert stab == {(0, 0, 0), (0, 2, 4), (0, 4, 2)}

    def distinct_bases_F3(n, elems):
        bl = [[(Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)]]
        for el in elems:
            ph = [phase_unit(e, n) for e in el]
            B = [tuple(q_mul(ph[r], u[r]) for r in range(3)) for u in U_F3]
            if not any(all(any(q_parallel(v, u) for u in B0) for v in B) for B0 in bl):
                bl.append(B)
        return len(bl), bl

    counts = {}
    Bs = {}
    for hid in ("H_3_0", "H_3_1", "H_4_0", "H_4_1", "H_4_2", "H_6_0", "H_6_1", "H_6_2"):
        c, bl = distinct_bases_F3(classes[hid]["order"], classes[hid]["elems"])
        counts[hid] = c
        Bs[hid] = bl
    assert counts == {"H_3_0": 4, "H_3_1": 2, "H_4_0": 5, "H_4_1": 5, "H_4_2": 5, "H_6_0": 7, "H_6_1": 7, "H_6_2": 3}

    # Explicit ray-by-ray bijection P12(H_6_0(F_3)) == H_6_1(F_3)
    B60_sw = [[(v[0], v[2], v[1]) for v in B] for B in Bs["H_6_0"]]
    matched = set()
    for Ba in B60_sw:
        hits = [bi for bi, Bb in enumerate(Bs["H_6_1"]) if all(any(q_parallel(va, vb) for vb in Bb) for va in Ba)]
        assert len(hits) == 1 and hits[0] not in matched
        matched.add(hits[0])
    assert len(matched) == 7
    print("[2/8] PASS Theorem S1: 29 subgroups (4+7+6+12), all -H=H, 10 S_3-classes, Stab(F_3)=H_3_1, exact F_3 dichotomy & ray-by-ray H_6_1(F_3)~=F7.")
    return classes


# ==============================================================================
# Step 3: Independent Theorem S2 + Random U(3) Test + Exact n=1,2 Counterexamples
# ==============================================================================
def audit_theorem_s2():
    # Build H^{(0)} and H^{(1)} directly as 3x3 Hermitian matrices of complex polynomials in 14 vars!
    def padd(p, q):
        r = dict(p)
        for m, c in q.items():
            nc = r.get(m, 0) + c
            if nc == 0: r.pop(m, None)
            else: r[m] = nc
        return r
    def psub(p, q):
        r = dict(p)
        for m, c in q.items():
            nc = r.get(m, 0) - c
            if nc == 0: r.pop(m, None)
            else: r[m] = nc
        return r
    def pmul(p, q):
        r = {}
        for m1, c1 in p.items():
            for m2, c2 in q.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                nc = r.get(m, 0) + c1 * c2
                if nc == 0: r.pop(m, None)
                else: r[m] = nc
        return r
    def pvar(k, n):
        e = [0] * n
        e[k] = 1
        return {tuple(e): 1}
    def pconst(c, n): return {} if c == 0 else {(0,) * n: c}
    def cmul(x, y): return (psub(pmul(x[0], y[0]), pmul(x[1], y[1])), padd(pmul(x[0], y[1]), pmul(x[1], y[0])))
    def cadd(x, y): return (padd(x[0], y[0]), padd(x[1], y[1]))
    def csub(x, y): return (psub(x[0], y[0]), psub(x[1], y[1]))
    def cconj(x): return (x[0], psub({}, x[1]))
    def cneg(x): return (psub({}, x[0]), psub({}, x[1]))
    def cn2(x): return padd(pmul(x[0], x[0]), pmul(x[1], x[1]))

    NV = 14
    vs = [pvar(k, NV) for k in range(NV)]
    a, b, c = (vs[0], vs[1]), (vs[2], vs[3]), (vs[4], vs[5])
    z0, z1, z2 = (vs[6], vs[7]), (vs[8], vs[9]), (vs[10], vs[11])
    ct, st = vs[12], vs[13]
    Z = ({}, {})
    def realc(p): return (p, {})

    H0 = [
        [realc(psub({}, cn2(a))), cneg(cmul(a, cconj(b))), Z],
        [cneg(cmul(cconj(a), b)), Z, Z],
        [Z, Z, realc(cn2(c))],
    ]
    H1 = [
        [Z, cneg(cmul(a, cconj(b))), Z],
        [cneg(cmul(cconj(a), b)), realc(psub({}, cn2(b))), Z],
        [Z, Z, realc(cn2(c))],
    ]
    def quad_form(v, H):
        acc = Z
        for i in range(3):
            for j in range(3):
                acc = cadd(acc, cmul(cconj(v[i]), cmul(H[i][j], v[j])))
        assert acc[1] == {}, "Non-real Hermitian quadratic form!"
        return acc[0]

    v = [z0, z1, z2]
    Q0_p = quad_form(v, H0)
    Q1_p = quad_form(v, H1)
    # On e_0^perp (z0=0) and e_1^perp (z1=0):
    assert quad_form([Z, z1, z2], H0) == pmul(cn2(c), cn2(z2))
    assert quad_form([z0, Z, z2], H1) == pmul(cn2(c), cn2(z2))
    # On (D_theta u)^perp: R + i*I = a^* z0 + b^* z1 + (ct - i*st) c^* z2 = 0
    A = cadd(cmul(cconj(a), z0), cmul(cconj(b), z1))
    B = cmul((ct, psub({}, st)), cmul(cconj(c), z2))
    R, I = cadd(A, B)
    BmA = csub(B, A)
    circle = psub(padd(pmul(ct, ct), pmul(st, st)), pconst(1, NV))
    rhs = psub(padd(pmul(BmA[0], R), pmul(BmA[1], I)), pmul(pmul(cn2(c), cn2(z2)), circle))
    assert psub(psub(Q0_p, pmul(cn2(b), cn2(z1))), rhs) == {}
    assert psub(psub(Q1_p, pmul(cn2(a), cn2(z0))), rhs) == {}

    # Independent numerical stress test on 100 random U(3) unitaries & random phases e^{i*theta}
    rng = random.Random(20261209)
    for _ in range(100):
        # Generate random U(3) via Gram-Schmidt on Gaussian complex matrix
        cols = []
        for _ in range(3):
            vec = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            for prev in cols:
                d = sum(p.conjugate() * x for p, x in zip(prev, vec))
                vec = [x - d * p for x, p in zip(vec, prev)]
            nrm = math.sqrt(sum(abs(x) ** 2 for x in vec))
            cols.append([x / nrm for x in vec])
        # Sum H^{(0,k)} and H^{(1,k)} over k=0,1,2
        S0 = [[0j] * 3 for _ in range(3)]
        S1 = [[0j] * 3 for _ in range(3)]
        theta = rng.uniform(0, 2 * math.pi)
        ep = complex(math.cos(theta), math.sin(theta))
        for u in cols:
            ua, ub, uc = u
            M0 = [[-abs(ua) ** 2, -ua * ub.conjugate(), 0j], [-ua.conjugate() * ub, 0j, 0j], [0j, 0j, abs(uc) ** 2]]
            M1 = [[0j, -ua * ub.conjugate(), 0j], [-ua.conjugate() * ub, -abs(ub) ** 2, 0j], [0j, 0j, abs(uc) ** 2]]
            for r in range(3):
                for c_i in range(3):
                    S0[r][c_i] += M0[r][c_i]
                    S1[r][c_i] += M1[r][c_i]
            # Check random vector orthogonal to D_theta u
            du = [ua, ub, ep * uc]
            rv = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            d = sum(x.conjugate() * y for x, y in zip(du, rv))
            pv = [y - d * x for x, y in zip(du, rv)]
            q0v = sum(pv[r].conjugate() * M0[r][c_i] * pv[c_i] for r in range(3) for c_i in range(3))
            q1v = sum(pv[r].conjugate() * M1[r][c_i] * pv[c_i] for r in range(3) for c_i in range(3))
            assert abs(q0v.imag) < 1e-12 and q0v.real >= -1e-12
            assert abs(q1v.imag) < 1e-12 and q1v.real >= -1e-12
        for r in range(3):
            for c_i in range(3):
                e0 = (-1.0 if r == 0 else (1.0 if r == 2 else 0.0)) if r == c_i else 0.0
                e1 = (-1.0 if r == 1 else (1.0 if r == 2 else 0.0)) if r == c_i else 0.0
                assert abs(S0[r][c_i] - e0) < 1e-12 and abs(S1[r][c_i] - e1) < 1e-12

    # EXACT algebraic check of n=1 and n=2 converse failure (U=F_3, yet I_3/3 NOT in W_C!)
    U_F3 = exact_U_F3()
    e_basis = [(Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)]
    # n=1: H_{1,0}(F_3) = {I_3, F_3}, word (0, 0) -> rays e_0, u_0=(1,1,1)
    y1 = ((F1, F0, F1, F0), Q1, Q1)  # (1 + sqrt(3), 1, 1)
    H_n1 = [
        [q_sub((Fraction(2), F0, F0, F0) if i == j else Q0, q_mul(y1[i], q_conj(y1[j]))) for j in range(3)]
        for i in range(3)
    ]
    tr_n1 = _q_sum([H_n1[i][i] for i in range(3)])
    assert tr_n1 == (F0, F0, Fraction(-2), F0) and q_real_sign(tr_n1) < 0
    for B, ai in [(e_basis, 0), (U_F3, 0)]:
        Bp = q_mixed_perp_basis(B, ai)
        assert q_is_psd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H_n1, Bp)))

    # n=2: H_{2,0}(F_3) = {I_3, F_3, diag(1,1,-1) F_3}, word (2, 0, 1)
    B2_F3 = [(u[0], u[1], q_neg(u[2])) for u in U_F3]
    y2 = ((Fraction(3), F0, F0, -F1), (Fraction(3), F0, F0, F1), (Fraction(8), F0, F0, F0))
    H_n2 = [
        [q_sub((Fraction(25), F0, F0, F0) if i == j else Q0, q_mul(y2[i], q_conj(y2[j]))) for j in range(3)]
        for i in range(3)
    ]
    tr_n2 = _q_sum([H_n2[i][i] for i in range(3)])
    assert tr_n2 == (Fraction(-13), F0, F0, F0) and q_real_sign(tr_n2) < 0
    for B, ai in [(e_basis, 2), (U_F3, 0), (B2_F3, 1)]:
        Bp = q_mixed_perp_basis(B, ai)
        assert q_is_pd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H_n2, Bp)))

    print("[3/8] PASS Theorem S2 forward direction (14-var poly + 100 random U(3)); CONFIRMED exact Z[i,sqrt(3)] counterexamples to '<=>' converse at n=1 (Tr=-2*sqrt(3)) & n=2 (Tr=-13)!")


# ==============================================================================
# Step 4: Independent Live Positive Controls (5/5)
# ==============================================================================
def audit_positive_controls(classes):
    U_F3 = exact_U_F3()
    U_H0 = exact_U_H0()
    half = Fraction(1, 2)
    w_roots = (Q1, (-half, F0, F0, half), (-half, F0, F0, -half))
    e_vecs = [(Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)]

    def verify_game(A_bases, B_povms, name):
        m = len(A_bases)
        for yi, povm in enumerate(B_povms):
            assert len(povm) >= 2
            acc = [[Q0] * 3 for _ in range(3)]
            for wn, wd, v in povm:
                assert wn > 0 and wd > 0
                n2 = q_dot(v, v)
                assert q_is_real(n2) and q_real_sign(n2) > 0
                coeff = q_scale(Fraction(wn, wd), q_inv_real(n2))
                for r in range(3):
                    for c in range(3):
                        acc[r][c] = q_add(acc[r][c], q_mul(coeff, q_mul(v[r], q_conj(v[c]))))
            for r in range(3):
                for c in range(3):
                    assert acc[r][c] == (Q1 if r == c else Q0), f"{name} POVM {yi} incomplete"
        # Bitmask coverage of all 3^m words
        bmasks = []
        for povm in B_povms:
            oms = []
            for _, _, v in povm:
                bm = 0
                for x in range(m):
                    for a in range(3):
                        if q_is_zero(q_dot(A_bases[x][a], v)):
                            bm |= 1 << (3 * x + a)
                oms.append(bm)
            bmasks.append(oms)
        for w in itertools.product(range(3), repeat=m):
            wm = 0
            for x, a in enumerate(w):
                wm |= 1 << (3 * x + a)
            assert any(all((om & wm) != 0 for om in oms) for oms in bmasks), f"{name} uncovered {w}"

    # 1. Hesse 4x12
    B_h = build_bases_indep(3, classes["H_3_0"]["elems"], U_F3)
    sics = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Q0, Q0, Q0]
                vv[i] = Q1
                vv[j] = q_neg(w_roots[k])
                sics.append(tuple(vv))
    h_bob = []
    for hr in [r for B in B_h for r in B]:
        ps = [sv for sv in sics if q_is_zero(q_dot(hr, sv))]
        assert len(ps) == 3
        h_bob.append([(1, 1, hr), (2, 3, ps[0]), (2, 3, ps[1]), (2, 3, ps[2])])
    verify_game(B_h, h_bob, "Hesse_4x12")

    # 2. Cabello 5x9
    B_c = build_bases_indep(4, classes["H_4_1"]["elems"], U_F3)
    c_bob = []
    for k in range(3):
        i, j = [t for t in range(3) if t != k]
        for r_idx in range(3):
            vp, vm = [Q0, Q0, Q0], [Q0, Q0, Q0]
            vp[i], vp[j] = Q1, w_roots[r_idx]
            vm[i], vm[j] = Q1, q_neg(w_roots[r_idx])
            c_bob.append([(1, 1, e_vecs[k]), (1, 1, tuple(vp)), (1, 1, tuple(vm))])
    verify_game(B_c, c_bob, "Cabello_5x9")

    # 3. Real 5x11
    B_r = build_bases_indep(4, classes["H_4_1"]["elems"], U_H0)
    def zv(a, b, c): return (q_of_int((a, 0, 0, 0)), q_of_int((b, 0, 0, 0)), q_of_int((c, 0, 0, 0)))
    r_bob = [
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(1, 1, 0)), (1, 1, zv(1, -1, 0))],
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(1, 2, 0)), (1, 1, zv(2, -1, 0))],
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(2, 1, 0)), (1, 1, zv(1, -2, 0))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(1, 0, 1)), (1, 1, zv(1, 0, -1))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(1, 0, 2)), (1, 1, zv(2, 0, -1))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(2, 0, 1)), (1, 1, zv(1, 0, -2))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 1, 1)), (1, 1, zv(0, 1, -1))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 1, 2)), (1, 1, zv(0, 2, -1))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 2, 1)), (1, 1, zv(0, 1, -2))],
        [
            (45, 128, zv(1, -2, -2)), (45, 128, zv(1, -2, 2)), (45, 128, zv(1, 2, -2)), (45, 128, zv(1, 2, 2)),
            (51, 128, zv(3, -2, -2)), (51, 128, zv(3, -2, 2)), (51, 128, zv(3, 2, -2)), (51, 128, zv(3, 2, 2)),
        ],
        [
            (45, 128, zv(-2, 1, -2)), (45, 128, zv(-2, 1, 2)), (45, 128, zv(2, 1, -2)), (45, 128, zv(2, 1, 2)),
            (51, 128, zv(-2, 3, -2)), (51, 128, zv(-2, 3, 2)), (51, 128, zv(2, 3, -2)), (51, 128, zv(2, 3, 2)),
        ],
    ]
    verify_game(B_r, r_bob, "Real_5x11")

    # 4. Fourier F7 7x7 & 5. H_6_1(F_3) 7x7
    B_f7 = build_bases_indep(6, classes["H_6_0"]["elems"], U_F3)
    z6 = [phase_unit(c, 6) for c in range(3)]
    f7_bob = [
        [(1, 1, e_vecs[2]), (2, 3, (Q1, q_neg(w_roots[0]), Q0)),
         (2, 3, (Q1, q_neg(w_roots[1]), Q0)), (2, 3, (Q1, q_neg(w_roots[2]), Q0))],
    ]
    for c in range(3):
        f7_bob.append([(1, 1, e_vecs[0]), (1, 1, (Q0, Q1, z6[c])), (1, 1, (Q0, Q1, q_neg(z6[c])))])
    for c in range(3):
        f7_bob.append([(1, 1, e_vecs[1]), (1, 1, (Q1, Q0, z6[c])), (1, 1, (Q1, Q0, q_neg(z6[c])))])
    verify_game(B_f7, f7_bob, "Fourier_F7_7x7")

    B_h61 = build_bases_indep(6, classes["H_6_1"]["elems"], U_F3)
    h61_bob = [[(wn, wd, (v[0], v[2], v[1])) for wn, wd, v in p] for p in f7_bob]
    verify_game(B_h61, h61_bob, "H61_F3_iso_F7_7x7")
    print("[4/8] PASS Positive Controls (5/5): Hesse 4x12, Cabello 5x9, Real 5x11, F7 7x7, H_6_1(F_3) 7x7 (0 uncovered words).")


# ==============================================================================
# Step 5: Independent Certs 1..4 Replay (Reverse LDL^dag, Mixed Perp Schur, Rev RREF)
# ==============================================================================
def load_gz_exact(fn):
    p = os.path.join(TRACK_DIR, "certs", fn)
    def nodup(pairs):
        d = {}
        for k, v in pairs:
            assert k not in d, f"Dup key {k}"
            d[k] = v
        return d
    def noflt(tok): raise AssertionError(f"Float {tok} in {fn}")
    with gzip.open(p, "rt", encoding="utf-8") as fh:
        return json.loads(fh.read(), object_pairs_hook=nodup, parse_constant=noflt, parse_float=noflt)


def check_w_membership_indep(bases, elems, n, G_diag, wmem, label):
    m = len(bases)
    assert m == n + 1
    perm = wmem["perm"]
    assert sorted(perm) == list(range(n))
    # Direct unitary check: find D_g = diag(1, zeta_n^a, zeta_n^b) in H mapping B_{1+j} -> B_{1+perm[j]} ray-by-ray!
    g = (0, (elems[perm[0]][1] - elems[0][1]) % n, (elems[perm[0]][2] - elems[0][2]) % n)
    assert g in set(elems), f"{label}: shift not in H"
    D_diag = [phase_unit(e, n) for e in g]
    # Check D_g preserves G (G is diagonal) and maps every ray bases[1+j][a] -> parallel to bases[1+perm[j]][a]
    for j in range(n):
        for a in range(3):
            img = tuple(q_mul(D_diag[r], bases[1 + j][a][r]) for r in range(3))
            assert q_parallel(img, bases[1 + perm[j]][a]), f"{label}: D_g ray action mismatch!"
    inv_perm = [0] * n
    for j, pj in enumerate(perm):
        inv_perm[pj] = j

    G_mat = [
        [(Fraction(G_diag[0]), F0, F0, F0), Q0, Q0],
        [Q0, (Fraction(G_diag[1]), F0, F0, F0), Q0],
        [Q0, Q0, (Fraction(G_diag[2]), F0, F0, F0)],
    ]
    # Note: psd2 certificates express M_b in the author's orthogonal perp basis [B_rays[j] for j != a_idx]
    # We still independently verify M_b >= 0 via our reverse (1,1)-pivot Schur test AND sum B_b M_b B_b^dag == scale*G
    # AND verify every column of B_b is orthogonal to bases[bi][ai]!
    orth_perp = {}
    for bi in range(m):
        for ai in range(3):
            cols = [bases[bi][j] for j in range(3) if j != ai]
            for col in cols:
                assert q_is_zero(q_dot(bases[bi][ai], col))
            # Scale each column to match author's integer-gcd representation? Wait:
            # B_b M_b B_b^dag depends on the scaling of columns of B_b!
            # We MUST use the raw unscaled author basis vectors (from cert) ONLY to evaluate B_b M_b B_b^dag,
            # while verifying orthogonality to bases[bi][ai] and PSD of M_b via reverse Schur!
            orth_perp[(bi, ai)] = [[cols[0][r], cols[1][r]] for r in range(3)]
    return inv_perm, G_mat


def build_raw_author_bases(n, elems, U_cols_raw):
    """Exact integer-gcd scaled bases matching cert psd2 coordinate scaling, verified parallel to unit bases."""
    def phase_2(k, nn):
        k %= nn
        if nn == 3: return [(2, 0, 0, 0), (-1, 0, 0, 1), (-1, 0, 0, -1)][k]
        if nn == 4: return [(2, 0, 0, 0), (0, 2, 0, 0), (-2, 0, 0, 0), (0, -2, 0, 0)][k]
        if nn == 6: return [(2, 0, 0, 0), (1, 0, 0, 1), (-1, 0, 0, 1), (-2, 0, 0, 0), (-1, 0, 0, -1), (1, 0, 0, -1)][k]
    def mul_i(x, y):
        a0, b0, c0, d0 = x
        a1, b1, c1, d1 = y
        return (
            a0*a1 - b0*b1 + 3*c0*c1 - 3*d0*d1,
            a0*b1 + b0*a1 + 3*c0*d1 + 3*d0*c1,
            a0*c1 - b0*d1 + c0*a1 - d0*b1,
            a0*d1 + b0*c1 + c0*b1 + d0*a1,
        )
    def gcd_v(v):
        g = 0
        for x in v:
            for t in x:
                g = math.gcd(g, abs(t))
        return v if g <= 1 else tuple(tuple(t // g for t in x) for x in v)

    U_int = [tuple(tuple(e) for e in col) for col in U_cols_raw]
    bases = [[(Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)]]
    for el in elems:
        ph = [phase_2(e, n) for e in el]
        B = []
        for u in U_int:
            v = gcd_v(tuple(mul_i(ph[r], u[r]) for r in range(3)))
            B.append(tuple(q_of_int(x) for x in v))
        bases.append(B)
    return bases


def verify_wmem_full(unit_bases, raw_bases, elems, n, G_diag, wmem, label):
    inv_perm, G_mat = check_w_membership_indep(unit_bases, elems, n, G_diag, wmem, label)
    m = len(unit_bases)
    # Confirm raw_bases are ray-by-ray parallel to unit_bases and orthogonal
    for bi in range(m):
        for ai in range(3):
            assert q_parallel(raw_bases[bi][ai], unit_bases[bi][ai])
            for aj in range(3):
                if ai != aj:
                    assert q_is_zero(q_dot(raw_bases[bi][ai], raw_bases[bi][aj]))
    perp_raw = {
        (bi, ai): [[raw_bases[bi][j][r] for j in range(3) if j != ai] for r in range(3)]
        for bi in range(m) for ai in range(3)
    }
    covered = set()
    n_p, n_r = 0, 0
    for dec in wmem["decomps"]:
        w = tuple(dec["word"])
        scale = Fraction(dec["scale"])
        assert scale > 0
        acc = [[Q0] * 3 for _ in range(3)]
        if dec["kind"] == "psd2":
            for bi, ai in enumerate(w):
                mv = dec["M"][bi]
                Mb = [
                    [(Fraction(mv[0]), F0, Fraction(mv[1]), F0),
                     (Fraction(mv[4]), Fraction(mv[5]), Fraction(mv[6]), Fraction(mv[7]))],
                    [(Fraction(mv[4]), Fraction(-mv[5]), Fraction(mv[6]), Fraction(-mv[7])),
                     (Fraction(mv[2]), F0, Fraction(mv[3]), F0)],
                ]
                assert q_is_psd_2x2_rev_schur(Mb), f"{label} psd2 failed rev Schur"
                Bq = perp_raw[(bi, ai)]
                Tb = q_mat_mul(q_mat_mul(Bq, Mb), q_mat_dag(Bq))
                for r in range(3):
                    for c in range(3):
                        acc[r][c] = q_add(acc[r][c], Tb[r][c])
            n_p += 1
        elif dec["kind"] == "rank1":
            for wt_p, bi, v_raw in dec["terms"]:
                wt = (Fraction(wt_p[0]), F0, Fraction(wt_p[1]), F0)
                assert q_real_sign(wt) > 0
                v = unpack_vec(v_raw)
                assert q_is_zero(q_dot(unit_bases[bi][w[bi]], v))
                for r in range(3):
                    for c in range(3):
                        acc[r][c] = q_add(acc[r][c], q_mul(wt, q_mul(v[r], q_conj(v[c]))))
            n_r += 1
        else:
            raise AssertionError(dec["kind"])
        for r in range(3):
            for c in range(3):
                assert acc[r][c] == q_scale(scale, G_mat[r][c]), f"{label} sum != scale*G"
        cur = w
        for _ in range(n):
            covered.add(cur)
            cur = (cur[0],) + tuple(cur[1 + inv_perm[k]] for k in range(n))
    assert n_p == wmem["n_psd2"] and n_r == wmem["n_rank1"] and len(covered) == 3 ** m
    return len(covered), n_p, n_r


def verify_clique_indep(bases, words_raw, seps_raw, G_list, exp_k, label):
    m = len(bases)
    words = [tuple(w) for w in words_raw]
    assert len(words) == exp_k and len(set(words)) == exp_k
    mixed_perps = {(bi, ai): q_mixed_perp_basis(bases[bi], ai) for bi in range(m) for ai in range(3)}
    seen = set()
    for i, j, H_raw in seps_raw:
        assert 0 <= i < j < exp_k and (i, j) not in seen
        seen.add((i, j))
        H = unpack_herm(H_raw)
        w1, w2 = words[i], words[j]
        for b1 in range(m):
            v1 = bases[b1][w1[b1]]
            for b2 in range(m):
                v2 = bases[b2][w2[b2]]
                cr = q_herm_cross(v1, v2)
                if all(q_is_zero(t) for t in cr):
                    Bp = mixed_perps[(b1, w1[b1])]
                    M2 = q_mat_mul(q_mat_dag(Bp), q_mat_mul(H, Bp))
                    assert q_is_pd_2x2_rev_schur(M2), f"{label} ({i},{j}) shared plane failed rev Schur"
                else:
                    Hv = [_q_sum([q_mul(H[r][c], cr[c]) for c in range(3)]) for r in range(3)]
                    qf = q_dot(cr, Hv)
                    assert q_is_real(qf) and q_real_sign(qf) > 0, f"{label} ({i},{j}) line <= 0"
        for G in G_list:
            tr = _q_sum([q_mul(H[r][c], G[c][r]) for r in range(3) for c in range(3)])
            assert q_is_real(tr) and q_real_sign(tr) < 0, f"{label} ({i},{j}) Tr(H G) >= 0"
    assert len(seen) == exp_k * (exp_k - 1) // 2
    return len(seen)


def audit_all_certs(classes):
    # --- Cert 1: 5 W_C = empty Farkas duals (reverse LDL^dag + mixed perp rev Schur!) ---
    c1 = load_gz_exact("cert_w_empty_siblings_r10.json.gz")
    assert c1["kind"] == "w_empty_farkas_siblings_r10" and len(c1["certs"]) == 5
    c1_summary = []
    for ent in c1["certs"]:
        hid = ent["H_id"]
        n = ent["H_order"]
        elems = [tuple(e) for e in ent["H_elements"]]
        assert set(elems) == set(classes[hid]["elems"])
        U_cols = [unpack_vec(col) for col in ent["U_cols_q12"]]
        if ent["U_label"] == "H0_rational":
            assert U_cols == exact_U_H0()
        elif ent["U_label"] == "U_Qi_345_complex":
            assert U_cols == exact_U_Qi_ckm(4, 3, 5, 4, 3, 5, 4, 3, 5)
        else:
            raise AssertionError(ent["U_label"])
        bases = build_bases_indep(n, elems, U_cols)
        mixed_perps = {(bi, ai): q_mixed_perp_basis(bases[bi], ai) for bi in range(len(bases)) for ai in range(3)}
        sumH = [[Q0] * 3 for _ in range(3)]
        for cut in ent["cuts"]:
            H = unpack_herm(cut["H"])
            for bi, ai in enumerate(cut["word"]):
                Bp = mixed_perps[(bi, ai)]
                M2 = q_mat_mul(q_mat_dag(Bp), q_mat_mul(H, Bp))
                assert q_is_pd_2x2_rev_schur(M2), f"Cert1 {ent['name']} mixed-perp rev Schur failed"
            for r in range(3):
                for c in range(3):
                    sumH[r][c] = q_add(sumH[r][c], H[r][c])
        negSum = [[q_neg(sumH[r][c]) for c in range(3)] for r in range(3)]
        assert q_is_pd_3x3_rev_ldlt(negSum), f"Cert1 {ent['name']} rev LDL^dag failed"
        c1_summary.append(f"{ent['name']}(|S|={len(ent['cuts'])})")
    print(f"[5/8] PASS Cert 1 (5/5 W_C=empty via reverse-(2,1,0) LDL^dag + mixed-perp rev Schur): {', '.join(c1_summary)}")

    # --- Cert 2: H_4_0(F_3) All-State ---
    c2 = load_gz_exact("cert_h40_f3_allstate_q12.json.gz")
    assert c2["H_id"] == "H_4_0" and c2["H_order"] == 4 and c2["U_label"] == "F3"
    elems2 = [tuple(e) for e in c2["H_elements"]]
    assert set(elems2) == set(classes["H_4_0"]["elems"])
    U2 = [unpack_vec(col) for col in c2["U_cols_q12"]]
    assert all(q_parallel(U2[k], exact_U_F3()[k]) for k in range(3))
    b2 = build_bases_indep(4, elems2, U2)
    raw_b2 = build_raw_author_bases(4, elems2, c2["U_cols_q12"])
    mp2 = {(bi, ai): q_mixed_perp_basis(b2[bi], ai) for bi in range(5) for ai in range(3)}
    sumH2 = [[Q0] * 3 for _ in range(3)]
    Hs2 = []
    for cut in c2["W_singleton_cuts"]:
        wt = Fraction(cut["wt"])
        assert wt > 0
        H = unpack_herm(cut["H"])
        assert q_is_zero(_q_sum([H[0][0], H[1][1], H[2][2]]))
        for bi, ai in enumerate(cut["word"]):
            Bp = mp2[(bi, ai)]
            assert q_is_psd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H, Bp)))
        Hs2.append(H)
        for r in range(3):
            for c in range(3):
                sumH2[r][c] = q_add(sumH2[r][c], q_scale(wt, H[r][c]))
    assert all(q_is_zero(sumH2[r][c]) for r in range(3) for c in range(3))
    rk2 = q_rref_rank_rev_cols(Hs2)
    assert rk2 == 8
    nw2, p2, r2 = verify_wmem_full(b2, raw_b2, elems2, 4, (1, 1, 1), c2["W_membership_I3"], "cert2")
    I3 = [[Q1 if i == j else Q0 for j in range(3)] for i in range(3)]
    np2 = verify_clique_indep(b2, c2["clique_words"], c2["clique_pair_seps"], [I3], 17, "cert2.clq17")

    # --- Cert 3: H_4_2(F_3) 1D Segment + All-State 11-Clique ---
    c3 = load_gz_exact("cert_h42_f3_allstate_q12.json.gz")
    assert c3["H_id"] == "H_4_2" and c3["H_order"] == 4 and c3["U_label"] == "F3"
    elems3 = [tuple(e) for e in c3["H_elements"]]
    assert set(elems3) == set(classes["H_4_2"]["elems"])
    U3 = [unpack_vec(col) for col in c3["U_cols_q12"]]
    assert all(q_parallel(U3[k], exact_U_F3()[k]) for k in range(3))
    b3 = build_bases_indep(4, elems3, U3)
    raw_b3 = build_raw_author_bases(4, elems3, c3["U_cols_q12"])
    mp3 = {(bi, ai): q_mixed_perp_basis(b3[bi], ai) for bi in range(5) for ai in range(3)}
    sumH3 = [[Q0] * 3 for _ in range(3)]
    Hs3 = []
    for cut in c3["W_segment_plane_cuts"]:
        H = unpack_herm(cut["H"])
        assert q_is_zero(H[1][1]) and q_is_zero(q_add(H[0][0], H[2][2]))
        for bi, ai in enumerate(cut["word"]):
            Bp = mp3[(bi, ai)]
            assert q_is_psd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H, Bp)))
        Hs3.append(H)
        for r in range(3):
            for c in range(3):
                sumH3[r][c] = q_add(sumH3[r][c], H[r][c])
    assert all(q_is_zero(sumH3[r][c]) for r in range(3) for c in range(3))
    rk3 = q_rref_rank_rev_cols(Hs3)
    assert rk3 == 7
    for key, exp_sign, exp_t in [("W_lower_cut", 1, Fraction(1, 3)), ("W_upper_cut", -1, Fraction(4, 11))]:
        cut = c3[key]
        H = unpack_herm(cut["H"])
        for bi, ai in enumerate(cut["word"]):
            Bp = mp3[(bi, ai)]
            assert q_is_psd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H, Bp)))
        ct = q_sub(q_add(H[0][0], H[2][2]), q_scale(Fraction(2), H[1][1]))
        c0 = H[1][1]
        assert q_real_sign(ct) == exp_sign and ct[2] == 0 and c0[2] == 0
        assert -c0[0] / ct[0] == exp_t
    nw30, _, _ = verify_wmem_full(b3, raw_b3, elems3, 4, (1, 1, 1), c3["W_membership_G0"], "cert3.G0")
    nw31, _, _ = verify_wmem_full(b3, raw_b3, elems3, 4, (4, 3, 4), c3["W_membership_G1"], "cert3.G1")
    G0_3 = [[(Fraction(1, 3), F0, F0, F0) if i == j else Q0 for j in range(3)] for i in range(3)]
    G1_3 = [
        [(Fraction(4, 11), F0, F0, F0), Q0, Q0],
        [Q0, (Fraction(3, 11), F0, F0, F0), Q0],
        [Q0, Q0, (Fraction(4, 11), F0, F0, F0)],
    ]
    Gmid_3 = [[q_scale(Fraction(1, 2), q_add(G0_3[i][j], G1_3[i][j])) for j in range(3)] for i in range(3)]
    np3 = verify_clique_indep(b3, c3["allstate_clique_words"], c3["allstate_clique_pair_seps"], [G0_3, Gmid_3, G1_3], 11, "cert3.clq11")

    # --- Cert 4: H_6_0(U_Qi_2021) Nonmax-Only ---
    c4 = load_gz_exact("cert_nonmax_only_h60_q12.json.gz")
    assert c4["H_id"] == "H_6_0" and c4["H_order"] == 6 and c4["U_label"] == "U_Qi_2021_345_d90"
    elems4 = [tuple(e) for e in c4["H_elements"]]
    assert set(elems4) == set(classes["H_6_0"]["elems"])
    U4 = [unpack_vec(col) for col in c4["U_cols_q12"]]
    assert U4 == exact_U_Qi_ckm(21, 20, 29, 4, 3, 5, 21, 20, 29)
    b4 = build_bases_indep(6, elems4, U4)
    raw_b4 = build_raw_author_bases(6, elems4, c4["U_cols_q12"])
    mp4 = {(bi, ai): q_mixed_perp_basis(b4[bi], ai) for bi in range(7) for ai in range(3)}
    H_noI = unpack_herm(c4["no_I3_witness"]["H"])
    for bi, ai in enumerate(c4["no_I3_witness"]["word"]):
        Bp = mp4[(bi, ai)]
        assert q_is_psd_2x2_rev_schur(q_mat_mul(q_mat_dag(Bp), q_mat_mul(H_noI, Bp)))
    tr_noI = _q_sum([H_noI[0][0], H_noI[1][1], H_noI[2][2]])
    assert tr_noI == (Fraction(-183767), F0, F0, F0) and q_real_sign(tr_noI) < 0
    nw4, p4, r4 = verify_wmem_full(b4, raw_b4, elems4, 6, (3, 3, 4), c4["W_membership_G0"], "cert4.G0")
    G0_4 = [
        [(Fraction(3, 10), F0, F0, F0), Q0, Q0],
        [Q0, (Fraction(3, 10), F0, F0, F0), Q0],
        [Q0, Q0, (Fraction(4, 10), F0, F0, F0)],
    ]
    np4 = verify_clique_indep(b4, c4["clique_words_at_G0"], c4["clique_pair_seps_at_G0"], [G0_4], 10, "cert4.clq10")

    print(f"[6/8] PASS Certs 2-4 (rev RREF, mixed-perp rev Schur, direct unitary D_g orbits):")
    print(f"      Cert 2 H_4_0(F_3): rev-rk={rk2}, {nw2}/243 words ({p2} psd2+{r2} r1), 17-clique ({np2} pairs)")
    print(f"      Cert 3 H_4_2(F_3): rev-rk={rk3}, [1/3,4/11], {nw30}+{nw31} words, all-state 11-clique ({np3} pairs @ G0,mid,G1)")
    print(f"      Cert 4 H_6_0(U_Qi_2021): I/3 excluded (Tr={tr_noI[0]}), {nw4}/2187 words ({p4} psd2+{r4} r1), 10-clique ({np4} pairs)")


# ==============================================================================
# Step 6: Deep Reconciliation of ALL 4 Result JSON Files
# ==============================================================================
def audit_results_reconciliation():
    rdir = os.path.join(TRACK_DIR, "results")
    s_sum = json.load(open(os.path.join(rdir, "sibling_families_summary_r10.json")))
    s_init = json.load(open(os.path.join(rdir, "sibling_scan_initial_r10.json")))
    s_dd = json.load(open(os.path.join(rdir, "sibling_deep_dive_r10.json")))
    s_pr = json.load(open(os.path.join(rdir, "sibling_probe_discoveries_r10.json")))

    gs = s_sum["global_status"]
    assert gs["alarms_below_45"] == 0 and gs["alarms_real_below_49"] == 0 and gs["non_hesse_m4_viable_found"] == 0
    assert len(s_init["family_scans"]) == 10 and len(s_sum["numerical_family_table"]) == 10
    tot_init = 0
    for fscan, srow in zip(s_init["family_scans"], s_sum["numerical_family_table"]):
        assert fscan["H_class"]["id"] == srow["id"]
        assert fscan["n_alarms"] == 0 and len(fscan["all_alarms"]) == 0 and srow["scan_alarms"] == 0
        st = fscan["stats"]
        assert st["total_tested"] == srow["scan_total"]
        assert st["degenerate_skipped"] == srow["scan_degen"]
        assert st["W_empty"] == srow["scan_W_empty"]
        assert st["dead_at_I_not_Wchecked"] == srow["scan_dead_at_I_not_Wchecked"]
        assert st["W_uncertain"] == srow["scan_W_uncertain"] == 0
        assert st["live_at_I"] == srow["scan_live_I"]
        assert st["dead_at_I_live_W"] == srow["scan_live_W_only"]
        assert st["by_cat"] == srow["by_cat"]
        assert sum(v["tested"] for v in st["by_cat"].values()) == st["total_tested"]
        assert (st["degenerate_skipped"] + st["W_empty"] + st["dead_at_I_not_Wchecked"]
                + st["W_uncertain"] + st["live_at_I"] + st["dead_at_I_live_W"]) == st["total_tested"]
        tot_init += st["total_tested"]
    assert tot_init == gs["total_initial_scan_configs"] == 3630

    # Deep dive reconciliation
    assert s_dd["standout_results"] == s_sum["numerical_standouts"] and len(s_dd["standout_results"]) == 19
    assert s_dd["f3_neighborhood"] == s_sum["numerical_f3_neighborhood"]
    tot_f3 = sum(x["live_I"] + x["live_W_only"] + x["W_empty"] for v in s_dd["f3_neighborhood"].values() for x in v)
    assert tot_f3 == gs["total_f3_nbhd_configs"] == 200
    assert len(s_dd["viability_opt"]) == gs["total_nelder_mead_runs"] == 24
    assert sum(x["evals"] for x in s_dd["viability_opt"]) == gs["total_nelder_mead_evals"] == 2319

    # Probe discoveries reconciliation
    assert s_pr["true_w_scan_nonmax"] == s_sum["numerical_true_w_nonmax_scan"]
    tot_tw = sum(v["checked"] for v in s_pr["true_w_scan_nonmax"].values())
    assert tot_tw == gs["total_true_w_nonmax_probes"] == 240
    assert all(v["W_nonempty"] == 0 for v in s_pr["true_w_scan_nonmax"].values())

    # Cert byte sizes & SHA-256 in summary
    tot_b = 0
    for fn, meta in s_sum["exact_certificates"]["files"].items():
        p = os.path.join(TRACK_DIR, "certs", fn)
        assert os.path.getsize(p) == meta["bytes"] and sha256_file(p) == meta["sha256"]
        tot_b += meta["bytes"]
    assert tot_b == s_sum["exact_certificates"]["total_compressed_bytes"] == 298394
    print("[7/8] PASS Deep Reconciliation across all 4 results/*.json: 3,630 init + 200 F3-nbhd + 240 nonmax + 24 NM (2,319 evals), 0 alarms, 19 standouts, 4 certs=298,394 B.")


# ==============================================================================
# Step 7: 16 Hostile CLI Disk Tampers Against Unmodified verify_sibling_families_r10.py
# ==============================================================================
def audit_hostile_cli_tampers():
    with tempfile.TemporaryDirectory(prefix="audit_sib_r10_") as tmp:
        shutil.copy2(VERIFIER_PY, os.path.join(tmp, "verify_sibling_families_r10.py"))
        shutil.copytree(os.path.join(TRACK_DIR, "certs"), os.path.join(tmp, "certs"))
        shutil.copytree(os.path.join(TRACK_DIR, "results"), os.path.join(tmp, "results"))

        vcopy = os.path.join(tmp, "verify_sibling_families_r10.py")
        # Baseline clean run in tmp must PASS
        r0 = subprocess.run(["/usr/bin/python3", "-B", vcopy], capture_output=True, text=True)
        assert r0.returncode == 0, f"Clean tmp run failed:\n{r0.stderr}"

        def run_tamper(name, rel_path, mutate_bytes_fn):
            target = os.path.join(tmp, rel_path)
            orig = open(target, "rb").read()
            mutated = mutate_bytes_fn(orig)
            assert mutated != orig, f"Tamper {name} was a no-op!"
            open(target, "wb").write(mutated)
            try:
                r = subprocess.run(["/usr/bin/python3", "-B", vcopy], capture_output=True, text=True)
                assert r.returncode != 0, f"HOSTILE CLI TAMPER NOT REJECTED: {name}"
            finally:
                open(target, "wb").write(orig)

        def gz_json_tamper(mut_obj):
            def _fn(raw):
                obj = json.loads(gzip.decompress(raw).decode("utf-8"))
                mut_obj(obj)
                return gzip.compress(json.dumps(obj, separators=(",", ":")).encode("utf-8"))
            return _fn

        def gz_text_tamper(mut_txt):
            def _fn(raw):
                txt = gzip.decompress(raw).decode("utf-8")
                ntxt = mut_txt(txt)
                assert ntxt != txt
                return gzip.compress(ntxt.encode("utf-8"))
            return _fn

        # 1. Float literal in Cert 1
        run_tamper("T01_c1_float", "certs/cert_w_empty_siblings_r10.json.gz",
                   gz_text_tamper(lambda s: s.replace('"scale":256', '"scale":256.0', 1)))
        # 2. Duplicate JSON key in Cert 1
        run_tamper("T02_c1_dup_key", "certs/cert_w_empty_siblings_r10.json.gz",
                   gz_text_tamper(lambda s: s.replace('"scale":256', '"scale":256,"scale":256', 1)))
        # 3. Drop 1 cut in Cert 1 U_Qi_345
        run_tamper("T03_c1_drop_cut", "certs/cert_w_empty_siblings_r10.json.gz",
                   gz_json_tamper(lambda d: d["certs"][1]["cuts"].pop()))
        # 4. Substitute H_0 for U_Qi_345 in Cert 1
        run_tamper("T04_c1_swap_U", "certs/cert_w_empty_siblings_r10.json.gz",
                   gz_json_tamper(lambda d: d["certs"][1].__setitem__("U_cols_q12", d["certs"][0]["U_cols_q12"])))
        # 5. Bool-as-int in Cert 2
        run_tamper("T05_c2_bool_wt", "certs/cert_h40_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: d["W_singleton_cuts"][0].__setitem__("wt", True)))
        # 6. Zero ALL 18 singleton cuts in Cert 2 (passes traceless, 2x2 PSD, wt>0, sum==0; ONLY rank==8 catches!)
        run_tamper("T06_c2_zero_rank_drop", "certs/cert_h40_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: [c.__setitem__("H", [0]*18) for c in d["W_singleton_cuts"]]))
        # 7. Identity perm [0,1,2,3] in Cert 2 (IS a group element, ONLY 243-word coverage catches!)
        run_tamper("T07_c2_id_perm_uncovered", "certs/cert_h40_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: d["W_membership_I3"].__setitem__("perm", [0, 1, 2, 3])))
        # 8. Non-group perm [1,0,3,2] in Cert 2
        run_tamper("T08_c2_nongroup_perm", "certs/cert_h40_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: d["W_membership_I3"].__setitem__("perm", [1, 0, 3, 2])))
        # 9. Perturb off-diagonal of Cert 2 clique separator (preserves Tr(H I_3)<0, breaks line positivity!)
        run_tamper("T09_c2_clq_line_break", "certs/cert_h40_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: d["clique_pair_seps"][0][2].__setitem__(6, d["clique_pair_seps"][0][2][6] + 1000000)))
        # 10. Zero ALL 24 segment cuts in Cert 3 (passes H11=0, H00+H22=0, 2x2 PSD, sum==0; ONLY rank==7 catches!)
        run_tamper("T10_c3_zero_seg_rank", "certs/cert_h42_f3_allstate_q12.json.gz",
                   gz_json_tamper(lambda d: [c.__setitem__("H", [0]*18) for c in d["W_segment_plane_cuts"]]))
        # 11. Add +I_3 to Cert 3 W_upper_cut (stays strictly 2x2 PSD on all 5 rays, shifts endpoint > 4/11!)
        def _shift_hi(d):
            h = d["W_upper_cut"]["H"]
            h[0] += 1; h[2] += 1; h[4] += 1
        run_tamper("T11_c3_shift_upper_cut", "certs/cert_h42_f3_allstate_q12.json.gz", gz_json_tamper(_shift_hi))
        # 12. Break ONLY G1 while preserving Tr(H G0) < 0 in Cert 3 all-state clique
        def _break_g1(d):
            h = d["allstate_clique_pair_seps"][0][2]
            h[0] += 1000000; h[2] -= 2000000; h[4] += 1000000
        run_tamper("T12_c3_break_G1_only", "certs/cert_h42_f3_allstate_q12.json.gz", gz_json_tamper(_break_g1))
        # 13. Duplicate an orbit in Cert 3 W_membership_G1 (preserves n_orbits=72, leaves words uncovered!)
        def _dup_g1_orb(d):
            decs = d["W_membership_G1"]["decomps"]
            # Find two psd2 entries so n_psd2 stays identical
            p_idxs = [i for i, x in enumerate(decs) if x["kind"] == "psd2"]
            decs[p_idxs[1]] = copy.deepcopy(decs[p_idxs[0]])
        run_tamper("T13_c3_dup_G1_orbit", "certs/cert_h42_f3_allstate_q12.json.gz", gz_json_tamper(_dup_g1_orb))
        # 14. Add +100000*I_3 to Cert 4 no_I3_witness (stays PSD on all 7 rays, flips Tr > 0!)
        def _flip_noi(d):
            h = d["no_I3_witness"]["H"]
            h[0] += 100000; h[2] += 100000; h[4] += 100000
        run_tamper("T14_c4_addI_noI3", "certs/cert_nonmax_only_h60_q12.json.gz", gz_json_tamper(_flip_noi))
        # 15. Perturb psd2 matrix off-diag in Cert 4 W_membership_G0
        run_tamper("T15_c4_psd2_perturb", "certs/cert_nonmax_only_h60_q12.json.gz",
                   gz_json_tamper(lambda d: d["W_membership_G0"]["decomps"][0]["M"][0].__setitem__(4, d["W_membership_G0"]["decomps"][0]["M"][0][4] + 1)))
        # 16. Tamper cert SHA-256 in summary JSON
        def _bad_sha(raw):
            obj = json.loads(raw.decode("utf-8"))
            fn = "cert_w_empty_siblings_r10.json.gz"
            s = obj["exact_certificates"]["files"][fn]["sha256"]
            obj["exact_certificates"]["files"][fn]["sha256"] = ("0" if s[0] != "0" else "1") + s[1:]
            return json.dumps(obj, indent=2).encode("utf-8")
        run_tamper("T16_summary_sha", "results/sibling_families_summary_r10.json", _bad_sha)

    print("[8/8] PASS Hostile CLI Disk Tampers: 16/16 rejected by unmodified verify_sibling_families_r10.py (57/57 combined with author's 41).")


def main():
    t0 = time.monotonic()
    audit_integrity_and_hygiene()
    classes = audit_theorem_s1()
    audit_theorem_s2()
    audit_positive_controls(classes)
    audit_all_certs(classes)
    audit_results_reconciliation()
    audit_hostile_cli_tampers()
    print(f"ALL 8/8 INDEPENDENT AUDIT CHECKS FOR round10/sibling_families/ PASSED in {time.monotonic() - t0:.2f} s.")


if __name__ == "__main__":
    main()
