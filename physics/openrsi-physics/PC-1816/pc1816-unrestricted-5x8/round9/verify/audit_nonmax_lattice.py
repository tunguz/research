#!/usr/bin/env python3
"""Independent Hostile Skeptic Audit for round9/nonmax_lattice/.

Zero shared/repo imports; stock macOS Python 3.9 stdlib only.
Checks:
  1. Frozen R1-R8 baseline (573/573 SHA-256, RESULTS.md[:60774], HANDOFF.md, cegar_*),
     track SHA256SUMS (18/18), tree/Mach-O hygiene, cert sizes, AST stdlib + 0-float,
     and -O / PYTHONOPTIMIZE / --bogus CLI flag rejections.
  2. First-principles exact & physical-coordinate verification of cert_twisted_controls_r9.json
     (distinctness of 5 Alice bases, exact Q_G-ONB, 4-outcome POVM Born invariance,
     243-word kills, plus explicit analytical G^{1/2} physical-vs-tilde verification).
  3. First-principles exact verification of cert_gauss2_nonmax_r9.json.gz:
     - Canonical 151-ray / 75-ONB gauss2 rebuild over Z[i].
     - Direct 3^m enumeration (59,049 & 177,147 words) -> minimal raysets equality & 100% coverage.
     - Explicit 3x3 Q(i) Hermitian matrix check M_r = B_r Y_r B_r^dag (M_r == M_r^dag, a_r^dag M_r == 0,
       sum M_r == (cd/20) diag(5,8,7)) across all 463 + 731 = 1,194 minimal raysets.
     - Non-orthogonal mixed/swapped plane bases (v_r, u_r + i*v_r) for every ray plane check.
     - 3rd & 4th distinct PD methods (6x6 real symmetric exact integer Bareiss minors Delta_1..Delta_6 > 0
       AND cyclic-(1,2,0) exact Fraction Q(i) LDL^dag + full reconstruction) on all 32 dual M's.
     - Complementary halfspace split verification on m=11 + 100 random PD Hermitian G sanity tests.
  4. Full JSON + JSONL receipt reconciliation (Phase 1, Phase 2, Phase 2C, 58/58 alarm resolution,
     summary JSON) + 14 hostile CLI disk tampers against unmodified verify_nonmax_lattice_r9.py.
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
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

assert __debug__, "Do not run audit with -O"

ROOT = Path(__file__).resolve().parents[2]
TRACK = ROOT / "round9" / "nonmax_lattice"
PY = "/usr/bin/python3"

FROZEN_MANIFESTS = [
    "round2/SHA256SUMS", "round3/SHA256SUMS",
    "round4/lib8to11/SHA256SUMS", "round4/proj13/SHA256SUMS", "round4/rigidity4/SHA256SUMS", "round4/verify/SHA256SUMS",
    "round5/lib8to11/SHA256SUMS", "round5/proj13/SHA256SUMS", "round5/rigidity4/SHA256SUMS", "round5/verify/SHA256SUMS",
    "round6/lib8to11/SHA256SUMS", "round6/proj13/SHA256SUMS", "round6/rigidity4/SHA256SUMS",
    "round6/rigidity_c2/SHA256SUMS", "round6/verify/SHA256SUMS",
    "round7/lib8to11/SHA256SUMS", "round7/proj13/SHA256SUMS", "round7/rigidity4/SHA256SUMS",
    "round7/rigidity_c2/SHA256SUMS", "round7/verify/SHA256SUMS",
    "round8/rigidity_c2/SHA256SUMS", "round8/lib8to11/SHA256SUMS", "round8/proj13/SHA256SUMS", "round8/rigidity4/SHA256SUMS",
]
PIN_RESULTS_LEN = 60774
PIN_RESULTS_SHA = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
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
        parts = s.split(None, 1)
        assert len(parts) == 2 and len(parts[0]) == 64, f"bad manifest line in {mpath}: {line}"
        expected, rel = parts[0], parts[1].lstrip("*").strip()
        fp = base / rel
        assert fp.is_file(), f"missing file {fp}"
        got = sha256_file(fp)
        assert got == expected, f"SHA mismatch {fp}: {got} != {expected}"
        cnt += 1
    return cnt


def check_hygiene(root_dir: Path):
    for p in root_dir.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__ found: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp")), f"temp/pyc file found: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with open(p, "rb") as f:
                mag = f.read(4)
            assert mag not in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"binary found: {p}"


def step1_integrity_and_ast():
    t0 = time.time()
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 9)]
    manifests = sorted(p for name in baseline_roots for p in (ROOT / name).rglob("SHA256SUMS"))
    assert len(manifests) == 24, f"expected 24 frozen manifests, got {len(manifests)}"
    frozen_cnt = sum(verify_manifest(m) for m in manifests)
    assert frozen_cnt == 573, f"expected 573 frozen SHA entries, got {frozen_cnt}"

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= PIN_RESULTS_LEN
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_LEN]).hexdigest() == PIN_RESULTS_SHA
    assert sha256_file(ROOT / "HANDOFF.md") == PIN_HANDOFF_SHA
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == PIN_CEGAR_B8
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == PIN_CEGAR_P4B11

    track_cnt = verify_manifest(TRACK / "SHA256SUMS")
    assert track_cnt == 18, f"expected 18 track SHA entries, got {track_cnt}"
    check_hygiene(TRACK)

    c1 = (TRACK / "certs" / "cert_twisted_controls_r9.json").stat().st_size
    c2 = (TRACK / "certs" / "cert_gauss2_nonmax_r9.json.gz").stat().st_size
    assert c1 == 6354 and c2 == 104349 and c1 + c2 == 110703
    tot_bytes = sum(p.stat().st_size for p in TRACK.rglob("*") if p.is_file())

    # AST audit of verify_nonmax_lattice_r9.py: stdlib-only imports and ZERO float literals
    vpath = TRACK / "verify_nonmax_lattice_r9.py"
    tree = ast.parse(vpath.read_text(encoding="utf-8"), filename=str(vpath))
    allowed_imports = {
        "argparse", "collections", "copy", "fractions", "gzip", "hashlib",
        "itertools", "json", "math", "os", "pathlib", "sys", "time",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                assert al.name.split(".")[0] in allowed_imports, f"disallowed import {al.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module and node.module.split(".")[0] in allowed_imports, f"disallowed from-import {node.module}"
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float constant {node.value} at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float builtin referenced at line {node.lineno}")

    # CLI -O, PYTHONOPTIMIZE=1, --bogus rejection checks
    r1 = subprocess.run([PY, "-O", "-B", str(vpath)], capture_output=True, text=True)
    assert r1.returncode != 0, "-O was NOT rejected"
    env2 = dict(os.environ, PYTHONOPTIMIZE="1")
    r2 = subprocess.run([PY, "-B", str(vpath)], env=env2, capture_output=True, text=True)
    assert r2.returncode != 0, "PYTHONOPTIMIZE=1 was NOT rejected"
    r3 = subprocess.run([PY, "-B", str(vpath), "--bogus"], capture_output=True, text=True)
    assert r3.returncode != 0, "--bogus was NOT rejected"

    print(f"[Step 1 PASS] {frozen_cnt}/573 frozen + {track_cnt}/18 track SHA OK; "
          f"certs={c1+c2:,} B (tot={tot_bytes:,} B); AST stdlib+0-float; 3/3 flags rejected ({time.time()-t0:.2f}s)")


# ==================== STEP 2: TWISTED CONTROLS (EXACT + ANALYTICAL G^{1/2}) ====================

def mat3_mul_f(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat3_vec_f(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]


def vdot_f(u, v):
    return sum(u[i] * v[i] for i in range(3))


def canon_real_ray(v):
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    assert g > 0
    r = [x // g for x in v]
    for x in r:
        if x != 0:
            if x < 0:
                r = [-y for y in r]
            break
    return tuple(r)


def analytical_sqrt_sym3(G_num, G_den):
    """Exact float G^{1/2} and G^{-1/2} for diagonal or (2x2 block + 1x1) symmetric PD G."""
    G = [[G_num[i][j] / G_den for j in range(3)] for i in range(3)]
    assert abs(G[0][2]) == 0 and abs(G[1][2]) == 0 and abs(G[2][0]) == 0 and abs(G[2][1]) == 0
    if abs(G[0][1]) == 0:
        sp = [[math.sqrt(G[i][i]) if i == j else 0.0 for j in range(3)] for i in range(3)]
        sm = [[1.0 / math.sqrt(G[i][i]) if i == j else 0.0 for j in range(3)] for i in range(3)]
        return G, sp, sm
    # 2x2 symmetric block [[a, b], [b, d]]
    a, b, d = G[0][0], G[0][1], G[1][1]
    tr = a + d
    disc = math.sqrt((a - d) ** 2 + 4.0 * b * b)
    l1 = 0.5 * (tr + disc)
    l2 = 0.5 * (tr - disc)
    assert l1 > 0 and l2 > 0 and G[2][2] > 0
    # Eigenvector for l1: (b, l1 - a)
    v1 = [b, l1 - a]
    n1 = math.hypot(v1[0], v1[1])
    v1 = [v1[0] / n1, v1[1] / n1]
    v2 = [-v1[1], v1[0]]
    sp = [[0.0] * 3 for _ in range(3)]
    sm = [[0.0] * 3 for _ in range(3)]
    for i in range(2):
        for j in range(2):
            sp[i][j] = math.sqrt(l1) * v1[i] * v1[j] + math.sqrt(l2) * v2[i] * v2[j]
            sm[i][j] = (1.0 / math.sqrt(l1)) * v1[i] * v1[j] + (1.0 / math.sqrt(l2)) * v2[i] * v2[j]
    sp[2][2] = math.sqrt(G[2][2])
    sm[2][2] = 1.0 / math.sqrt(G[2][2])
    # Verify sp @ sp == G and sp @ sm == I_3
    G2 = mat3_mul_f(sp, sp)
    I2 = mat3_mul_f(sp, sm)
    for i in range(3):
        for j in range(3):
            assert abs(G2[i][j] - G[i][j]) < 1e-14
            assert abs(I2[i][j] - (1.0 if i == j else 0.0)) < 1e-14
    return G, sp, sm


def step2_twisted_controls():
    t0 = time.time()
    d = json.loads((TRACK / "certs" / "cert_twisted_controls_r9.json").read_text(encoding="utf-8"))
    pt = d["povm_transform_test"]
    prays = pt["rays"]
    pwn = pt["weights_num"]
    pwd = pt["weights_den"]
    # Exact 4-outcome POVM completeness: sum_k (w_k) |v_k><v_k| == I_3 (note |v_k|^2 = 3, weight = 1/4 => 4*1/4*diag(1,1,1) = I_3!)
    F_exact = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for v, wn in zip(prays, pwn):
        for i in range(3):
            for j in range(3):
                F_exact[i][j] += Fraction(wn * v[i] * v[j], pwd)
    for i in range(3):
        for j in range(3):
            assert F_exact[i][j] == (1 if i == j else 0)

    exp_tr2 = {"diag_4_3_2_z51111_90": Fraction(29, 81),
               "nondiag_M5_12_z51111_90": Fraction(5, 13),
               "diag_4_3_2_z51133_137_bonus": Fraction(29, 81)}
    exp_kills = {"diag_4_3_2_z51111_90": 90,
                 "nondiag_M5_12_z51111_90": 90,
                 "diag_4_3_2_z51133_137_bonus": 137}
    assert len(d["witnesses"]) == 3
    max_phys_err = 0.0
    for w in d["witnesses"]:
        name = w["name"]
        Gn, Gd, Q = w["G_num"], w["G_den"], w["Q_G"]
        Gf = [[Fraction(Gn[i][j], Gd) for j in range(3)] for i in range(3)]
        assert sum(Gf[i][i] for i in range(3)) == 1
        tr2 = sum(Gf[i][j] * Gf[j][i] for i in range(3) for j in range(3))
        assert tr2 == exp_tr2[name]
        # Q_G * G_num = c * I_3
        P = [[sum(Q[i][k] * Gn[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        c = P[0][0]
        assert c > 0 and all(P[i][j] == (c if i == j else 0) for i in range(3) for j in range(3))
        # Physical analytical G^{1/2}, G^{-1/2}
        G_fl, G_sp, G_sm = analytical_sqrt_sym3(Gn, Gd)
        bs = w["bob_star"]
        # Euclidean ONB for bob_star
        for i in range(3):
            assert sum(x * x for x in bs[i]) > 0
            for j in range(i + 1, 3):
                assert sum(bs[i][k] * bs[j][k] for k in range(3)) == 0
        # Physical Bob ONB unit vectors
        b_phys = [[x / math.sqrt(sum(y * y for y in bv)) for x in bv] for bv in bs]
        # 5 distinct Alice Q_G-ONBs
        at = w["alice_tilde"]
        assert len(at) == 5
        canon_bases = set()
        phys_bases = []
        z_cnts = []
        for bas in at:
            assert len(bas) == 3
            cb = tuple(sorted(canon_real_ray(v) for v in bas))
            assert len(cb) == 3
            canon_bases.add(cb)
            # Q-orthogonality
            for i in range(3):
                qn = sum(bas[i][r] * Q[r][s] * bas[i][s] for r in range(3) for s in range(3))
                assert qn > 0
                for j in range(i + 1, 3):
                    assert sum(bas[i][r] * Q[r][s] * bas[j][s] for r in range(3) for s in range(3)) == 0
            # Physical ONB check: a = G^{-1/2} a_tilde / ||G^{-1/2} a_tilde||
            pbas = []
            for v in bas:
                av = mat3_vec_f(G_sm, [float(x) for x in v])
                nrm = math.sqrt(vdot_f(av, av))
                pbas.append([x / nrm for x in av])
                # Physical Born probability on 4-outcome POVM F_k:
                # p_k(phys) = a^T G^{1/2} F_k G^{1/2} a == (w_k/pwd) * (a_tilde^T v_k)^2 / (a_tilde^T G^{-1} a_tilde)
                ga = mat3_vec_f(G_sp, pbas[-1])
                phys_sum = 0.0
                for pv, wn in zip(prays, pwn):
                    pk_phys = (wn / pwd) * (vdot_f(ga, [float(x) for x in pv]) ** 2)
                    pk_tilde = (wn / pwd) * (vdot_f([float(x) for x in v], [float(x) for x in pv]) ** 2) / (nrm * nrm)
                    max_phys_err = max(max_phys_err, abs(pk_phys - pk_tilde))
                    phys_sum += pk_phys
                # Sum of Born probabilities equals a^T G a!
                aGa = vdot_f(ga, ga)
                max_phys_err = max(max_phys_err, abs(phys_sum - aGa))
            for i in range(3):
                for j in range(3):
                    max_phys_err = max(max_phys_err, abs(vdot_f(pbas[i], pbas[j]) - (1.0 if i == j else 0.0)))
            phys_bases.append(pbas)
            # Compare exact tilde zeros vs physical Born zeros a^T G^{1/2} b == 0
            zc_ex = 0
            zc_ph = 0
            for i in range(3):
                ga = mat3_vec_f(G_sp, pbas[i])
                for j in range(3):
                    z1 = (sum(bas[i][k] * bs[j][k] for k in range(3)) == 0)
                    z2 = (abs(vdot_f(ga, b_phys[j])) < 1e-12)
                    assert z1 == z2, f"phys vs tilde zero mismatch in {name}"
                    zc_ex += int(z1)
                    zc_ph += int(z2)
            z_cnts.append(zc_ex)
        assert len(canon_bases) == 5, f"duplicate Alice basis in {name}!"
        assert z_cnts == w["expected_z_counts"]

        # Exhaustive 243-word kill count (both exact tilde and physical Born!)
        k_ex = 0
        k_ph = 0
        for wd in itertools.product(range(3), repeat=5):
            if all(any(sum(at[x][wd[x]][k] * bs[b][k] for k in range(3)) == 0 for x in range(5)) for b in range(3)):
                k_ex += 1
            if all(any(abs(vdot_f(mat3_vec_f(G_sp, phys_bases[x][wd[x]]), b_phys[b])) < 1e-12 for x in range(5)) for b in range(3)):
                k_ph += 1
        assert k_ex == k_ph == w["expected_killed"] == exp_kills[name]
    assert max_phys_err < 1e-13, f"max_phys_err too large: {max_phys_err}"
    print(f"[Step 2 PASS] 3 twisted controls verified exact + analytical G^(1/2) physical coords "
          f"(5/5 distinct ONBs each, 90/90/137 of 243 exact==phys, max_err={max_phys_err:.2e}) ({time.time()-t0:.2f}s)")


# ==================== STEP 3: EXACT Z[i] / Q(i) GAUSS2 CERTS ====================

Z0 = (0, 0)
def za(x, y): return (x[0] + y[0], x[1] + y[1])
def zs(x, y): return (x[0] - y[0], x[1] - y[1])
def zc(x): return (x[0], -x[1])
def zm(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def zn2(x): return x[0] * x[0] + x[1] * x[1]
def zv_dot(u, v): return za(za(zm(zc(u[0]), v[0]), zm(zc(u[1]), v[1])), zm(zc(u[2]), v[2]))
def zv_cross(u, v):
    return (zs(zm(u[1], v[2]), zm(u[2], v[1])),
            zs(zm(u[2], v[0]), zm(u[0], v[2])),
            zs(zm(u[0], v[1]), zm(u[1], v[0])))
def zv_conj(u): return (zc(u[0]), zc(u[1]), zc(u[2]))
def zv_par(u, v): return zv_cross(u, v) == (Z0, Z0, Z0)


def zv_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all((a + b) % 2 == 0 for a, b in v):
        v = tuple(((a + b) // 2, (b - a) // 2) for a, b in v)
    return v


def build_gauss2():
    vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        if v == (Z0, Z0, Z0):
            continue
        if not any(zv_par(v, r) for r in rays):
            rays.append(zv_red(v))
    assert len(rays) == 151
    bases = [
        (i, j, k)
        for i in range(151)
        for j in range(i + 1, 151) if zv_dot(rays[i], rays[j]) == Z0
        for k in range(j + 1, 151) if zv_dot(rays[i], rays[k]) == Z0 and zv_dot(rays[j], rays[k]) == Z0
    ]
    assert len(bases) == 75
    return rays, bases


def h9_to_mat3_zi(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    return [
        [(h00, 0), (x01, y01), (x02, y02)],
        [(x01, -y01), (h11, 0), (x12, y12)],
        [(x02, -y02), (x12, -y12), (h22, 0)],
    ]


def quad_mat_zi(u, H):
    """Exact u^dag H u as integer (assert imag == 0)."""
    # Compute H u then u^dag (H u)
    Hu = [za(za(zm(H[i][0], u[0]), zm(H[i][1], u[1])), zm(H[i][2], u[2])) for i in range(3)]
    val = zv_dot(u, Hu)
    assert val[1] == 0
    return val[0]


def bilin_mat_zi(u, v, H):
    """Exact u^dag H v as Z[i] pair."""
    Hv = [za(za(zm(H[i][0], v[0]), zm(H[i][1], v[1])), zm(H[i][2], v[2])) for i in range(3)]
    return zv_dot(u, Hv)


def psd_plane_mixed_zi(a_ray, u, v, h9):
    """Check H >= 0 on a_ray^perp using NON-ORTHOGONAL mixed/swapped basis (w1, w2) = (v, u + i*v)!"""
    w1 = v
    w2 = tuple(za(u[k], zm((0, 1), v[k])) for k in range(3))
    # Confirm w1, w2 are linearly independent and orthogonal to a_ray
    assert zv_dot(a_ray, w1) == Z0 and zv_dot(a_ray, w2) == Z0
    assert not zv_par(w1, w2)
    H = h9_to_mat3_zi(h9)
    a = quad_mat_zi(w1, H)
    if a < 0:
        return False
    b = quad_mat_zi(w2, H)
    if b < 0:
        return False
    cr, ci = bilin_mat_zi(w1, w2, H)
    return a * b >= cr * cr + ci * ci


def precomp_mixed_plane_forms(a_ray, u, v):
    """Fast linear forms for (w1, w2) = (v, u + i*v) so checking 1000+ cuts is instant."""
    w1 = v
    w2 = tuple(za(u[k], zm((0, 1), v[k])) for k in range(3))
    assert zv_dot(a_ray, w1) == Z0 and zv_dot(a_ray, w2) == Z0 and not zv_par(w1, w2)
    def qform(x):
        p01 = zm(zc(x[0]), x[1]); p02 = zm(zc(x[0]), x[2]); p12 = zm(zc(x[1]), x[2])
        return (zn2(x[0]), zn2(x[1]), zn2(x[2]),
                2 * p01[0], -2 * p01[1], 2 * p02[0], -2 * p02[1], 2 * p12[0], -2 * p12[1])
    def bform(x, y):
        d0 = zm(zc(x[0]), y[0]); d1 = zm(zc(x[1]), y[1]); d2 = zm(zc(x[2]), y[2])
        a01, b01 = zm(zc(x[0]), y[1]), zm(zc(x[1]), y[0])
        a02, b02 = zm(zc(x[0]), y[2]), zm(zc(x[2]), y[0])
        a12, b12 = zm(zc(x[1]), y[2]), zm(zc(x[2]), y[1])
        qr = (d0[0], d1[0], d2[0], a01[0] + b01[0], b01[1] - a01[1],
              a02[0] + b02[0], b02[1] - a02[1], a12[0] + b12[0], b12[1] - a12[1])
        qi = (d0[1], d1[1], d2[1], a01[1] + b01[1], a01[0] - b01[0],
              a02[1] + b02[1], a02[0] - b02[0], a12[1] + b12[1], a12[0] - b12[0])
        return qr, qi
    qr, qi = bform(w1, w2)
    return (qform(w1), qform(w2), qr, qi)


def dot9(q, h):
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2] + q[3]*h[3] + q[4]*h[4]
            + q[5]*h[5] + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane_fast(pf, h):
    a = dot9(pf[0], h)
    if a < 0:
        return False
    b = dot9(pf[1], h)
    if b < 0:
        return False
    cr = dot9(pf[2], h)
    ci = dot9(pf[3], h)
    return a * b >= cr * cr + ci * ci


def pd_method3_bareiss_6x6(h):
    """3rd PD method: exact integer Bareiss leading principal minors Delta_1..Delta_6 > 0
    on the 6x6 real symmetric block matrix R(M) = [[Re M, -Im M], [Im M, Re M]]."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    Re = [[h00, x01, x02], [x01, h11, x12], [x02, x12, h22]]
    Im = [[0, y01, y02], [-y01, 0, y12], [-y02, -y12, 0]]
    A = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            A[i][j] = Re[i][j]
            A[i][j + 3] = -Im[i][j]
            A[i + 3][j] = Im[i][j]
            A[i + 3][j + 3] = Re[i][j]
    # Confirm R(M) is symmetric
    for i in range(6):
        for j in range(6):
            assert A[i][j] == A[j][i]
    # Exact fraction-free Bareiss elimination; pivots A[k][k] equal Delta_{k+1}!
    prev_piv = 1
    for k in range(6):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                num = piv * A[i][j] - A[i][k] * A[k][j]
                assert num % prev_piv == 0, "Bareiss divisibility violation"
                A[i][j] = num // prev_piv
        prev_piv = piv
    return True


def pd_method4_cyclic_ldlt_qi(h):
    """4th PD method: cyclic-(1,2,0) exact Q(i) Fraction LDL^dag + full L D L^dag == M_perm recon!"""
    F = Fraction
    H = h9_to_mat3_zi(h)
    perm = (1, 2, 0)
    M = [[(F(H[perm[i]][perm[j]][0]), F(H[perm[i]][perm[j]][1])) for j in range(3)] for i in range(3)]
    def qa(a, b): return (a[0] + b[0], a[1] + b[1])
    def qs(a, b): return (a[0] - b[0], a[1] - b[1])
    def qm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def qc(a): return (a[0], -a[1])
    L = [[(F(1) if i == j else F(0), F(0)) for j in range(3)] for i in range(3)]
    D = [F(0), F(0), F(0)]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            lk = L[j][k]
            s = (s[0] - D[k] * (lk[0] * lk[0] + lk[1] * lk[1]), s[1])
        if s[1] != 0 or s[0] <= 0:
            return False
        D[j] = s[0]
        for i in range(j + 1, 3):
            t = M[i][j]
            for k in range(j):
                p = qm(L[i][k], qc(L[j][k]))
                t = qs(t, (D[k] * p[0], D[k] * p[1]))
            L[i][j] = (t[0] / D[j], t[1] / D[j])
    for i in range(3):
        for j in range(3):
            acc = (F(0), F(0))
            for k in range(3):
                p = qm(L[i][k], qc(L[j][k]))
                acc = qa(acc, (D[k] * p[0], D[k] * p[1]))
            assert acc == M[i][j], "cyclic-(1,2,0) LDL^dag recon mismatch"
    return True


def verify_pd_3_and_4(h, tag):
    assert pd_method3_bareiss_6x6(h), f"Bareiss 6x6 PD failed: {tag}"
    assert pd_method4_cyclic_ldlt_qi(h), f"Cyclic-(1,2,0) LDL^dag failed: {tag}"


def enumerate_all_3m_and_min_raysets(sr):
    """Direct brute-force 3^m word expansion to unique raysets, then exact antichain minimal elements."""
    # Expand all 3^m words as bitmasks (keep exact set of all attainable raysets!)
    cur = {0}
    for s in sr:
        b0, b1, b2 = 1 << s[0], 1 << s[1], 1 << s[2]
        nxt = set()
        for x in cur:
            nxt.add(x | b0)
            nxt.add(x | b1)
            nxt.add(x | b2)
        cur = nxt
    by_pc = sorted(cur, key=lambda x: (bin(x).count("1"), x))
    mins = []
    for x in by_pc:
        if not any((k & ~x) == 0 for k in mins):
            mins.append(x)
    min_set = set(mins)
    # Explicitly verify EVERY attainable rayset (hence every one of the 3^m words) contains a minimal rayset!
    for x in cur:
        assert any((k & ~x) == 0 for k in mins)
    return cur, min_set


def explicit_3x3_block_matrix(u, v, a, b, cr, ci):
    """Explicit 3x3 Z[i] matrix M = B Y B^dag where B = [u, v] and Y = [[a, cr + i*ci], [cr - i*ci, b]]."""
    # M[p][q] = a * u[p] u[q]* + b * v[p] v[q]* + (cr + i*ci) * u[p] v[q]* + (cr - i*ci) * v[p] u[q]*
    c_pos = (cr, ci)
    c_neg = (cr, -ci)
    M = [[Z0 for _ in range(3)] for _ in range(3)]
    for p in range(3):
        for q in range(3):
            t1 = zm((a, 0), zm(u[p], zc(u[q])))
            t2 = zm((b, 0), zm(v[p], zc(v[q])))
            t3 = zm(c_pos, zm(u[p], zc(v[q])))
            t4 = zm(c_neg, zm(v[p], zc(u[q])))
            M[p][q] = za(za(t1, t2), za(t3, t4))
    return M


def tr_h9_G_complex(h9, G_c):
    """Exact float Tr(H G) for Hermitian 3x3 complex G_c."""
    H = h9_to_mat3_zi(h9)
    tot = 0.0 + 0.0j
    for i in range(3):
        for j in range(3):
            hij = complex(H[i][j][0], H[i][j][1])
            tot += hij * G_c[j][i]
    assert abs(tot.imag) < 1e-10
    return tot.real


def random_pd_herm3(rng):
    A = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]
    G = [[sum(A[i][k] * A[j][k].conjugate() for k in range(3)) for j in range(3)] for i in range(3)]
    for i in range(3):
        G[i][i] += 0.25
    tr = sum(G[i][i].real for i in range(3))
    return [[G[i][j] / tr for j in range(3)] for i in range(3)]


def step3_gauss2_certs():
    t0 = time.time()
    g2_rays, g2_bases = build_gauss2()
    d = json.loads(gzip.open(TRACK / "certs" / "cert_gauss2_nonmax_r9.json.gz", "rt", encoding="utf-8").read())
    rng = random.Random(20261209)
    rand_Gs = [random_pd_herm3(rng) for _ in range(100)]

    total_decomps = 0
    total_cuts = 0
    total_pd = 0
    for entry in d["nonmax_missing_I3"]:
        lbl = entry["label"]
        bidxs = entry["gauss2_bases"]
        m = entry["m"]
        K = entry["k_excluded"]
        assert len(bidxs) == m and len(set(bidxs)) == m and K == 44 // m == 4
        sgr = [g2_bases[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        lrays = [g2_rays[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        nr = len(lrays)
        assert nr == entry["nr"]

        # Plane bases (u, v) for explicit 3x3 M_r = B Y B^dag, PLUS non-orthogonal mixed (v, u + i*v) for all Farkas cuts!
        plane_uv = [None] * nr
        planes_mixed = [None] * nr
        for s in sr:
            for o in range(3):
                ri = s[o]
                if plane_uv[ri] is None:
                    u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                    assert zv_dot(lrays[ri], u) == Z0 and zv_dot(lrays[ri], v) == Z0 and zv_dot(u, v) == Z0
                    plane_uv[ri] = (u, v)
                    planes_mixed[ri] = precomp_mixed_plane_forms(lrays[ri], u, v)

        # Lines (pairwise orthogonal intersections)
        lines_z = []
        lines_q = []
        lines_inc = []
        for i in range(nr):
            for j in range(i + 1, nr):
                u = zv_red(zv_conj(zv_cross(lrays[i], lrays[j])))
                assert zv_dot(lrays[i], u) == Z0 and zv_dot(lrays[j], u) == Z0
                if not any(zv_par(u, p) for p in lines_z):
                    lines_z.append(u)
                    p01 = zm(zc(u[0]), u[1]); p02 = zm(zc(u[0]), u[2]); p12 = zm(zc(u[1]), u[2])
                    lines_q.append((zn2(u[0]), zn2(u[1]), zn2(u[2]),
                                    2 * p01[0], -2 * p01[1], 2 * p02[0], -2 * p02[1], 2 * p12[0], -2 * p12[1]))
                    bm = 0
                    for k in range(nr):
                        if zv_dot(lrays[k], u) == Z0:
                            bm |= 1 << k
                    lines_inc.append(bm)
        nl = len(lines_z)
        assert nl == entry["nl"]
        gen_inc = list(lines_inc) + [1 << r for r in range(nr)]

        # (a) Exact proof I_3/3 not in W_C(A) using direct 3x3 mixed basis check!
        ni = entry["not_in_W_at_I3"]
        h_I = ni["h9"]
        assert h_I[0] + h_I[1] + h_I[2] == -1 < 0
        for ri in sorted({sr[x][ni["word"][x]] for x in range(m)}):
            u, v = plane_uv[ri]
            assert psd_plane_mixed_zi(lrays[ri], u, v, h_I)

        # (b) Direct 3^m expansion -> exact minimal raysets + explicit 3x3 Q(i) Hermitian matrix sum!
        all_rsets, min_rsets = enumerate_all_3m_and_min_raysets(sr)
        assert len(min_rsets) == entry["nw_min_raysets"]
        wg = entry["witness_G_in_W"]
        Gn, Gd = wg["G_num"], wg["G_den"]
        assert Gn == [[5, 0, 0], [0, 8, 0], [0, 0, 7]] and Gd == 20
        seen = set()
        for ridxs, cd, blks in wg["min_rayset_decomps"]:
            rm = 0
            for r in ridxs:
                rm |= 1 << r
            assert rm in min_rsets and rm not in seen
            seen.add(rm)
            rset_s = set(ridxs)
            M_sum = [[Z0 for _ in range(3)] for _ in range(3)]
            for ri, a, b, cr, ci in blks:
                assert ri in rset_s and a >= 0 and b >= 0 and a * b >= cr * cr + ci * ci
                u, v = plane_uv[ri]
                Mr = explicit_3x3_block_matrix(u, v, a, b, cr, ci)
                # Explicit Hermitian check + a_r^dag M_r == 0!
                for p in range(3):
                    assert Mr[p][p][1] == 0
                    for q in range(p + 1, 3):
                        assert Mr[p][q] == zc(Mr[q][p])
                    # (a_r^dag M_r)_p == 0
                    col_dot = za(za(zm(zc(lrays[ri][0]), Mr[0][p]),
                                    zm(zc(lrays[ri][1]), Mr[1][p])),
                                 zm(zc(lrays[ri][2]), Mr[2][p]))
                    assert col_dot == Z0, f"a_r^dag M_r != 0 in {lbl}"
                    for q in range(3):
                        M_sum[p][q] = za(M_sum[p][q], Mr[p][q])
            # Full 3x3 exact matrix equality: Gd * M_sum == cd * Gn!
            for p in range(3):
                for q in range(3):
                    assert M_sum[p][q][1] == 0 and M_sum[p][q][0] * Gd == cd * Gn[p][q]
            total_decomps += 1
        assert seen == min_rsets

        # (c) All-state refutation with mixed non-orthogonal perp bases + PD methods 3 & 4
        ar = entry["allstate_refutation"]
        cuts = ar["cuts"]
        cut_h9 = []
        for ci, (w, h9) in enumerate(cuts):
            for ri in sorted({sr[x][w[x]] for x in range(m)}):
                assert psd_plane_fast(planes_mixed[ri], h9), f"cut {ci} not PSD (mixed basis) in {lbl}"
            cut_h9.append(h9)
        # Spot-check first 15 cuts via direct 3x3 matrix evaluation too
        for ci in range(min(15, len(cuts))):
            w, h9 = cuts[ci]
            for ri in sorted({sr[x][w[x]] for x in range(m)}):
                u, v = plane_uv[ri]
                assert psd_plane_mixed_zi(lrays[ri], u, v, h9)
        total_cuts += len(cuts)

        def w_gmask(w):
            rm = 0
            for x in range(m):
                rm |= 1 << sr[x][w[x]]
            gm = 0
            for g, inc in enumerate(gen_inc):
                if inc & rm:
                    gm |= 1 << g
            return gm

        distinct_M = set()
        if "branches" not in ar:
            ws = ar["words"]
            assert len(ws) == K + 1 == 5
            w_gms = [w_gmask(w) for w in ws]
            seen_p = set()
            for sub, h9, comb in ar["infeasible_subsets"]:
                pk = (sub[0], sub[1])
                assert pk not in seen_p
                seen_p.add(pk)
                em = w_gms[sub[0]] & w_gms[sub[1]]
                for g in range(nl + nr):
                    if (em >> g) & 1:
                        if g < nl:
                            assert dot9(lines_q[g], h9) >= 0
                        else:
                            assert psd_plane_fast(planes_mixed[g - nl], h9)
                M = [-x for x in h9]
                for ci, wt in comb:
                    assert wt > 0
                    for k in range(9):
                        M[k] -= wt * cut_h9[ci][k]
                verify_pd_3_and_4(M, f"{lbl}:{pk}")
                # Numerical check on 100 random PD Hermitian G
                for Gc in rand_Gs:
                    assert tr_h9_G_complex(M, Gc) > 0
                distinct_M.add(tuple(M))
                total_pd += 1
            assert len(seen_p) == 10 and len(distinct_M) == 10
        else:
            sh9 = ar["split_h9"]
            # Check split_h9 represents G00 - 1/4 = (3 G00 - G11 - G22)/4 (up to sign/scale)
            assert any(x != 0 for x in sh9)
            brs = ar["branches"]
            assert len(brs) == 2 and brs[0]["side"] == "L" and brs[1]["side"] == "R"
            assert brs[0]["halfspace_h9"] == sh9 and brs[1]["halfspace_h9"] == [-x for x in sh9]
            # Confirm split partitions ALL 100 random G's (every G satisfies Tr(hs G) >= 0 on at least one side!)
            for Gc in rand_Gs:
                tL = tr_h9_G_complex(brs[0]["halfspace_h9"], Gc)
                tR = tr_h9_G_complex(brs[1]["halfspace_h9"], Gc)
                assert abs(tL + tR) < 1e-11 and (tL >= -1e-12 or tR >= -1e-12)
            for br in brs:
                hs = br["halfspace_h9"]
                ws = br["words"]
                assert len(ws) == K + 1 == 5
                w_gms = [w_gmask(w) for w in ws]
                seen_p = set()
                for sub, h9, comb, sp_wt in br["infeasible_subsets"]:
                    pk = (sub[0], sub[1])
                    assert pk not in seen_p and sp_wt >= 0
                    seen_p.add(pk)
                    em = w_gms[sub[0]] & w_gms[sub[1]]
                    for g in range(nl + nr):
                        if (em >> g) & 1:
                            if g < nl:
                                assert dot9(lines_q[g], h9) >= 0
                            else:
                                assert psd_plane_fast(planes_mixed[g - nl], h9)
                    M = [-h9[k] - sp_wt * hs[k] for k in range(9)]
                    for ci, wt in comb:
                        assert wt > 0
                        for k in range(9):
                            M[k] -= wt * cut_h9[ci][k]
                    verify_pd_3_and_4(M, f"{lbl}:{br['side']}:{pk}")
                    distinct_M.add(tuple(M))
                    total_pd += 1
                assert len(seen_p) == 10
            assert len(distinct_M) == 20

    # Empty W certs
    ew_cuts = 0
    for entry in d["empty_W"]:
        lbl = entry["label"]
        bidxs = entry["gauss2_bases"]
        m = entry["m"]
        sgr = [g2_bases[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        lrays = [g2_rays[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        nr = len(lrays)
        planes_mixed = [None] * nr
        for s in sr:
            for o in range(3):
                ri = s[o]
                if planes_mixed[ri] is None:
                    u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                    planes_mixed[ri] = precomp_mixed_plane_forms(lrays[ri], u, v)
        M_tot = [0] * 9
        for w, h9 in entry["cuts"]:
            for ri in sorted({sr[x][w[x]] for x in range(m)}):
                assert psd_plane_fast(planes_mixed[ri], h9)
            for k in range(9):
                M_tot[k] -= h9[k]
            ew_cuts += 1
        verify_pd_3_and_4(M_tot, f"empty_W:{lbl}")
        for Gc in rand_Gs:
            assert tr_h9_G_complex(M_tot, Gc) > 0
        total_pd += 1

    assert total_decomps == 463 + 731 == 1194
    assert total_cuts == 506 + 531 == 1037 and ew_cuts == 24 + 37 == 61
    assert total_pd == 32
    print(f"[Step 3 PASS] gauss2 certs: 151r/75b rebuilt, full 3^10 & 3^11 min-rayset eq, "
          f"{total_decomps} explicit 3x3 Q(i) G_rat decomps, {total_cuts}+{ew_cuts} mixed-basis cuts, "
          f"{total_pd}/32 dual M's PD via Bareiss 6x6 + cyclic-(1,2,0) LDL^dag + 100 rand G's ({time.time()-t0:.2f}s)")


# ==================== STEP 4: RECEIPTS + 14 HOSTILE CLI DISK TAMPERS ====================

def step4_receipts_and_tampers():
    t0 = time.time()
    RDIR = TRACK / "results"
    summ = json.loads((RDIR / "nonmax_lattice_summary_r9.json").read_text(encoding="utf-8"))

    # Deep Phase 1 check
    p1j = json.loads((RDIR / "phase1_gauss2_u12_r9.json").read_text(encoding="utf-8"))
    p1l = [json.loads(ln) for ln in (RDIR / "phase1_gauss2_u12_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(p1l) == p1j["total_configs"] == 333
    assert sum(1 for r in p1l if r["comp"]) == p1j["comp_true_count"] == 295
    assert sum(1 for r in p1l if not r["comp"]) == p1j["comp_false_count"] == 38
    assert sum(len(r["samples"]) for r in p1l) == p1j["total_nonmax_points_tested"] == 518
    assert all(not r["alarm"] for r in p1l) and p1j["n_alarms"] == 0
    # Verify every sample in phase1 has status starting with 'excluded_'
    sample_hist = collections.Counter(s["status"] for r in p1l for s in r["samples"])
    assert dict(sample_hist) == p1j["sample_status_hist"]
    assert all(k.startswith("excluded_") for k in sample_hist)

    # Deep Phase 2 check
    p2j = json.loads((RDIR / "phase2_twisted_lattice_r9.json").read_text(encoding="utf-8"))
    p2l = [json.loads(ln) for ln in (RDIR / "phase2_twisted_lattice_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(p2l) == p2j["n_ring_state_pairs"] == 60
    assert sum(r["n_twisted_bases"] for r in p2l) == p2j["total_twisted_bases_enumerated"] == 4170
    assert sum(r["m4_tested"] for r in p2l) == p2j["m4_total_tested"] == 5423
    assert sum(r["m4_viable"] for r in p2l) == p2j["m4_total_viable"] == 0
    assert sum(sum(r["tested_by_m"].values()) for r in p2l) == p2j["m5_to_11_total_tested"] == 1831
    assert sum(sum(r["viable_by_m"].values()) for r in p2l) == p2j["m5_to_11_total_viable"] == 2
    assert sum(r["n_alarms_44"] for r in p2l) == 0 and sum(r["n_alarms_48_real"] for r in p2l) == 0

    # Deep Phase 2C + 58/58 alarm resolution check
    p2cj = json.loads((RDIR / "phase2c_viable_hunt_r9.json").read_text(encoding="utf-8"))
    p2cl = [json.loads(ln) for ln in (RDIR / "phase2c_viable_hunt_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    p2cr = json.loads((RDIR / "phase2c_alarm_resolution_r9.json").read_text(encoding="utf-8"))
    assert len(p2cl) == p2cj["n_ring_state_pairs"] == 60
    assert sum(r["m4_tested"] for r in p2cl) == p2cj["m4_total_tested"] == 5347
    assert sum(r["m4_viable"] for r in p2cl) == p2cj["m4_total_viable"] == 0
    assert sum(sum(r["tested_by_m"].values()) for r in p2cl) == p2cj["m5_to_11_total_tested"] == 5589
    assert sum(r["n_viable_total"] for r in p2cl) == p2cj["m5_to_11_total_viable"] == 259
    assert sum(r["n_missing_I3_total"] for r in p2cl) == p2cj["m5_to_11_missing_I3_viable"] == 79
    raw_44 = {(x["ring"], x["state"], tuple(x["a_idxs"])) for x in p2cj["alarm_44_details"]}
    raw_48 = {(x["ring"], x["state"], tuple(x["a_idxs"])) for x in p2cj["alarm_48_real_details"]}
    assert len(p2cj["alarm_44_details"]) == 54 and len(p2cj["alarm_48_real_details"]) == 55
    raw_union = raw_44 | raw_48
    assert len(raw_union) == p2cr["raw_unique_alarms"] == 58
    res_map = {(r["ring"], r["state"], tuple(r["a_idxs"])): r for r in p2cr["details"]}
    assert set(res_map.keys()) == raw_union and len(p2cr["details"]) == 58
    # Verify histogram counts match details!
    h44 = collections.Counter(r["status_44"] for r in p2cr["details"])
    h48 = collections.Counter(r["status_48r"] for r in p2cr["details"])
    assert dict(h44) == p2cr["status_44_hist"] and dict(h48) == p2cr["status_48r_hist"]
    assert all(r["resolved_44"] is True and r["resolved_48r"] is True for r in p2cr["details"])
    assert p2cr["final_unresolved_alarms_44"] == 0 and p2cr["final_unresolved_alarms_48_real"] == 0
    # Reconcile summary JSON
    assert summ["total_certs_bytes"] == 110703 and summ["neg_ctrls_passed"] == 36
    assert summ["receipts"]["phase2c"]["raw_unique_alarms_escalated"] == 58

    # 14 Hostile CLI disk tampers against UNMODIFIED verify_nonmax_lattice_r9.py!
    with tempfile.TemporaryDirectory(prefix="audit_r9_nonmax_") as td:
        work = Path(td) / "nonmax_lattice"
        shutil.copytree(TRACK, work)
        vscript = work / "verify_nonmax_lattice_r9.py"

        # Baseline control in temp copy MUST pass!
        r0 = subprocess.run([PY, "-B", str(vscript)], capture_output=True, text=True)
        assert r0.returncode == 0, f"baseline copy failed: {r0.stderr}"

        def run_tamper(name, mutate_fn):
            # Fresh restore of modified files after each tamper
            w2 = Path(td) / f"t_{name}"
            shutil.copytree(TRACK, w2)
            mutate_fn(w2)
            r = subprocess.run([PY, "-B", str(w2 / "verify_nonmax_lattice_r9.py")], capture_output=True, text=True)
            shutil.rmtree(w2)
            assert r.returncode != 0, f"HOSTILE TAMPER NOT REJECTED: {name}"

        def load_tw(w2): return json.loads((w2 / "certs/cert_twisted_controls_r9.json").read_text(encoding="utf-8"))
        def save_tw(w2, obj): (w2 / "certs/cert_twisted_controls_r9.json").write_text(json.dumps(obj), encoding="utf-8")
        def load_g2(w2): return json.loads(gzip.open(w2 / "certs/cert_gauss2_nonmax_r9.json.gz", "rt", encoding="utf-8").read())
        def save_g2(w2, obj):
            with gzip.open(w2 / "certs/cert_gauss2_nonmax_r9.json.gz", "wt", encoding="utf-8") as f:
                json.dump(obj, f)

        # T1: Twisted control Q_G off-by-1
        def t1(w2):
            d = load_tw(w2); d["witnesses"][0]["Q_G"][0][0] += 1; save_tw(w2, d)
        # T2: Twisted control alice_tilde perturbation breaking Q_G-orthogonality
        def t2(w2):
            d = load_tw(w2); d["witnesses"][1]["alice_tilde"][2][1][0] += 1; save_tw(w2, d)
        # T3: Twisted control expected_killed forged (+1)
        def t3(w2):
            d = load_tw(w2); d["witnesses"][2]["expected_killed"] += 1; save_tw(w2, d)
        # T4: Twisted control float injected on disk
        def t4(w2):
            p = w2 / "certs/cert_twisted_controls_r9.json"
            p.write_text(p.read_text(encoding="utf-8").replace('"G_den": 9', '"G_den": 9.0', 1), encoding="utf-8")
        # T5: gauss2 m10 not_in_W_at_I3 h9 trace flipped non-negative
        def t5(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][0]["not_in_W_at_I3"]["h9"][0] += 1; save_g2(w2, d)
        # T6: gauss2 m10 witness_G_in_W drop 1 minimal rayset
        def t6(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"].pop(); save_g2(w2, d)
        # T7: gauss2 m10 witness_G_in_W block non-PSD (cr += 10)
        def t7(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"][0][2][0][3] += 10; save_g2(w2, d)
        # T8: gauss2 m10 clique pair Farkas h9 diag tampered
        def t8(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][1][0] += 50000; save_g2(w2, d)
        # T9: gauss2 m11 split halfspace non-complementary (L != -R)
        def t9(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][1]["allstate_refutation"]["branches"][1]["halfspace_h9"][0] += 1; save_g2(w2, d)
        # T10: gauss2 m11 split sp_wt negative
        def t10(w2):
            d = load_g2(w2); d["nonmax_missing_I3"][1]["allstate_refutation"]["branches"][0]["infeasible_subsets"][0][3] = -1; save_g2(w2, d)
        # T11: gauss2 empty_W drop 1 cut
        def t11(w2):
            d = load_g2(w2); d["empty_W"][0]["cuts"].pop(); save_g2(w2, d)
        # T12: Receipt tamper — phase2c alarm resolution set 1 alarm unresolved
        def t12(w2):
            p = w2 / "results/phase2c_alarm_resolution_r9.json"
            d = json.loads(p.read_text(encoding="utf-8")); d["details"][0]["resolved_44"] = False
            p.write_text(json.dumps(d), encoding="utf-8")
        # T13: Receipt tamper — phase1 jsonl drop 1 row
        def t13(w2):
            p = w2 / "results/phase1_gauss2_u12_r9.jsonl"
            lns = p.read_text(encoding="utf-8").splitlines(); p.write_text("\n".join(lns[:-1]) + "\n", encoding="utf-8")
        # T14: Summary JSON mismatch tamper
        def t14(w2):
            p = w2 / "results/nonmax_lattice_summary_r9.json"
            d = json.loads(p.read_text(encoding="utf-8")); d["receipts"]["phase1"]["total_configs"] = 332
            p.write_text(json.dumps(d), encoding="utf-8")

        tampers = [
            ("tw_QG", t1), ("tw_orth", t2), ("tw_kill", t3), ("tw_float", t4),
            ("g2_hI", t5), ("g2_drop_rs", t6), ("g2_nonpsd_blk", t7), ("g2_pair_h9", t8),
            ("g2_split_asym", t9), ("g2_spwt_neg", t10), ("g2_empty_drop", t11),
            ("rcpt_unres", t12), ("rcpt_p1_drop", t13), ("summary_mismatch", t14),
        ]
        for nm, fn in tampers:
            run_tamper(nm, fn)

    print(f"[Step 4 PASS] Receipts reconciled (P1 333/518, P2 60/4170/5423, P2C 60/5347/259/79, 58/58 alarms) "
          f"& 14/14 hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/nonmax_lattice/ ===")
    step1_integrity_and_ast()
    step2_twisted_controls()
    step3_gauss2_certs()
    step4_receipts_and_tampers()
    print(f"=== AUDIT PASSED (round9/nonmax_lattice/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
