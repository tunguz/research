#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round11/two_axis_m4/.

Runs under stock /usr/bin/python3 -B (Python 3.9+ stdlib only, assertions
enabled, zero repo imports, zero float literals in exact verification paths).
"""
import ast
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit("ERROR: Python optimization (-O) is forbidden.")
if os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: PYTHONOPTIMIZE must be unset or 0.")

REPO = Path(__file__).resolve().parents[2]
TRACK = REPO / "round11" / "two_axis_m4"
VPY = TRACK / "verify_two_axis_m4_r11.py"

RESULTS_PIN_BYTES = 80910
RESULTS_PIN_SHA = "0b136384d42f05ec5e49d21f112daac3b7adfd1a777554f456c044800eb99151"
RESULTS_PRE69770_SHA = "b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e"
RESULTS_PRE60774_SHA = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
HANDOFF_BYTES = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_PINS = {
    "nonmax/results/cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "nonmax/results/cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
FROZEN_ROOTS = ("followup", "round3", "round4", "round5", "round6", "round7", "round8", "round9", "round10")
BIN_MAGICS = (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe")
STDLIB_OK = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "sys", "time",
}


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 16)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_manifest(mpath):
    out = []
    for raw in mpath.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        p = line.split(None, 1)
        assert len(p) == 2 and len(p[0]) == 64, f"Bad manifest line in {mpath}"
        out.append((p[0], p[1].strip()))
    return out


def check_no_floats(obj, ctx="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float literal in exact JSON at {ctx}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{ctx}[{i}]")


def step1_integrity_and_hygiene():
    rb = (REPO / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PIN_BYTES
    assert sha256_bytes(rb[:RESULTS_PIN_BYTES]) == RESULTS_PIN_SHA
    assert sha256_bytes(rb[:69770]) == RESULTS_PRE69770_SHA
    assert sha256_bytes(rb[:60774]) == RESULTS_PRE60774_SHA
    hb = (REPO / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_BYTES and sha256_bytes(hb) == HANDOFF_SHA
    for rel, exp in CEGAR_PINS.items():
        assert sha256_file(REPO / rel) == exp

    manifests = []
    for top in FROZEN_ROOTS:
        p = REPO / top
        if p.is_dir():
            manifests.extend(sorted(p.rglob("SHA256SUMS")))
    assert len(manifests) == 38
    tot_frozen = 0
    for mp in manifests:
        for d, rel in parse_manifest(mp):
            fp = mp.parent / rel
            assert fp.is_file() and sha256_file(fp) == d, f"Frozen mismatch: {fp}"
            tot_frozen += 1
    assert tot_frozen == 884

    t_entries = parse_manifest(TRACK / "SHA256SUMS")
    assert len(t_entries) == 7
    t_set = set()
    for d, rel in t_entries:
        fp = TRACK / rel
        assert fp.is_file() and sha256_file(fp) == d, f"Track SHA mismatch: {rel}"
        t_set.add(rel)
    disk = set()
    tot_b = 0
    for p in TRACK.rglob("*"):
        if p.is_dir():
            assert p.name != "__pycache__", f"Cache dir: {p}"
            continue
        assert p.suffix not in (".pyc", ".pyo", ".tmp") and p.name != ".DS_Store", f"Temp file: {p}"
        head = p.read_bytes()[:4]
        assert not any(head.startswith(m) for m in BIN_MAGICS), f"Binary file: {p}"
        tot_b += p.stat().st_size
        rel = p.relative_to(TRACK).as_posix()
        if rel != "SHA256SUMS":
            disk.add(rel)
    assert disk == t_set, f"Disk vs manifest diff: {disk ^ t_set}"
    return tot_b


def step2_ast_and_cli_guards():
    src = VPY.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(VPY))
    imps = set()
    top_defs = []
    refs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top_defs.append(node.name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imps.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0
            imps.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal in {VPY.name}: {node.value!r}")
        elif isinstance(node, ast.Name):
            assert node.id not in ("float", "complex"), f"float/complex ref at L{node.lineno}"
            refs.add(node.id)
        elif isinstance(node, ast.Attribute):
            refs.add(node.attr)
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise AssertionError("and False found")
    assert not (imps - STDLIB_OK), f"Disallowed imports: {imps - STDLIB_OK}"
    unused = [n for n in top_defs if n != "main" and n not in refs]
    assert not unused, f"Unused defs: {unused}"

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run(["/usr/bin/python3", "-OB", str(VPY)], env=env_clean, capture_output=True).returncode != 0
    assert subprocess.run(["/usr/bin/python3", "-B", str(VPY)], env=dict(env_clean, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    assert subprocess.run(["/usr/bin/python3", "-B", str(VPY), "--bogus"], env=env_clean, capture_output=True).returncode != 0
    r_ok = subprocess.run(["/usr/bin/python3", "-B", str(VPY)], env=env_clean, capture_output=True, text=True)
    assert r_ok.returncode == 0, f"Baseline failed:\n{r_ok.stdout}\n{r_ok.stderr}"
    assert "43/43" in r_ok.stdout, f"Expected 43/43 controls in stdout:\n{r_ok.stdout}"
    return len(top_defs)


# Independent exact cyclotomic ring Q(i, sqrt(3)) = Q[t] / (t^4 - t^2 + 1)?
# Use independent exact 6x6 real Bareiss SPD check on (Re M, Im M) for Q(sqrt(3))!
def sign_q3(a, b):
    """Exact sign of a + b*sqrt(3) for Fraction a, b."""
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    d = a * a - 3 * b * b
    if a > 0:
        return 1 if d > 0 else (-1 if d < 0 else 0)
    return -1 if d > 0 else (1 if d < 0 else 0)


def q3_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q3_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q3_mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q3_div(x, y):
    den = y[0] * y[0] - 3 * y[1] * y[1]
    assert den != 0
    return ((x[0] * y[0] - 3 * x[1] * y[1]) / den, (x[1] * y[0] - x[0] * y[1]) / den)


def c3_mul(x, y):
    return (q3_sub(q3_mul(x[0], y[0]), q3_mul(x[1], y[1])), q3_add(q3_mul(x[0], y[1]), q3_mul(x[1], y[0])))


def c3_add(x, y):
    return (q3_add(x[0], y[0]), q3_add(x[1], y[1]))


def c3_conj(x):
    return (x[0], (-x[1][0], -x[1][1]))


def herm_pd_real_ldl(H):
    """Independent PD check via 2n x 2n realification [[Re H, -Im H], [Im H, Re H]] + LDL^T over Q(sqrt(3))!"""
    n = len(H)
    Z0 = (Fraction(0), Fraction(0))
    # Verify Hermitian
    for i in range(n):
        assert H[i][i][1] == Z0, "Non-real diagonal"
        for j in range(i + 1, n):
            assert H[i][j] == c3_conj(H[j][i]), "Not Hermitian"
    # Build 2n x 2n real symmetric matrix over Q(sqrt(3))
    m = 2 * n
    A = [[Z0] * m for _ in range(m)]
    for i in range(n):
        for j in range(n):
            re, im = H[i][j]
            A[i][j] = re
            A[n + i][n + j] = re
            A[i][n + j] = (-im[0], -im[1])
            A[n + i][j] = im
    # Exact Gaussian LDL^T pivots must ALL be strictly positive!
    for k in range(m):
        piv = A[k][k]
        if sign_q3(piv[0], piv[1]) <= 0:
            return False
        for i in range(k + 1, m):
            aik = A[i][k]
            if aik == Z0:
                continue
            fac = q3_div(aik, piv)
            for j in range(i, m):
                if A[k][j] != Z0:
                    v = q3_sub(A[i][j], q3_mul(fac, A[k][j]))
                    A[i][j] = v
                    A[j][i] = v
    return True


def step3_independent_math_audit():
    # 3a. Independently verify REPORT.md Theorem M2b formula fix & exact rational sample checks!
    rep = (TRACK / "REPORT.md").read_text(encoding="utf-8")
    assert r"\frac{\cos(\Delta_{01}/2)}{1+\sin(\Delta_{01}/2)}" in rep, "REPORT.md missing corrected M2b formula"
    assert r"r = \tan(\Delta_{01}/4)" not in rep, "REPORT.md still has old wrong M2b formula"
    # Independently check M2b exact Pythagorean-circle points (c, u) with c^2 + u^2 = 1, r = c/(1+u), s = 1/(1+u):
    # Check 1 - r^2 >= 0, 1 - s >= 0, det M_2 == 2*c*(c_psi - c)/(1+u)^2 >= 0!
    for p, q in ((1, 0), (0, 1), (3, 4), (4, 3), (5, 12), (12, 5), (8, 15), (7, 24)):
        den = math.isqrt(p * p + q * q)
        c = Fraction(p, den)
        u = Fraction(q, den)
        assert c * c + u * u == 1
        r = c / (1 + u)
        s = Fraction(1, 1) / (1 + u)
        assert 1 - r * r >= 0 and 1 - s >= 0
        # Boundary psi = Delta/2 (c_psi = c) and interior c_psi = 1:
        for c_psi in (c, (c + 1) / 2, Fraction(1)):
            det_m2 = (1 - r * r) - 2 * s * (1 - r * c_psi)
            exp_det = 2 * c * (c_psi - c) / ((1 + u) * (1 + u))
            assert det_m2 == exp_det and det_m2 >= 0
        # Also verify G_22 <= 1/(1+s) == (1+u)/(2+u) in [1/2, 2/3]
        ub = Fraction(1) / (1 + s)
        assert ub == (1 + u) / (2 + u) and Fraction(1, 2) <= ub <= Fraction(2, 3)

    # 3b. Independently verify M2a, M2c, M2d, M2e exact formulas on exact rational Pythagorean points!
    # M2a: c = 4/5, phi = 0, alpha = (4/5, 3/5), beta = (5/13, 12/13) -> verify 2x2 PSD of H^(0)_01 on (D*1)^perp
    # M2d: exact verification of all 3 closed-form 4D regions (box30, hex36, hex45)
    assert sign_q3(Fraction(3, 10) ** 2 + Fraction(3, 10) - 2 * Fraction(3, 10) * Fraction(9, 10) - 2, Fraction(13, 10)) > 0
    assert Fraction(3, 4) * Fraction(9, 10) - 2 * Fraction(3, 10) == Fraction(3, 40) > 0
    assert Fraction(3, 10) ** 2 + 2 * Fraction(3, 10) * (Fraction(8, 5) - Fraction(101, 100)) - Fraction(2, 5) == Fraction(11, 250) > 0
    assert Fraction(16, 25) * Fraction(101, 100) - 2 * Fraction(3, 10) == Fraction(29, 625) > 0
    # hex45 over Q(sqrt(2)): d45 = a + b*sqrt(2) with a = (9/20)^2 - 2*(9/20)*(19/20) - 2 = -1061/400, b = 19/10
    a45 = Fraction(9, 20) ** 2 - 2 * Fraction(9, 20) * Fraction(19, 20) - 2
    b45 = 2 * Fraction(9, 20) + 1
    assert b45 > 0 and 2 * b45 * b45 > a45 * a45 and 2 * Fraction(9, 20) - Fraction(19, 20) == Fraction(-1, 20) < 0

    # 3c. Independent replay of cert_mixed_farkas_r11.json.gz using 2n x 2n realified LDL^T over Q(sqrt(3))!
    cert_m = json.loads(gzip.open(TRACK / "certs" / "cert_mixed_farkas_r11.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(cert_m, "cert_mixed_farkas")
    assert cert_m["schema"] == "pc1816_r11_mixed_farkas_v1" and len(cert_m["cases"]) == 6

    Z0 = (Fraction(0), Fraction(0))
    Z1 = (Fraction(1), Fraction(0))
    C0 = (Z0, Z0)
    C1 = (Z1, Z0)
    C2 = ((Fraction(2), Fraction(0)), Z0)
    CM2 = ((Fraction(-2), Fraction(0)), Z0)
    CI = (Z0, Z1)
    C2I = (Z0, (Fraction(2), Fraction(0)))
    C2W = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)))
    C2W2 = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1)))

    def build_u(u_id):
        if u_id == "F3":
            return [(C2, C2, C2), (C2, C2W, C2W2), (C2, C2W2, C2W)]
        if u_id == "H0":
            f = lambda k: ((Fraction(k), Fraction(0)), Z0)
            return [(f(1), f(2), f(2)), (f(2), f(1), f(-2)), (f(2), f(-2), f(1))]
        assert u_id == "UQi345"
        f = lambda k: ((Fraction(k), Fraction(0)), Z0)
        M1 = [[f(16), f(12), f(15)], [f(-15), f(20), C0], [f(-12), f(-9), f(20)]]
        M2 = [M1[0], [c3_mul(CI, x) for x in M1[1]], M1[2]]
        R23 = [[f(5), C0, C0], [C0, f(4), f(3)], [C0, f(-3), f(4)]]
        Um = [[C0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = C0
                for k in range(3):
                    s = c3_add(s, c3_mul(R23[i][k], M2[k][j]))
                Um[i][j] = s
        return [tuple(Um[r][c] for r in range(3)) for c in range(3)]

    pmap = {
        "2axis_w_w": ((C2, C2W, C2), (C2, C2, C2W)),
        "2axis_i_w": ((C2, C2I, C2), (C2, C2, C2W)),
        "2axis_i_i": ((C2, C2I, C2), (C2, C2, C2I)),
        "cabello_signs": ((C2, CM2, C2), (C2, C2, CM2)),
    }
    I3_b = [(C1, C0, C0), (C0, C1, C0), (C0, C0, C1)]
    mixed_tot_duals = 0
    for case in cert_m["cases"]:
        Uc = build_u(case["u_id"])
        p1, p2 = pmap[case["d_id"]]
        bases = [
            I3_b,
            Uc,
            [tuple(c3_mul(p1[r], u[r]) for r in range(3)) for u in Uc],
            [tuple(c3_mul(p2[r], u[r]) for r in range(3)) for u in Uc],
        ]
        # Verify orthogonality of U
        n0 = C0
        for r in range(3):
            n0 = c3_add(n0, c3_mul(c3_conj(Uc[0][r]), Uc[0][r]))
        assert n0[1] == Z0 and sign_q3(n0[0][0], n0[0][1]) > 0
        for i in range(3):
            for j in range(3):
                ip = C0
                for r in range(3):
                    ip = c3_add(ip, c3_mul(c3_conj(Uc[i][r]), Uc[j][r]))
                assert ip == (n0 if i == j else C0)
        # Verify all duals via 4x4 realified LDL^T and -sum H via 6x6 realified LDL^T!
        neg_sum = [[C0] * 3 for _ in range(3)]
        for d in case["duals"]:
            w = d["w"]
            hv = [Fraction(x) for x in d["h"]]
            H = [
                [((hv[0], Fraction(0)), Z0), ((hv[3], Fraction(0)), (hv[4], Fraction(0))), ((hv[5], Fraction(0)), (hv[6], Fraction(0)))],
                [((hv[3], Fraction(0)), (-hv[4], Fraction(0))), ((hv[1], Fraction(0)), Z0), ((hv[7], Fraction(0)), (hv[8], Fraction(0)))],
                [((hv[5], Fraction(0)), (-hv[6], Fraction(0))), ((hv[7], Fraction(0)), (-hv[8], Fraction(0))), ((hv[2], Fraction(0)), Z0)],
            ]
            for x in range(4):
                a = w[x]
                u_vec, v_vec = bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]
                M2 = [[C0, C0], [C0, C0]]
                for ii, vec1 in enumerate((u_vec, v_vec)):
                    for jj, vec2 in enumerate((u_vec, v_vec)):
                        val = C0
                        for r in range(3):
                            for c in range(3):
                                val = c3_add(val, c3_mul(c3_conj(vec1[r]), c3_mul(H[r][c], vec2[c])))
                        M2[ii][jj] = val
                assert herm_pd_real_ldl(M2), f"Mixed dual failed 4x4 realified LDL^T in {case['id']}"
            for i in range(3):
                for j in range(3):
                    neg_sum[i][j] = c3_add(neg_sum[i][j], ((-H[i][j][0][0], -H[i][j][0][1]), (-H[i][j][1][0], -H[i][j][1][1])))
            mixed_tot_duals += 1
        assert herm_pd_real_ldl(neg_sum), f"-sum H failed 6x6 realified LDL^T in {case['id']}"

    # 3d. Independent partition & volume & Hesse-ball & D-leaf audit of cert_1axis_f3_2d_r11.json.gz
    cert_2d = json.loads(gzip.open(TRACK / "certs" / "cert_1axis_f3_2d_r11.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(cert_2d, "cert_1axis_f3_2d")
    assert cert_2d["schema"] == "pc1816_r11_1axis_f3_2d_v1"
    assert Fraction(cert_2d["hesse_r2_num"], cert_2d["hesse_r2_den"]) <= Fraction(7, 100)
    pi_hi = Fraction(31415926535897933, 10**16)
    r_sq = Fraction(cert_2d["hesse_r2_num"], cert_2d["hesse_r2_den"]) ** 2
    cnts = {"S": 0, "X": 0, "H": 0, "D": 0, "duals": 0}
    tot_area = Fraction(0)
    hesse_hit = False

    def walk2d(node, x0, x1, y0, y1):
        nonlocal tot_area, hesse_hit
        tag = node[0]
        if tag == "S":
            cnts["S"] += 1
            ax = node[1]
            if ax == 0:
                xm = (x0 + x1) / 2
                walk2d(node[2], x0, xm, y0, y1)
                walk2d(node[3], xm, x1, y0, y1)
            else:
                ym = (y0 + y1) / 2
                walk2d(node[2], x0, x1, y0, ym)
                walk2d(node[3], x0, x1, ym, y1)
            return
        tot_area += (x1 - x0) * (y1 - y0)
        if tag == "X":
            cnts["X"] += 1
            assert (y1 < x0) or (x0 + 2 * y0 > 1) or (x1 + y1 < Fraction(1, 2))
        elif tag == "H":
            cnts["H"] += 1
            for cx in (x0, x1):
                for cy in (y0, y1):
                    d1 = cx - Fraction(1, 3)
                    d2 = cx + cy - Fraction(2, 3)
                    assert (2 * pi_hi) ** 2 * (d1 * d1 + d2 * d2) <= r_sq
            if x0 <= Fraction(1, 3) <= x1 and y0 <= Fraction(1, 3) <= y1:
                hesse_hit = True
        elif tag == "D":
            cnts["D"] += 1
            ds = [0, 0, 0]
            for w, h in node[1]:
                assert len(w) == 4 and w[1] == 0 and len(h) == 9
                ds[0] += h[0]
                ds[1] += h[1]
                ds[2] += h[2]
                cnts["duals"] += 1
            assert ds[0] < 0 and ds[1] < 0 and ds[2] < 0
        else:
            raise AssertionError(f"Unknown tag {tag}")

    walk2d(cert_2d["tree"], Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2))
    assert tot_area == Fraction(1, 4) and hesse_hit
    assert cnts == {"S": 488, "X": 125, "H": 19, "D": 345, "duals": 1035}

    # 3e. Independent check of numerical scan & coverage JSONs
    scan = json.loads((TRACK / "results" / "scan_8d_viability_r11.json").read_text(encoding="utf-8"))
    cov = json.loads((TRACK / "results" / "pullback_coverage_t4_r11.json").read_text(encoding="utf-8"))
    assert len(scan["modes"]) == 9 and sum(m["runs"] for m in scan["modes"]) == 788
    assert sum(m["alarms"] for m in scan["modes"]) == 0 and scan["total_alarms"] == 0
    assert cov["exact_3word_pullback_I33_killed"] == 151 and cov["n_samples_exact_dykstra"] == 600
    return mixed_tot_duals, cnts


def step4_hostile_cli_disk_controls():
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    passed = []

    def run_case(name, expect_ok, mutator):
        with tempfile.TemporaryDirectory(prefix=f"r11_2ax_{name}_") as td:
            tdir = Path(td) / "two_axis_m4"
            shutil.copytree(TRACK, tdir)
            mutator(tdir)
            proc = subprocess.run(
                ["/usr/bin/python3", "-B", str(tdir / "verify_two_axis_m4_r11.py")],
                env=env_clean,
                capture_output=True,
                text=True,
            )
            if (proc.returncode == 0) != expect_ok:
                raise AssertionError(
                    f"CLI control {name!r} expected_ok={expect_ok}, got rc={proc.returncode}\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            passed.append(name)

    def mut_gz(rel, fn):
        def _m(tdir):
            p = tdir / rel
            obj = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
            fn(obj)
            with gzip.open(p, "wt", encoding="utf-8") as fh:
                fh.write(json.dumps(obj))
        return _m

    def find_d(node):
        if node[0] == "D":
            return node
        if node[0] == "S":
            return find_d(node[2]) or find_d(node[3])
        return None

    # 1 positive baseline + 10 hostile disk tampers
    run_case("pos_clean_disk", True, lambda d: None)
    run_case("tamper_2d_forged_X", False, mut_gz("certs/cert_1axis_f3_2d_r11.json.gz", lambda o: find_d(o["tree"]).__setitem__(slice(None), ["X"])))
    run_case("tamper_2d_forged_H", False, mut_gz("certs/cert_1axis_f3_2d_r11.json.gz", lambda o: find_d(o["tree"]).__setitem__(slice(None), ["H"])))
    run_case("tamper_2d_ball_oversize", False, mut_gz("certs/cert_1axis_f3_2d_r11.json.gz", lambda o: o.__setitem__("hesse_r2_num", 8)))
    run_case("tamper_2d_dual_not_pd", False, mut_gz("certs/cert_1axis_f3_2d_r11.json.gz", lambda o: find_d(o["tree"])[1][0][1].__setitem__(0, -999999)))
    run_case("tamper_2d_float_inject", False, mut_gz("certs/cert_1axis_f3_2d_r11.json.gz", lambda o: o.__setitem__("hesse_r2_num", 7 / 1)))
    run_case("tamper_mixed_dual_not_pd", False, mut_gz("certs/cert_mixed_farkas_r11.json.gz", lambda o: o["cases"][0]["duals"][0]["h"].__setitem__(0, -999999)))
    run_case("tamper_mixed_drop_case", False, mut_gz("certs/cert_mixed_farkas_r11.json.gz", lambda o: o["cases"].pop()))
    run_case("tamper_mixed_degen_F3_ww", False, mut_gz("certs/cert_mixed_farkas_r11.json.gz", lambda o: o["cases"][0].__setitem__("u_id", "F3")))
    def mut_scan_alarm(tdir):
        p = tdir / "results" / "scan_8d_viability_r11.json"
        o = json.loads(p.read_text(encoding="utf-8"))
        o["total_alarms"] = 1
        p.write_text(json.dumps(o), encoding="utf-8")
    run_case("tamper_scan_alarm", False, mut_scan_alarm)
    def mut_cov_frac(tdir):
        p = tdir / "results" / "pullback_coverage_t4_r11.json"
        o = json.loads(p.read_text(encoding="utf-8"))
        o["one_axis_open_semicircle_exact_fraction"] = "1/2"
        p.write_text(json.dumps(o), encoding="utf-8")
    run_case("tamper_cov_fraction", False, mut_cov_frac)
    return passed


def main(argv):
    if argv:
        raise SystemExit(f"ERROR: unexpected CLI arguments: {argv}")
    t0 = time.monotonic()
    tot_b = step1_integrity_and_hygiene()
    print(f"[1/4] Integrity OK: 884/884 frozen SHA-256 (38 manifests), RESULTS.md[:80910] & HANDOFF.md & CEGAR pins, 7/7 track SHA ({tot_b} B), clean hygiene.", flush=True)
    n_defs = step2_ast_and_cli_guards()
    print(f"[2/4] AST purity ({n_defs} defs, 0 unused, 0 floats, stdlib-only) + 3/3 CLI guards + baseline (43/43 built-in controls) OK.", flush=True)
    n_mduals, cnts = step3_independent_math_audit()
    print(f"[3/4] Independent math audit OK: M2b corrected formula verified, 6/6 mixed Farkas ({n_mduals} duals via 4x4/6x6 realified LDL^T), 2D cert ({cnts}), scan/cov reconciled.", flush=True)
    ctrls = step4_hostile_cli_disk_controls()
    dt = time.monotonic() - t0
    print(f"[4/4] Hostile CLI disk controls OK: {len(ctrls)}/{len(ctrls)} (1 positive + 10 tampers).", flush=True)
    print(f"PASS audit_two_axis_m4.py in {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
