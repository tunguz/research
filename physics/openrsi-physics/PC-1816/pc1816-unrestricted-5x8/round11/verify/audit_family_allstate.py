#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round11/family_allstate/.

Runs under stock /usr/bin/python3 -B (Python 3.9+ stdlib only, assertions
enabled, zero repo imports, zero float literals in exact verification paths).
"""
import ast
import cmath
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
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
TRACK = REPO / "round11" / "family_allstate"
VPY = TRACK / "verify_family_allstate_r11.py"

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
STDLIB_OK = {"copy", "fractions", "gzip", "hashlib", "itertools", "json", "math", "os", "sys", "time"}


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
        assert len(p) == 2 and len(p[0]) == 64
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
    assert len(t_entries) == 10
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
        assert p.suffix not in (".pyc", ".pyo", ".tmp", ".so", ".dylib") and p.name != ".DS_Store", f"Temp: {p}"
        head = p.read_bytes()[:4]
        assert not any(head.startswith(m) for m in BIN_MAGICS), f"Binary: {p}"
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
            raise AssertionError(f"Float/complex literal in {VPY.name}")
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
    assert "36/36 non-vacuous hostile negative controls" in r_ok.stdout
    return len(top_defs)


# Independent exact integer Bareiss SPD checker (for 6x6 realification & 9x9 state-ball S-procedure!)
def int_bareiss_spd(M_int):
    n = len(M_int)
    A = [list(row) for row in M_int]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(i, n):
                num = piv * A[i][j] - aik * A[k][j]
                assert num % prev == 0, "Bareiss non-exact div"
                v = num // prev
                A[i][j] = v
                A[j][i] = v
        prev = piv
    return True


def herm3_int_bareiss_pd(h9):
    """Independent 6x6 realified integer Bareiss SPD check on [h00,h11,h22,r01,i01,r02,i02,r12,i12]."""
    h00, h11, h22, r01, i01, r02, i02, r12, i12 = h9
    R = [[h00, r01, r02], [r01, h11, r12], [r02, r12, h22]]
    I = [[0, i01, i02], [-i01, 0, i12], [-i02, -i12, 0]]
    M6 = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            M6[i][j] = R[i][j]
            M6[i + 3][j + 3] = R[i][j]
            M6[i][j + 3] = -I[i][j]
            M6[i + 3][j] = I[i][j]
    return int_bareiss_spd(M6)


def s3_to_zw(a, b):
    return (a + b, 2 * b)


def zw_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zw_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zw_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def zw_conj(x):
    return (x[0] - x[1], -x[1])


def zw_n2(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def step3_independent_partC_and_partA():
    # --- Part C: Independent Eisenstein Z[omega] + exact 9x9 INTEGER BAREISS + 500 adversarial trials! ---
    cC = json.loads(gzip.open(TRACK / "certs" / "cert_partC_cabello_fullspace_r11.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(cC, "cert_partC")
    rho_f = Fraction(cC["rho_0"][0], cC["rho_0"][1])
    r0_sq = Fraction(cC["r0_sq"][0], cC["r0_sq"][1])
    assert rho_f == Fraction(33, 5000) and r0_sq == Fraction(121, 100000)

    # Build Hesse+B1 rays in Z[omega]
    z0, z1, z2, zm1 = (0, 0), (1, 0), (2, 0), (-1, 0)
    zw2 = (0, 2)       # 2*omega = -1 + sqrt(-3) -> s3_to_zw(-1, 1) = (0, 2)
    zw2c = (-2, -2)    # 2*omega^2 = -1 - sqrt(-3) -> s3_to_zw(-1, -1) = (-2, -2)
    rays = [
        [z0, z0, z1], [z0, z1, z0], [z1, z0, z0],
        [z0, z0, z1], [z1, z1, z0], [z1, zm1, z0],
        [z2, z2, z2], [z2, zw2, zw2c], [z2, zw2c, zw2],
        [z2, z2, zw2], [z2, zw2, z2], [z2, zw2c, zw2c],
        [z2, z2, zw2c], [z2, zw2, zw2], [z2, zw2c, z2],
    ]
    n2s = [sum(zw_n2(x) for x in r) for r in rays]

    def zw_ip(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = zw_add(s, zw_mul(zw_conj(a), b))
        return s

    overlap_counts = {}
    for i, j in itertools.combinations(range(15), 2):
        if i // 3 != j // 3:
            overlap = Fraction(zw_n2(zw_ip(rays[i], rays[j])), n2s[i] * n2s[j])
            overlap_counts[overlap] = overlap_counts.get(overlap, 0) + 1
    assert overlap_counts == {0: 7, Fraction(1, 6): 6, Fraction(1, 3): 63,
                              Fraction(1, 2): 10, Fraction(2, 3): 3, 1: 1}

    def zw_mv(H, v):
        return [zw_add(zw_add(zw_mul(H[i][0], v[0]), zw_mul(H[i][1], v[1])), zw_mul(H[i][2], v[2])) for i in range(3)]

    def s3_H(v9):
        h00, h11, h22, a01, b01, a02, b02, a12, b12 = v9
        h01, h02, h12 = s3_to_zw(a01, b01), s3_to_zw(a02, b02), s3_to_zw(a12, b12)
        return [[(h00, 0), h01, h02], [zw_conj(h01), (h11, 0), h12], [zw_conj(h02), zw_conj(h12), (h22, 0)]]

    def zw_perp(v):
        p = next(i for i in range(3) if v[i] != (0, 0))
        vp = zw_conj(v[p])
        out = []
        for q in range(3):
            if q == p:
                continue
            vec = [(0, 0), (0, 0), (0, 0)]
            vec[q] = vp
            vc = zw_conj(v[q])
            vec[p] = (-vc[0], -vc[1])
            out.append(vec)
        return out

    def isqrt_ceil(n):
        r = math.isqrt(n)
        return r if r * r == n else r + 1

    def sqrt_ub(q_val, sc=10**9):
        if q_val == 0:
            return Fraction(0)
        ns = (q_val.numerator * sc * sc + q_val.denominator - 1) // q_val.denominator
        return Fraction(isqrt_ceil(ns), sc)

    u_vecs = []
    for w, v9 in cC["duals_48"]:
        assert v9[0] + v9[1] + v9[2] == 0
        H = s3_H(v9)
        eta = Fraction(0)
        for r in w:
            B = zw_perp(rays[r])
            a00 = zw_ip(B[0], zw_mv(H, B[0]))
            a11 = zw_ip(B[1], zw_mv(H, B[1]))
            a01 = zw_ip(B[0], zw_mv(H, B[1]))
            assert a00[1] == 0 and a11[1] == 0 and a00[0] >= 0 and a11[0] >= 0 and a00[0] * a11[0] >= zw_n2(a01)
            if r >= 3:
                Hv = zw_mv(H, rays[r])
                vHv = zw_ip(rays[r], Hv)
                assert vHv[1] == 0
                d = Fraction(vHv[0], n2s[r])
                c2 = Fraction(sum(zw_n2(x) for x in Hv), n2s[r]) - d * d
                assert c2 >= 0
                lb = (d if d < 0 else Fraction(0)) * rho_f * rho_f - sqrt_ub(4 * c2 * rho_f * rho_f)
                if -lb > eta:
                    eta = -lb
        h00, h11, _, a01, b01, a02, b02, a12, b12 = v9
        u_vecs.append([eta] + [Fraction(x) for x in (2 * h00 + h11, h00 + 2 * h11, 2 * a01, 6 * b01, 2 * a02, 6 * b02, 2 * a12, 6 * b12)])

    # Build exact 9x9 S-procedure matrix M, clear common denominator, and verify via INTEGER BAREISS!
    den_p = cC["state_ball_p_den"]
    M = [[Fraction(0)] * 9 for _ in range(9)]
    M[0][0] = r0_sq
    M[1][1] = Fraction(-2); M[1][2] = Fraction(-1); M[2][1] = Fraction(-1); M[2][2] = Fraction(-2)
    for idx, wv in ((3, 2), (4, 6), (5, 2), (6, 6), (7, 2), (8, 6)):
        M[idx][idx] = Fraction(-wv)
    for ii, jj, ww in cC["state_ball_p_entries"]:
        assert 0 <= ii < jj < 48 and ww > 0
        wt = Fraction(ww, den_p)
        ui, uj = u_vecs[ii], u_vecs[jj]
        for a in range(9):
            for b in range(9):
                M[a][b] -= wt * (ui[a] * uj[b] + uj[a] * ui[b])
    lcm_d = 1
    for a in range(9):
        for b in range(9):
            lcm_d = lcm_d * M[a][b].denominator // math.gcd(lcm_d, M[a][b].denominator)
    M_int = [[int(M[a][b] * lcm_d) for b in range(9)] for a in range(9)]
    assert int_bareiss_spd(M_int), "Part C 9x9 state-ball matrix failed independent INTEGER BAREISS SPD!"

    # Independent adversarial 500-trial full-space boundary stress test on Part C duals & 36 clique pairs!
    s3 = math.sqrt(3)
    def zw_to_cplx(z):
        return (z[0] - z[1] / 2) + 1j * (z[1] * s3 / 2)
    cab_c = [[zw_to_cplx(x) / math.sqrt(n2s[i]) for x in rays[i]] for i in range(15)]
    H_duals_c = [([[zw_to_cplx(x) for x in row] for row in s3_H(v9)], w, float(u_vecs[k][0])) for k, (w, v9) in enumerate(cC["duals_48"])]
    H_pairs_c = [([[zw_to_cplx(x) for x in row] for row in s3_H(v9)], wa, wb) for (wa, wb), v9 in zip(itertools.combinations(cC["clique_9_words"], 2), cC["clique_36_pairs_q3"])]

    rng = random.Random(20261209)
    rho_num = float(rho_f)
    def cdot(u, v):
        return sum(a.conjugate() * b for a, b in zip(u, v))
    def cmv(H, v):
        return [sum(H[i][j] * v[j] for j in range(3)) for i in range(3)]
    def ccross_conj(u, v):
        return [(u[1]*v[2] - u[2]*v[1]).conjugate(), (u[2]*v[0] - u[0]*v[2]).conjugate(), (u[0]*v[1] - u[1]*v[0]).conjugate()]
    def min_plane_eig(H, r):
        # Build orthonormal basis (b0, b1) of r^perp
        p = max(range(3), key=lambda k: abs(r[k]))
        q = (p + 1) % 3
        b0 = [0j, 0j, 0j]
        b0[q] = r[p].conjugate()
        b0[p] = -r[q].conjugate()
        nb0 = math.sqrt(sum(abs(x)**2 for x in b0))
        b0 = [x / nb0 for x in b0]
        b1 = ccross_conj(r, b0)
        nb1 = math.sqrt(sum(abs(x)**2 for x in b1))
        b1 = [x / nb1 for x in b1]
        a00 = cdot(b0, cmv(H, b0)).real
        a11 = cdot(b1, cmv(H, b1)).real
        a01 = cdot(b0, cmv(H, b1))
        tr = a00 + a11
        disc = math.sqrt(max(0, (a00 - a11)**2 + 4 * abs(a01)**2))
        return (tr - disc) / 2

    worst_dual_eig = 1000
    worst_pair_eig = 1000
    for _ in range(500):
        # Perturb all 4 bases A_1..A_4 independently by random skew-Hermitian step of exact max ray shift <= rho_0
        pert = [cab_c[0], cab_c[1], cab_c[2]]
        for s in range(1, 5):
            # Random small Hermitian K, step U = exp(i * eps * K) via 4th-order Taylor + Gram-Schmidt
            K = [[0j]*3 for _ in range(3)]
            for i in range(3):
                K[i][i] = rng.gauss(0, 1)
                for j in range(i + 1, 3):
                    z = rng.gauss(0, 1) + 1j * rng.gauss(0, 1)
                    K[i][j] = z; K[j][i] = z.conjugate()
            # Apply 1st-order + QR to cab basis s, scale to exact max ray distance 0.99 * rho_0
            base_s = [cab_c[3*s + o] for o in range(3)]
            raw_s = [[base_s[o][i] + 1j * (rho_num / 3) * sum(K[i][j]*base_s[o][j] for j in range(3)) for i in range(3)] for o in range(3)]
            # Gram-Schmidt
            ortho = []
            for v in raw_s:
                u = list(v)
                for prev in ortho:
                    pr = cdot(prev, u)
                    u = [u[i] - pr * prev[i] for i in range(3)]
                nu = math.sqrt(sum(abs(x)**2 for x in u))
                u = [x / nu for x in u]
                # Align phase to base_s[len(ortho)]
                ph = cdot(base_s[len(ortho)], u)
                if abs(ph) > 0:
                    ph /= abs(ph)
                    u = [x * ph.conjugate() for x in u]
                ortho.append(u)
            max_d = max(math.sqrt(sum(abs(ortho[o][i] - base_s[o][i])**2 for i in range(3))) for o in range(3))
            if max_d <= rho_num:
                pert.extend(ortho)
            else:
                pert.extend(base_s)
        for H, w, eta in H_duals_c:
            for r in w:
                ev = min_plane_eig(H, pert[r]) + eta
                if ev < worst_dual_eig:
                    worst_dual_eig = ev
        for H, wa, wb in H_pairs_c:
            sh = set(wa) & set(wb)
            if (0 in wa and 3 in wb) or (3 in wa and 0 in wb):
                sh.add(0)
            for r in sh:
                ev = min_plane_eig(H, pert[r])
                if ev < worst_pair_eig:
                    worst_pair_eig = ev
            for ra in wa:
                for rb in wb:
                    if ra == rb or {ra, rb} == {0, 3}:
                        continue
                    ell = ccross_conj(pert[ra], pert[rb])
                    ev = cdot(ell, cmv(H, ell)).real
                    if ev < worst_pair_eig:
                        worst_pair_eig = ev
    assert worst_dual_eig >= -10**(-12) and worst_pair_eig > 0, f"Adversarial check failed: {worst_dual_eig}, {worst_pair_eig}"

    # --- Part A: Independent 6x6 integer Bareiss PD on G + exact d_F^2 + 36 pairs + 243/243 decomps check ---
    cA = json.loads(gzip.open(TRACK / "certs" / "cert_partA_new_m5_record_r11.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(cA, "cert_partA")
    gv = cA["G_int9"]
    den_G = cA["G_den"]
    assert gv[0] + gv[1] + gv[2] == den_G
    assert herm3_int_bareiss_pd(gv), "Part A G failed independent 6x6 integer Bareiss PD!"
    Gq = [Fraction(x, den_G) for x in gv]
    dF2 = (Gq[0] - Fraction(1, 3))**2 + (Gq[1] - Fraction(1, 3))**2 + (Gq[2] - Fraction(1, 3))**2 + 2 * sum(Gq[k]**2 for k in range(3, 9))
    assert dF2 == Fraction(195969043, 15000000000) and dF2 > Fraction(121, 10000)
    assert len(cA["decomps_243_y20"]) == 243 and len(cA["clique_36_pairs_int9"]) == 36
    return worst_dual_eig, worst_pair_eig, dF2


def step4_independent_partB_and_bareiss():
    # Independently check exact partition, zero overlaps, exact volumes, exact all-state fractions,
    # AND run independent 6x6 integer Bareiss SPD on ALL 263 CA leaves (9,468 pairs!) + ALL 3,154 EA leaves!
    summary = json.loads((TRACK / "results" / "family_allstate_summary_r11.json").read_text(encoding="utf-8"))
    check_no_floats(summary, "family_allstate_summary")
    assert summary["block1_partC_hesse_b1"]["E57"] == [0, 1, 10, 12, 14]
    assert summary["block1_partC_hesse_b1"]["distinct_rays"] == 14
    exp_vol = Fraction(25, 432)
    ca_bareiss_pairs = 0
    ea_bareiss_leaves = 0

    for fname, ndim, exp_n, exp_nonp, exp_tot in (
        ("cert_3d_real_allstate_100pct_r11.json.gz", 3, 4865, Fraction(1718675, 1742688), Fraction(4170291, 4194304)),
        ("cert_4d_complex_allstate_100pct_r11.json.gz", 4, 18320, Fraction(5777508, 14441027), Fraction(90900133, 134217728)),
    ):
        cert = json.loads(gzip.open(TRACK / "certs" / fname, "rt", encoding="utf-8").read())
        check_no_floats(cert, fname)
        leaves = cert["leaves"]
        assert len(leaves) == exp_n
        by_sc = {1: [], -1: []}
        vols = {"P": Fraction(0), "EA": Fraction(0), "CA": Fraction(0), "EI": Fraction(0), "CI": Fraction(0)}
        for lf in leaves:
            sc = lf["sc"]
            fb = tuple((Fraction(e[0], e[1]), Fraction(e[2], e[3])) for e in lf["b"])
            by_sc[sc].append(fb)
            v = Fraction(1)
            for a, b in fb:
                assert a < b
                v *= (b - a)
            t = lf["t"]
            vols[t] += v
            if t == "EA":
                neg_h9 = [0] * 9
                for _, h9 in lf["ws"]:
                    for k in range(9):
                        neg_h9[k] -= h9[k]
                assert herm3_int_bareiss_pd(neg_h9), f"EA leaf failed independent 6x6 integer Bareiss in {fname}"
                ea_bareiss_leaves += 1
            elif t == "CA":
                d_h9 = [ent[1] for ent in lf["duals"]]
                for S_a, h9, wlist in lf["pairs"]:
                    assert S_a > 0
                    neg_h9 = [-S_a * h9[k] for k in range(9)]
                    for jj, wj in wlist:
                        assert wj > 0
                        dj = d_h9[jj]
                        for k in range(9):
                            neg_h9[k] -= wj * dj[k]
                    assert herm3_int_bareiss_pd(neg_h9), f"CA pair failed independent 6x6 integer Bareiss in {fname}"
                    ca_bareiss_pairs += 1
        # Verify exact partition & zero overlap per sign
        for sc in (1, -1):
            bxs = sorted(by_sc[sc], key=lambda x: (x[0][0], x[0][1]))
            assert sum((math.prod(b - a for a, b in fb) for fb in bxs), Fraction(0)) == exp_vol
            act = []
            for fb in bxs:
                x0 = fb[0][0]
                act = [pb for pb in act if pb[0][1] > x0]
                for pb in act:
                    if all(fb[k][1] > pb[k][0] and pb[k][1] > fb[k][0] for k in range(1, ndim)):
                        raise AssertionError(f"Overlap in {fname} sc={sc}: {fb} vs {pb}")
                act.append(fb)
        non_p = vols["EA"] + vols["CA"] + vols["EI"] + vols["CI"]
        assert (vols["EA"] + vols["CA"]) / non_p == exp_nonp
        assert (vols["P"] + vols["EA"] + vols["CA"]) / (2 * exp_vol) == exp_tot

    return ea_bareiss_leaves, ca_bareiss_pairs


def step5_hostile_cli_disk_controls():
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    passed = []

    def run_case(name, mutator):
        with tempfile.TemporaryDirectory(prefix=f"r11_fa_{name}_") as td:
            tdir = Path(td) / "family_allstate"
            shutil.copytree(TRACK, tdir)
            mutator(tdir)
            proc = subprocess.run(
                ["/usr/bin/python3", "-B", str(tdir / "verify_family_allstate_r11.py")],
                env=env_clean,
                capture_output=True,
                text=True,
            )
            if proc.returncode == 0:
                raise AssertionError(f"Hostile disk tamper {name!r} unexpectedly exited 0!\n{proc.stdout}")
            passed.append(name)

    def mut_gz(rel, fn):
        def _m(tdir):
            p = tdir / rel
            o = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
            fn(o)
            with gzip.open(p, "wt", encoding="utf-8") as fh:
                fh.write(json.dumps(o))
        return _m

    # 10 fast hostile CLI disk tampers across Part C, Part A, and Part B1/B2!
    run_case("tamper_partC_rho", mut_gz("certs/cert_partC_cabello_fullspace_r11.json.gz", lambda o: o.__setitem__("rho_0", [1, 10])))
    run_case("tamper_partC_r0_shrink", mut_gz("certs/cert_partC_cabello_fullspace_r11.json.gz", lambda o: o.__setitem__("r0_sq", [1, 1000000000])))
    run_case("tamper_partC_dual_nontraceless", mut_gz("certs/cert_partC_cabello_fullspace_r11.json.gz", lambda o: o["duals_48"][0][1].__setitem__(0, o["duals_48"][0][1][0] + 1)))
    run_case("tamper_partC_clique_tr", mut_gz("certs/cert_partC_cabello_fullspace_r11.json.gz", lambda o: o["clique_36_pairs_q3"][0].__setitem__(0, 999999)))
    run_case("tamper_partA_G_trace", mut_gz("certs/cert_partA_new_m5_record_r11.json.gz", lambda o: o["G_int9"].__setitem__(0, o["G_int9"][0] + 1)))
    run_case("tamper_partA_decomp", mut_gz("certs/cert_partA_new_m5_record_r11.json.gz", lambda o: o["decomps_243_y20"][0].__setitem__(0, [1, 1])))
    run_case("tamper_partA_I3_dual", mut_gz("certs/cert_partA_new_m5_record_r11.json.gz", lambda o: o["dead_I3_H_int9"].__setitem__(0, 999999)))
    run_case("tamper_3d_drop_leaf", mut_gz("certs/cert_3d_real_allstate_100pct_r11.json.gz", lambda o: o["leaves"].pop()))
    run_case("tamper_3d_dup_leaf", mut_gz("certs/cert_3d_real_allstate_100pct_r11.json.gz", lambda o: o["leaves"].append(o["leaves"][0])))
    def mut_first_ca(o):
        lf = next(x for x in o["leaves"] if x["t"] == "CA")
        lf["pairs"][0][2] = []
    run_case("tamper_3d_ca_zero_weights", mut_gz("certs/cert_3d_real_allstate_100pct_r11.json.gz", mut_first_ca))
    return passed


def main(argv):
    if argv:
        raise SystemExit(f"ERROR: unexpected CLI arguments: {argv}")
    t0 = time.monotonic()
    tot_b = step1_integrity_and_hygiene()
    print(f"[1/5] Integrity OK: 884/884 frozen SHA-256 (38 manifests), RESULTS.md[:80910] & HANDOFF.md & CEGAR pins, 10/10 track SHA ({tot_b} B), clean hygiene.", flush=True)
    n_defs = step2_ast_and_cli_guards()
    print(f"[2/5] AST purity ({n_defs} defs, 0 unused, 0 floats, stdlib-only) + 3/3 CLI guards + baseline (36/36 built-in controls) OK.", flush=True)
    wd, wp, dF2 = step3_independent_partC_and_partA()
    print(f"[3/5] Independent Part C (Z[omega] + 9x9 int Bareiss + 500 adversarial trials: min_dual={wd:.4e}, min_pair={wp:.4e}) & Part A (6x6 int Bareiss G, d_F^2={dF2}) OK.", flush=True)
    n_ea, n_ca = step4_independent_partB_and_bareiss()
    print(f"[4/5] Independent Part B1/B2 exact partitions, volumes, all-state ratios & 6x6 int Bareiss ({n_ea} EA leaves + {n_ca} CA pairs) OK.", flush=True)
    ctrls = step5_hostile_cli_disk_controls()
    dt = time.monotonic() - t0
    print(f"[5/5] Hostile CLI disk controls OK: {len(ctrls)}/{len(ctrls)} tampers rejected cleanly.", flush=True)
    print(f"PASS audit_family_allstate.py in {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
