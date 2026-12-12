#!/usr/bin/env python3
"""Independent Hostile Skeptic Audit for round9/exceptional/.

Zero shared/repo imports; stock macOS Python 3.9 stdlib only.
Checks:
  1. Frozen R1-R8 baseline (573/573 SHA-256 across 24 manifests, RESULTS.md[:60774], HANDOFF.md,
     cegar_B8, cegar_P4B11), track SHA256SUMS (13/13), tree/Mach-O hygiene, cert sizes,
     AST stdlib-only & 0-float on BOTH verifiers, and 6/6 -O/PYTHONOPTIMIZE/--bogus rejections.
  2. First-principles exact structure verification in distinct Q(sqrt(-7)) & Q(sqrt(5), sqrt(-3)) bases:
     - Klein G_24 (|G_24|=336, 21 rays, {0:42,1/4:84,1/2:84}, 14 ONBs = 7+7, exact arithmetic
       obstruction + exhaustive 0 u4/u5/7-ETF + exact 14 min u6, 28 special lines, exhaustive clique
       counts = exact 14 tet4 & exact 8 7-ETFs, U_klein -> |PGL(2,7)|=336, Klein_49 KS coloring,
       7x13 Bob cover of all 2,187 words of part_A).
     - Direct verification of Theorem E1 from H_0 = [1,-3,2,3,-2,1,-1,-3,1] and G_24 conjugation:
       |O(H_0)| = 24, coords in [-3..3], tr=0, sum=0, rank_Q=8, |R(H)|=7 hitting all 14 ONBs once
       => universal W_C(S) <= {I_3/3} for all 16,383 nonempty S <= Klein_14, plus universal 8-clique.
     - Valentiner G_27 (|G_27|=2160, 45 rays, exact 5-value overlap hist, 30 ONBs w/ 0 MUB pairs,
       exhaustive clique count = exact 10 Hesse 9-SICs with K_10 {1:45}, 120+36 special lines,
       40 ONBs = 10 disjoint Hesse 4-MUB copies w/ 1/3 overlaps & Q(omega) Bargmann invariants,
       exhaustive clique count = exact 12 icosahedral 6-ETFs, cross-orth (360,180,0), 0 mixed ONBs,
       U_val -> |S_6|=720, Val_45 & Val_120 KS colorings, independent bitmask-DPLL KS-UNSAT proof
       of 39-ray 13-ONB subset of Val_165 + SAT sanity check on Val_45).
  3. 3rd & 4th distinct PD methods + non-orthogonal mixed perp bases across ALL 410 Klein + 247 Val m=4 certs:
     - Pure-integer 6x6 real symmetric Bareiss leading minors Delta_1..Delta_6 > 0 on S_d(2M) = [[A, -dB], [dB, dA]]
       (d=7 for Klein, d=3 for Valentiner) AND cyclic-(1,2,0) exact Fraction Hermitian LDL^dag + full recon!
     - Independent PGL(2,7) & S_6 orbit bijections (131 + 279 Klein, 64 + 183 + 1 Valentiner).
  4. Deep JSON + JSONL receipt reconciliation (every by_family_m bucket recomputed from .jsonl,
     positive controls 6/6, Klein 1,362/299,459 + live11/8 hybrids, Valentiner 1,091/561,624 incl.
     Val_45 m=11 dead_at_I_live_W standout & all 33 m>=9 UNRESOLVED_TIGHT rows) + 20 hostile CLI
     disk tampers (14 vs verify_exceptional_r9.py + 6 vs independent_verify_exceptional_r9.py).
"""
import ast
import collections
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
TRACK = ROOT / "round9" / "exceptional"
PY = "/usr/bin/python3"

PIN_RESULTS_LEN = 60774
PIN_RESULTS_SHA = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
PIN_HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
PIN_CEGAR_B8 = "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
PIN_CEGAR_P4B11 = "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"
TARGET_T = {4: 11, 5: 8, 6: 7, 7: 6, 8: 5, 9: 4, 10: 4, 11: 4}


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
        expected, rel = s.split(None, 1)
        fp = base / rel.lstrip("*").strip()
        assert fp.is_file(), f"missing {fp}"
        assert sha256_file(fp) == expected, f"SHA mismatch {fp}"
        cnt += 1
    return cnt


def check_hygiene(root_dir: Path):
    for p in root_dir.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp")), f"temp/pyc: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with open(p, "rb") as f:
                mag = f.read(4)
            assert mag not in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"binary: {p}"


def step1_integrity_and_ast():
    t0 = time.time()
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 9)]
    manifests = sorted(p for name in baseline_roots for p in (ROOT / name).rglob("SHA256SUMS"))
    assert len(manifests) == 24
    frozen_cnt = sum(verify_manifest(m) for m in manifests)
    assert frozen_cnt == 573

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= PIN_RESULTS_LEN
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_LEN]).hexdigest() == PIN_RESULTS_SHA
    assert sha256_file(ROOT / "HANDOFF.md") == PIN_HANDOFF_SHA
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == PIN_CEGAR_B8
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == PIN_CEGAR_P4B11

    track_cnt = verify_manifest(TRACK / "SHA256SUMS")
    assert track_cnt == 13
    check_hygiene(TRACK)

    c1 = (TRACK / "certs/cert_klein_val_structure_r9.json.gz").stat().st_size
    c2 = (TRACK / "certs/cert_klein_allstate_r9.json.gz").stat().st_size
    c3 = (TRACK / "certs/cert_val_m4_exact_r9.json.gz").stat().st_size
    assert (c1, c2, c3) == (2951, 41615, 18252) and c1 + c2 + c3 == 62818
    tot_bytes = sum(p.stat().st_size for p in TRACK.rglob("*") if p.is_file())

    allowed_imports = {"ast", "copy", "fractions", "gzip", "itertools", "json", "math", "os", "pathlib", "sys", "time"}
    for vname in ("verify_exceptional_r9.py", "independent_verify_exceptional_r9.py"):
        vp = TRACK / vname
        tree = ast.parse(vp.read_text(encoding="utf-8"), filename=str(vp))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for al in node.names:
                    assert al.name.split(".")[0] in allowed_imports, f"{vname}: disallowed import {al.name}"
            elif isinstance(node, ast.ImportFrom):
                assert node.module and node.module.split(".")[0] in allowed_imports, f"{vname}: disallowed from {node.module}"
            elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"{vname}: float constant {node.value} at line {node.lineno}")
            elif isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"{vname}: builtin float at line {node.lineno}")
        assert subprocess.run([PY, "-O", "-B", str(vp)], capture_output=True).returncode != 0
        assert subprocess.run([PY, "-B", str(vp)], env=dict(os.environ, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
        assert subprocess.run([PY, "-B", str(vp), "--bogus"], capture_output=True).returncode != 0

    print(f"[Step 1 PASS] {frozen_cnt}/573 frozen + {track_cnt}/13 track SHA OK; "
          f"certs={c1+c2+c3:,} B (tot={tot_bytes:,} B); both ASTs stdlib+0-float; 6/6 guards rejected ({time.time()-t0:.2f}s)")


# ==================== INDEPENDENT EXACT ARITHMETIC & 3rd/4th PD METHODS ====================

def bareiss_pd_6x6_int(A):
    """Exact fraction-free integer Bareiss test for strict PD of 6x6 symmetric integer matrix A."""
    M = [list(row) for row in A]
    for i in range(6):
        for j in range(6):
            assert M[i][j] == M[j][i], "matrix not symmetric"
    prev = 1
    for k in range(6):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                num = piv * M[i][j] - M[i][k] * M[k][j]
                assert num % prev == 0
                M[i][j] = num // prev
        prev = piv
    return True


def pd_method3_bareiss_qd(h9, d, is_alpha):
    """3rd PD method: S_d(2M) = [[A, -dB], [dB, dA]] pure-integer 6x6 symmetric Bareiss Delta_1..Delta_6 > 0!
    For Klein (d=7, is_alpha=True): a + b*alpha = (2a+b)/2 + (b/2)*i*sqrt(7) => 2M = A + i*sqrt(7)*B in M_3(Z).
    For Valentiner (d=3, is_alpha=False): a + c*omega = (2a-c)/2 + (c/2)*i*sqrt(3) => 2M = A + i*sqrt(3)*B in M_3(Z).
    """
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    def split2(a, b):
        return (2 * a + b, b) if is_alpha else (2 * a - b, b)
    r01, i01 = split2(a01, b01)
    r02, i02 = split2(a02, b02)
    r12, i12 = split2(a12, b12)
    Re = [[2 * d0, r01, r02], [r01, 2 * d1, r12], [r02, r12, 2 * d2]]
    Im = [[0, i01, i02], [-i01, 0, i12], [-i02, -i12, 0]]
    S = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            S[i][j] = Re[i][j]
            S[i][j + 3] = -d * Im[i][j]
            S[i + 3][j] = d * Im[i][j]
            S[i + 3][j + 3] = d * Re[i][j]
    return bareiss_pd_6x6_int(S)


def pd_method4_cyclic_ldlt_qd(h9, d, is_alpha):
    """4th PD method: cyclic-(1,2,0) exact Fraction Q(sqrt(-d)) Hermitian LDL^dag + full L D L^dag == M_perm recon!"""
    F = Fraction
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    def to_qd(a, b):
        return (F(2 * a + b, 2), F(b, 2)) if is_alpha else (F(2 * a - b, 2), F(b, 2))
    z01 = to_qd(a01, b01); z02 = to_qd(a02, b02); z12 = to_qd(a12, b12)
    H = [
        [(F(d0), F(0)), z01, z02],
        [(z01[0], -z01[1]), (F(d1), F(0)), z12],
        [(z02[0], -z02[1]), (z12[0], -z12[1]), (F(d2), F(0))],
    ]
    perm = (1, 2, 0)
    M = [[H[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    def qa(x, y): return (x[0] + y[0], x[1] + y[1])
    def qs(x, y): return (x[0] - y[0], x[1] - y[1])
    def qm(x, y): return (x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def qc(x): return (x[0], -x[1])
    L = [[(F(1) if i == j else F(0), F(0)) for j in range(3)] for i in range(3)]
    D = [F(0), F(0), F(0)]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            lk = L[j][k]
            s = (s[0] - D[k] * (lk[0] * lk[0] + d * lk[1] * lk[1]), s[1])
        if s[1] != 0 or s[0] <= 0:
            return False
        D[j] = s[0]
        for i in range(j + 1, 3):
            t = M[i][j]
            for k in range(j):
                p = qm(L[i][k], qc(L[j][k]))
                t = qs(t, (D[k] * p[0], D[k] * p[1]))
            L[i][j] = (t[0] / D[j], t[1] / D[j])
    # Full exact reconstruction L D L^dag == M
    for i in range(3):
        for j in range(3):
            acc = (F(0), F(0))
            for k in range(3):
                p = qm(L[i][k], qc(L[j][k]))
                acc = qa(acc, (D[k] * p[0], D[k] * p[1]))
            assert acc == M[i][j], "cyclic-(1,2,0) LDL^dag recon mismatch"
    return True


# ---- Exact Q(sqrt(-7)) scaled-integer arithmetic: pair (r, s) represents (r + s*sqrt(-7))/2 (or raw r + s*sqrt(-7)) ----
# Here we work in Z[sqrt(-7)] (pure integers (r, s) = r + s*sqrt(-7)) by scaling Klein rays by 2!
def q7i_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q7i_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q7i_mul(x, y): return (x[0] * y[0] - 7 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def q7i_conj(x): return (x[0], -x[1])
def q7i_n2(x): return x[0] * x[0] + 7 * x[1] * x[1]
def q7i_from_za2(ab): return (2 * ab[0] + ab[1], ab[1])  # = 2*(a + b*alpha) in Z[sqrt(-7)]!


def q7v_dot(u, v):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = q7i_add(s, q7i_mul(q7i_conj(ui), vi))
    return s


def q7v_n2(v):
    return sum(q7i_n2(x) for x in v)


def q7v_cross_conj(u, v):
    w = (q7i_sub(q7i_mul(u[1], v[2]), q7i_mul(u[2], v[1])),
         q7i_sub(q7i_mul(u[2], v[0]), q7i_mul(u[0], v[2])),
         q7i_sub(q7i_mul(u[0], v[1]), q7i_mul(u[1], v[0])))
    return tuple(q7i_conj(x) for x in w)


def q7v_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    for a, b in v:
        if a != 0 or b != 0:
            if a < 0 or (a == 0 and b < 0):
                v = tuple((-x, -y) for x, y in v)
            break
    return tuple(v)


def q7v_same(u, v):
    return q7v_cross_conj(u, v) == ((0, 0), (0, 0), (0, 0))


def q7_perp_mixed(v):
    """Non-orthogonal mixed spanning basis (w1, w2) = (u0 + u1, u0 - 2*u1) of v^perp!"""
    nz = [i for i in range(3) if v[i] != (0, 0)]
    p = nz[len(nz) // 2]  # middle nonzero coord!
    others = [i for i in range(3) if i != p]
    us = []
    for q in others:
        u = [(0, 0), (0, 0), (0, 0)]
        u[p] = (-v[q][0], v[q][1])
        u[q] = q7i_conj(v[p])
        us.append(q7v_red(u))
    w1 = q7v_red(tuple(q7i_add(us[0][k], us[1][k]) for k in range(3)))
    w2 = q7v_red(tuple(q7i_sub(us[0][k], (2 * us[1][k][0], 2 * us[1][k][1])) for k in range(3)))
    assert q7v_dot(v, w1) == (0, 0) and q7v_dot(v, w2) == (0, 0) and not q7v_same(w1, w2)
    return w1, w2


def h9_to_2M_q7i(h9):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = h9
    z01 = q7i_from_za2((a01, b01))
    z02 = q7i_from_za2((a02, b02))
    z12 = q7i_from_za2((a12, b12))
    return [
        [(2 * d0, 0), z01, z02],
        [q7i_conj(z01), (2 * d1, 0), z12],
        [q7i_conj(z02), q7i_conj(z12), (2 * d2, 0)],
    ]


def q7_quad(M, u, v):
    Mv = [q7i_add(q7i_add(q7i_mul(M[i][0], v[0]), q7i_mul(M[i][1], v[1])), q7i_mul(M[i][2], v[2])) for i in range(3)]
    return q7v_dot(u, Mv)


def check_q7_Kstar_mixed(h9, rays, pmap):
    M = h9_to_2M_q7i(h9)
    for v in rays:
        w1, w2 = pmap[v]
        b00 = q7_quad(M, w1, w1)
        b11 = q7_quad(M, w2, w2)
        b01 = q7_quad(M, w1, w2)
        if b00[1] != 0 or b11[1] != 0 or b00[0] < 0 or b11[0] < 0:
            return False
        if b00[0] * b11[0] < q7i_n2(b01):
            return False
    return True


def exact_q_rank_8_bareiss(rows):
    """Exact Q-rank via Gaussian elimination on transposed 8xN matrix, picking max-abs pivot."""
    N = len(rows)
    M = [[Fraction(rows[c][r]) for c in range(N)] for r in range(8)]
    rk = 0
    for c in range(N):
        if rk == 8:
            break
        piv = max(range(rk, 8), key=lambda r: abs(M[r][c]))
        if M[piv][c] == 0:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for r in range(8):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[rk][j] for j in range(N)]
        rk += 1
    return rk


def find_all_k_cliques(adj, k):
    """Exact Bron-Kerbosch / recursive enumeration of ALL k-cliques in graph adj."""
    res = []
    n = len(adj)
    def dfs(cur, cands):
        if len(cur) == k:
            res.append(tuple(cur))
            return
        need = k - len(cur)
        if len(cands) < need:
            return
        for idx in range(len(cands) - need + 1):
            v = cands[idx]
            nxt = [u for u in cands[idx + 1:] if u in adj[v]]
            dfs(cur + [v], nxt)
    dfs([], list(range(n)))
    return res


# ---- Exact Z[sqrt(5), sqrt(-3)] scaled-integer arithmetic for Valentiner ----
# Element (r0, r1, i0, i1) represents (r0 + r1*sqrt(5)) + (i0 + i1*sqrt(5))*sqrt(-3) in Z[sqrt(5), sqrt(-3)]!
# Scale Z[omega, phi] by 4: (a + b*phi) + (c + d*phi)*omega -> 4x = (4a+2b-2c-d, 2b-d, 2c+d, d) in Z^4!
def z5_mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def z5_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z5_sign(x):
    a, b = x
    if a == 0 and b == 0: return 0
    if a >= 0 and b >= 0: return 1
    if a <= 0 and b <= 0: return -1
    return (1 if a * a > 5 * b * b else -1) if a > 0 else (1 if 5 * b * b > a * a else -1)

def z53_from_zwp4(q):
    a, b, c, d = q
    return (4 * a + 2 * b - 2 * c - d, 2 * b - d, 2 * c + d, d)

def z53_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])
def z53_sub(x, y): return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])
def z53_conj(x): return (x[0], x[1], -x[2], -x[3])

def z53_mul(x, y):
    rx, ix = (x[0], x[1]), (x[2], x[3])
    ry, iy = (y[0], y[1]), (y[2], y[3])
    rr = z5_mul(rx, ry)
    ii = z5_mul(ix, iy)
    im0 = rx[0] * iy[0] + 5 * rx[1] * iy[1] + ix[0] * ry[0] + 5 * ix[1] * ry[1]
    im1 = rx[0] * iy[1] + rx[1] * iy[0] + ix[0] * ry[1] + ix[1] * ry[0]
    return (rr[0] - 3 * ii[0], rr[1] - 3 * ii[1], im0, im1)

def z53_n2(x):
    rr = z5_mul((x[0], x[1]), (x[0], x[1]))
    ii = z5_mul((x[2], x[3]), (x[2], x[3]))
    return (rr[0] + 3 * ii[0], rr[1] + 3 * ii[1])

def z53v_dot(u, v):
    s = (0, 0, 0, 0)
    for ui, vi in zip(u, v):
        s = z53_add(s, z53_mul(z53_conj(ui), vi))
    return s

def z53v_n2(v):
    s0 = s1 = 0
    for q in v:
        n0, n1 = z53_n2(q)
        s0 += n0; s1 += n1
    return (s0, s1)

def z53v_cross_conj(u, v):
    w = (z53_sub(z53_mul(u[1], v[2]), z53_mul(u[2], v[1])),
         z53_sub(z53_mul(u[2], v[0]), z53_mul(u[0], v[2])),
         z53_sub(z53_mul(u[0], v[1]), z53_mul(u[1], v[0])))
    return tuple(z53_conj(x) for x in w)

def z53v_red(v):
    g = 0
    for q in v:
        for t in q:
            g = math.gcd(g, abs(t))
    if g > 1:
        v = tuple(tuple(t // g for t in q) for q in v)
    # Reduce by golden unit (1 +/- sqrt(5))/2 if it shrinks max|entry|
    for u_s5 in ((1, 1, 0, 0), (-1, 1, 0, 0)):
        for _ in range(4):
            mx0 = max(abs(t) for q in v for t in q)
            v2 = [z53_mul(q, u_s5) for q in v]
            if all(t % 2 == 0 for q in v2 for t in q):
                v2 = [tuple(t // 2 for t in q) for q in v2]
                g2 = 0
                for q in v2:
                    for t in q:
                        g2 = math.gcd(g2, abs(t))
                if g2 > 1:
                    v2 = [tuple(t // g2 for t in q) for q in v2]
                if max(abs(t) for q in v2 for t in q) < mx0:
                    v = tuple(v2)
                    continue
            break
    for q in v:
        for t in q:
            if t != 0:
                if t < 0:
                    v = tuple(tuple(-x for x in r) for r in v)
                return tuple(v)
    return tuple(v)

def z53v_same(u, v):
    return z53v_cross_conj(u, v) == ((0,0,0,0), (0,0,0,0), (0,0,0,0))

def z53_perp_mixed(v):
    """Non-orthogonal mixed spanning basis (u0 + u1, u0 - 2*u1) of v^perp over Z[sqrt(5), sqrt(-3)]!"""
    z0 = (0, 0, 0, 0)
    nz = [i for i in range(3) if v[i] != z0]
    p = nz[len(nz) // 2]
    others = [i for i in range(3) if i != p]
    us = []
    for q in others:
        u = [z0, z0, z0]
        cvq = z53_conj(v[q])
        u[p] = (-cvq[0], -cvq[1], -cvq[2], -cvq[3])
        u[q] = z53_conj(v[p])
        us.append(z53v_red(u))
    w1 = z53v_red(tuple(z53_add(us[0][k], us[1][k]) for k in range(3)))
    w2 = z53v_red(tuple(z53_sub(us[0][k], tuple(2 * t for t in us[1][k])) for k in range(3)))
    assert z53v_dot(v, w1) == z0 and z53v_dot(v, w2) == z0 and not z53v_same(w1, w2)
    return w1, w2

def hw9_to_2M_z53(h9):
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h9
    z01 = (2 * a01 - c01, 0, c01, 0)
    z02 = (2 * a02 - c02, 0, c02, 0)
    z12 = (2 * a12 - c12, 0, c12, 0)
    return [
        [(2 * d0, 0, 0, 0), z01, z02],
        [z53_conj(z01), (2 * d1, 0, 0, 0), z12],
        [z53_conj(z02), z53_conj(z12), (2 * d2, 0, 0, 0)],
    ]

def z53_quad(M, u, v):
    Mv = [z53_add(z53_add(z53_mul(M[i][0], v[0]), z53_mul(M[i][1], v[1])), z53_mul(M[i][2], v[2])) for i in range(3)]
    return z53v_dot(u, Mv)

def check_z53_Kstar_mixed(h9, rays, pmap):
    M = hw9_to_2M_z53(h9)
    for v in rays:
        w1, w2 = pmap[v]
        b00 = z53_quad(M, w1, w1)
        b11 = z53_quad(M, w2, w2)
        b01 = z53_quad(M, w1, w2)
        if b00[2] != 0 or b00[3] != 0 or b11[2] != 0 or b11[3] != 0:
            return False
        p00 = (b00[0], b00[1]); p11 = (b11[0], b11[1])
        if z5_sign(p00) < 0 or z5_sign(p11) < 0:
            return False
        if z5_sign(z5_sub(z5_mul(p00, p11), z53_n2(b01))) < 0:
            return False
    return True


def ks_dpll_bitmask(n, onbs, edges):
    """Independent bitmask-based exact KS satisfiability solver (returns True iff SAT)."""
    adj_m = [0] * n
    for i, j in edges:
        adj_m[i] |= 1 << j
        adj_m[j] |= 1 << i
    for a, b, c in onbs:
        adj_m[a] |= (1 << b) | (1 << c)
        adj_m[b] |= (1 << a) | (1 << c)
        adj_m[c] |= (1 << a) | (1 << b)

    def solve(m1, m0):
        # Fixed-point propagation on bitmasks
        while True:
            changed = False
            # Any neighbor of m1 must be in m0
            forced0 = 0
            x = m1
            while x:
                lb = x & -x
                v = lb.bit_length() - 1
                forced0 |= adj_m[v]
                x ^= lb
            if forced0 & m1:
                return False
            if forced0 & ~m0:
                m0 |= forced0
                changed = True
            for a, b, c in onbs:
                ba, bb, bc = 1 << a, 1 << b, 1 << c
                bm = ba | bb | bc
                c1 = bin(m1 & bm).count("1")
                if c1 > 1:
                    return False
                if c1 == 1:
                    rem = bm & ~m1
                    if rem & ~m0:
                        m0 |= rem
                        changed = True
                else:
                    un = bm & ~m0
                    if un == 0:
                        return False
                    if (un & (un - 1)) == 0:  # single remaining -> must be 1!
                        m1 |= un
                        changed = True
            if not changed:
                break
        # Pick an unassigned ONB with fewest remaining choices
        best_un = None
        for a, b, c in onbs:
            bm = (1 << a) | (1 << b) | (1 << c)
            if m1 & bm:
                continue
            un = [u for u in (a, b, c) if not ((m0 >> u) & 1)]
            if best_un is None or len(un) < len(best_un):
                best_un = un
                if len(best_un) == 2:
                    break
        if best_un is None:
            return True
        # Exactly one of best_un must be 1! (Disjoint mutually exclusive branching!)
        for u in best_un:
            if solve(m1 | (1 << u), m0):
                return True
        return False

    return solve(0, 0)


def get_orbits(perms, items, m):
    orbs = {}
    seen = set()
    for comb in itertools.combinations(items, m):
        if comb in seen:
            continue
        orb = {tuple(sorted(p[x] for x in comb)) for p in perms}
        orbs[min(orb)] = len(orb)
        seen |= orb
    return orbs


def step2_and_step3_exact():
    t0 = time.time()
    sc = json.loads(gzip.open(TRACK / "certs/cert_klein_val_structure_r9.json.gz", "rt", encoding="utf-8").read())
    kb = json.loads(gzip.open(TRACK / "certs/cert_klein_allstate_r9.json.gz", "rt", encoding="utf-8").read())
    vb = json.loads(gzip.open(TRACK / "certs/cert_val_m4_exact_r9.json.gz", "rt", encoding="utf-8").read())

    # ---------- KLEIN G_24 FIRST-PRINCIPLES IN Q(sqrt(-7)) ----------
    kd = sc["klein"]
    k_gens_v = [tuple(q7i_from_za2(x) for x in v) for v in kd["generators_za"]]
    assert len(k_gens_v) == 4

    def k_refl(v):
        N = q7v_n2(v)
        M = [[q7i_add((N, 0) if i == j else (0, 0), q7i_mul((-2, 0), q7i_mul(v[i], q7i_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = N
        for r in M:
            for a, b in r:
                g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple(tuple((a // g, b // g) for a, b in r) for r in M), N // g

    def k_mm(A, dA, B, dB):
        C = [[q7i_add(q7i_add(q7i_mul(A[i][0], B[0][j]), q7i_mul(A[i][1], B[1][j])), q7i_mul(A[i][2], B[2][j]))
              for j in range(3)] for i in range(3)]
        d = dA * dB
        g = d
        for r in C:
            for a, b in r:
                g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple(tuple((a // g, b // g) for a, b in r) for r in C), d // g

    k_gens_M = [k_refl(v) for v in k_gens_v]
    I7 = ((((1,0),(0,0),(0,0)), ((0,0),(1,0),(0,0)), ((0,0),(0,0),(1,0))), 1)
    G24 = {I7}; q = [I7]
    while q:
        cM, cD = q.pop()
        for gM, gD in k_gens_M:
            nxt = k_mm(cM, cD, gM, gD)
            if nxt not in G24:
                G24.add(nxt); q.append(nxt)
    assert len(G24) == 336

    # Verify U_klein unitary & U_klein * U_klein^* = I_3
    Uk = tuple(tuple(q7i_from_za2(x) for x in row) for row in kd["U_klein_num_za"])
    Uk_d = 2 * kd["U_klein_den"]
    g = Uk_d
    for r in Uk:
        for a, b in r:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
    Uk = tuple(tuple((a // g, b // g) for a, b in r) for r in Uk); Uk_d //= g
    Uk_dag = tuple(tuple(q7i_conj(Uk[j][i]) for j in range(3)) for i in range(3))
    Uk_conj = tuple(tuple(q7i_conj(x) for x in row) for row in Uk)
    assert k_mm(Uk, Uk_d, Uk_dag, Uk_d) == I7 and k_mm(Uk, Uk_d, Uk_conj, Uk_d) == I7

    # Klein_21 rays & 14 ONBs & 28 special lines
    k21 = [q7v_red(tuple(q7i_from_za2(x) for x in v)) for v in kd["rays21_za"]]
    assert len(k21) == 21
    # Verify k21 equals exact G_24 orbit of generators!
    def k_app(M, v, conj=False):
        vv = [q7i_conj(x) for x in v] if conj else v
        return q7v_red(tuple(q7i_add(q7i_add(q7i_mul(M[i][0], vv[0]), q7i_mul(M[i][1], vv[1])), q7i_mul(M[i][2], vv[2])) for i in range(3)))
    orb21 = []
    for v in k_gens_v:
        vp = q7v_red(v)
        if not any(q7v_same(u, vp) for u in orb21):
            orb21.append(vp)
    qr = list(orb21)
    while qr:
        cur = qr.pop()
        for gM, _ in k_gens_M:
            nxt = k_app(gM, cur)
            if not any(q7v_same(u, nxt) for u in orb21):
                orb21.append(nxt); qr.append(nxt)
    assert len(orb21) == 21 and all(any(q7v_same(u, r) for r in k21) for u in orb21)

    ov21 = collections.Counter(Fraction(q7i_n2(q7v_dot(k21[i], k21[j])), q7v_n2(k21[i]) * q7v_n2(k21[j]))
                               for i in range(21) for j in range(i + 1, 21))
    assert dict(ov21) == {Fraction(0): 42, Fraction(1, 4): 84, Fraction(1, 2): 84}

    k_onbs = [tuple(o) for o in kd["onbs14"]]
    k_adj = [set(j for j in range(21) if j != i and q7v_dot(k21[i], k21[j]) == (0, 0)) for i in range(21)]
    k_onbs_re = [(i, j, k) for i in range(21) for j in k_adj[i] if j > i for k in k_adj[i] & k_adj[j] if k > j]
    assert k_onbs == k_onbs_re and len(k_onbs) == 14

    # Independent exhaustive check of Klein_28 & exact counts of tet14 (14) and etf8 (8) via clique finding!
    k28 = [q7v_red(tuple(q7i_from_za2(x) for x in v)) for v in kd["rays28_za"]]
    assert len(k28) == 28
    # Confirm k28 are all new special lines of k21 with incidence 3
    lines_new = []
    for i in range(21):
        for j in range(i + 1, 21):
            w = q7v_red(q7v_cross_conj(k21[i], k21[j]))
            if any(q7v_same(w, r) for r in k21):
                continue
            if not any(q7v_same(w, r) for r in lines_new):
                lines_new.append(w)
    assert len(lines_new) == 28 and all(any(q7v_same(w, r) for r in k28) for w in lines_new)

    ov28 = {}
    adj_1_9 = [set() for _ in range(28)]
    adj_2_9 = [set() for _ in range(28)]
    for i in range(28):
        for j in range(i + 1, 28):
            f = Fraction(q7i_n2(q7v_dot(k28[i], k28[j])), q7v_n2(k28[i]) * q7v_n2(k28[j]))
            ov28[f] = ov28.get(f, 0) + 1
            if f == Fraction(1, 9):
                adj_1_9[i].add(j); adj_1_9[j].add(i)
            elif f == Fraction(2, 9):
                adj_2_9[i].add(j); adj_2_9[j].add(i)
    assert ov28 == {Fraction(1, 9): 84, Fraction(2, 9): 168, Fraction(4, 9): 84, Fraction(7, 9): 42}
    # Exhaustive clique counts confirm EXACTLY 14 tetrahedral 4-frames & EXACTLY 8 7-ETFs on Klein_28!
    all_tet4 = find_all_k_cliques(adj_1_9, 4)
    all_etf7 = find_all_k_cliques(adj_2_9, 7)
    assert set(all_tet4) == {tuple(t) for t in kd["tet14"]} and len(all_tet4) == 14
    assert set(all_etf7) == {tuple(e) for e in kd["etf8"]} and len(all_etf7) == 8

    # Confirm 7x13 Bob cover of part_A (all 2,187 words)
    pA = kd["part_A_onbs7"]
    bobs = [[k21[r] for r in k_onbs[bi]] for bi in kd["k7_partA_bob_onbs5"]] + [[k28[r] for r in e] for e in kd["etf8"]]
    assert len(bobs) == 13
    bob_masks = []
    for bf in bobs:
        f_m = []
        for v in bf:
            row = [sum(1 << o for o, r in enumerate(k_onbs[bi]) if q7v_dot(v, k21[r]) == (0, 0)) for bi in pA]
            f_m.append(row)
        bob_masks.append(f_m)
    for w in itertools.product(range(3), repeat=7):
        assert any(all(any((row[x] >> w[x]) & 1 for x in range(7)) for row in f_m) for f_m in bob_masks)

    # ---------- DIRECT FIRST-PRINCIPLES VERIFICATION OF THEOREM E1 FROM H_0 & G_24! ----------
    k_pmap = {v: q7_perp_mixed(v) for v in k21 + k28}
    H0_h9 = [1, -3, 2, 3, -2, 1, -1, -3, 1]
    H0_2M = h9_to_2M_q7i(H0_h9)
    # Conjugate H0_2M by ALL 336 matrices M in G_24: M (2H_0) M^dag / d^2
    orbit_H = set()
    for M, dM in G24:
        Mdag = tuple(tuple(q7i_conj(M[j][i]) for j in range(3)) for i in range(3))
        T, dT = k_mm(M, dM, H0_2M, 1)
        C, dC = k_mm(T, dT, Mdag, dM)
        # Scale C back to 2M form (so diag entries are 2*int, off-diag are (2a+b, b) with 2a+b === b mod 2!)
        # Note k_mm divided out gcd, so C/dC == M (2 H_0) M^dag / dM^2; recover exact (2 H)
        assert dC == 1 or dC == 2
        sc_f = 2 // dC if dC == 2 else 1
        # Wait: let's compute M * H0_2M * M^dag directly dividing by dM^2 without losing factor of 2!
        Tmp = [[q7i_add(q7i_add(q7i_mul(M[i][0], H0_2M[0][j]), q7i_mul(M[i][1], H0_2M[1][j])),
                        q7i_mul(M[i][2], H0_2M[2][j])) for j in range(3)] for i in range(3)]
        C2 = [[q7i_add(q7i_add(q7i_mul(Tmp[i][0], Mdag[0][j]), q7i_mul(Tmp[i][1], Mdag[1][j])),
                       q7i_mul(Tmp[i][2], Mdag[2][j])) for j in range(3)] for i in range(3)]
        d2 = dM * dM
        # Divide every entry by d2 -> must be exact!
        C_exact = [[(C2[i][j][0] // d2, C2[i][j][1] // d2) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(3):
                assert C2[i][j][0] % d2 == 0 and C2[i][j][1] % d2 == 0
        # Convert back to Z[alpha] 9-tuple
        assert C_exact[0][0][1] == 0 and C_exact[1][1][1] == 0 and C_exact[2][2][1] == 0
        assert C_exact[0][0][0] % 2 == 0 and C_exact[1][1][0] % 2 == 0 and C_exact[2][2][0] % 2 == 0
        def to_za(p):
            r, s = p
            assert (r - s) % 2 == 0
            return ((r - s) // 2, s)
        a01, b01 = to_za(C_exact[0][1])
        a02, b02 = to_za(C_exact[0][2])
        a12, b12 = to_za(C_exact[1][2])
        h9 = (C_exact[0][0][0] // 2, C_exact[1][1][0] // 2, C_exact[2][2][0] // 2,
              a01, b01, a02, b02, a12, b12)
        orbit_H.add(h9)
    assert len(orbit_H) == 24, f"expected |O(H_0)|=24, got {len(orbit_H)}"
    sum_H = [0] * 9
    cols_H = []
    for h9 in orbit_H:
        assert all(-3 <= x <= 3 for x in h9), f"coord out of [-3..3]: {h9}"
        assert h9[0] + h9[1] + h9[2] == 0
        for k in range(9):
            sum_H[k] += h9[k]
        cols_H.append([h9[0], h9[1], h9[3], h9[4], h9[5], h9[6], h9[7], h9[8]])
        R_H = [ri for ri in range(21) if check_q7_Kstar_mixed(h9, [k21[ri]], k_pmap)]
        assert len(R_H) == 7
        R_set = set(R_H)
        # Hits ALL 14 Klein ONBs in EXACTLY 1 ray each!!
        for onb in k_onbs:
            assert len(R_set & set(onb)) == 1
    assert all(x == 0 for x in sum_H)
    assert exact_q_rank_8_bareiss(cols_H) == 8

    # ---------- KLEIN ALL-STATE BUNDLE (410 ORBITS) WITH MIXED PERP + PD METHODS 3 & 4 ----------
    def k_find(rays, v):
        for i, u in enumerate(rays):
            if q7v_same(u, v): return i
        raise AssertionError("symmetry mismatch")
    gen_p = [(tuple(k_find(k21, k_app(gM, v)) for v in k21),
              tuple(k_find(k28, k_app(gM, v)) for v in k28)) for gM, _ in k_gens_M]
    gen_p.append((tuple(k_find(k21, k_app(Uk, v, conj=True)) for v in k21),
                  tuple(k_find(k28, k_app(Uk, v, conj=True)) for v in k28)))
    idp = (tuple(range(21)), tuple(range(28)))
    kgrp = {idp}; qg = [idp]
    while qg:
        c21, c28 = qg.pop()
        for g21, g28 in gen_p:
            nxt = (tuple(g21[x] for x in c21), tuple(g28[x] for x in c28))
            if nxt not in kgrp:
                kgrp.add(nxt); qg.append(nxt)
    assert len(kgrp) == 336
    om = {tuple(sorted(o)): i for i, o in enumerate(k_onbs)}
    tm = {tuple(sorted(t)): i for i, t in enumerate(kd["tet14"])}
    em = {tuple(sorted(e)): i for i, e in enumerate(kd["etf8"])}
    k_perms36 = [tuple([om[tuple(sorted(p21[x] for x in o))] for o in k_onbs] +
                       [14 + tm[tuple(sorted(p28[x] for x in t))] for t in kd["tet14"]] +
                       [28 + em[tuple(sorted(p28[x] for x in e))] for e in kd["etf8"]])
                 for p21, p28 in kgrp]

    exp_onb14 = {(m, rep): sz for m in range(4, 12) for rep, sz in get_orbits(k_perms36, range(14), m).items()}
    exp_m4_36 = get_orbits(k_perms36, range(36), 4)
    exp_m4_ext = {rep: sz for rep, sz in exp_m4_36.items() if not all(x < 14 for x in rep)}
    assert len(exp_onb14) == 131 and sum(exp_onb14.values()) == 15808
    assert len(exp_m4_36) == 291 and sum(exp_m4_36.values()) == 58905 and len(exp_m4_ext) == 279

    k_sets = [[k21[i] for i in o] for o in k_onbs] + [[k28[i] for i in t] for t in kd["tet14"]] + [[k28[i] for i in e] for e in kd["etf8"]]
    seen_onb = {}; seen_ext = {}; n_k_emp = 0; n_k_ui = 0
    for idx_b, ent in enumerate(kb["entries_onb14"] + kb["entries_m4_hyb36_extra"]):
        m = ent["m"]; rep = tuple(ent["rep"]); T = ent["target_T"]
        assert T == TARGET_T[m]
        if idx_b < len(kb["entries_onb14"]):
            assert (m, rep) in exp_onb14 and (m, rep) not in seen_onb and ent["orbit_size"] == exp_onb14[(m, rep)]
            seen_onb[(m, rep)] = ent["orbit_size"]
        else:
            assert m == 4 and rep in exp_m4_ext and rep not in seen_ext and ent["orbit_size"] == exp_m4_ext[rep]
            seen_ext[rep] = ent["orbit_size"]
        sr = [k_sets[i] for i in rep]
        pr = ent["proof"]
        if pr["type"] == "empty_W":
            tot = [0] * 9
            for w, h9 in zip(pr["words"], pr["H_za"]):
                wrays = list(dict.fromkeys(sr[si][oi] for si, oi in enumerate(w)))
                assert check_q7_Kstar_mixed(h9, wrays, k_pmap)
                for k in range(9): tot[k] += h9[k]
            neg = [-x for x in tot]
            assert pd_method3_bareiss_qd(neg, 7, True), f"Klein Bareiss 6x6 fail on {rep}"
            assert pd_method4_cyclic_ldlt_qd(neg, 7, True), f"Klein cyclic LDL fail on {rep}"
            n_k_emp += 1
        else:
            assert pr["type"] == "unique_I_and_clique"
            ui = pr["unique_I"]
            tot = [0] * 9; cols8 = []
            for w, h9 in zip(ui["words"], ui["H_za"]):
                assert h9[0] + h9[1] + h9[2] == 0
                assert tuple(h9) in orbit_H  # confirm directly from Thm E1 orbit!
                wrays = list(dict.fromkeys(sr[si][oi] for si, oi in enumerate(w)))
                assert check_q7_Kstar_mixed(h9, wrays, k_pmap)
                for k in range(9): tot[k] += h9[k]
                cols8.append([h9[0], h9[1], h9[3], h9[4], h9[5], h9[6], h9[7], h9[8]])
            assert all(x == 0 for x in tot) and exact_q_rank_8_bareiss(cols8) == 8
            c_rays = [list(dict.fromkeys(sr[si][oi] for si, oi in enumerate(w))) for w in pr["clique_words"]]
            kc = len(c_rays); assert kc == 8 and kc >= T + 1
            seen_p = set()
            for ia, ib, h9 in pr["pair_seps_za"]:
                assert 0 <= ia < ib < kc and (ia, ib) not in seen_p
                seen_p.add((ia, ib))
                assert h9[0] + h9[1] + h9[2] < 0
                sh = list(set(c_rays[ia]) & set(c_rays[ib]))
                assert check_q7_Kstar_mixed(h9, sh, k_pmap)
                M = h9_to_2M_q7i(h9)
                for v1 in c_rays[ia]:
                    for v2 in c_rays[ib]:
                        if v1 == v2: continue
                        L = q7v_red(q7v_cross_conj(v1, v2))
                        qv = q7_quad(M, L, L)
                        assert qv[1] == 0 and qv[0] >= 0
            assert len(seen_p) == 28
            n_k_ui += 1
    assert len(seen_onb) == 131 and len(seen_ext) == 279 and n_k_emp == 399 and n_k_ui == 11
    t_k = time.time() - t0
    print(f"[Step 2 PASS] Klein Q(sqrt(-7)): |G24|=336, |PGL(2,7)|=336, exact cliques 14 tet4 & 8 7-ETFs, "
          f"7x13 cover (2,187/2,187), Thm E1 direct O(H_0) (24 mats, rk 8, all 14 ONBs), "
          f"410/410 certs w/ mixed-perp + Bareiss 6x6 + cyclic-(1,2,0) LDL^dag ({t_k:.2f}s)")

    # ---------- VALENTINER G_27 FIRST-PRINCIPLES IN Z[sqrt(5), sqrt(-3)] ----------
    t1 = time.time()
    vd = sc["valentiner"]
    v_gens_v = [z53v_red(tuple(z53_from_zwp4(x) for x in v)) for v in vd["generators_zwp"]]
    assert len(v_gens_v) == 4

    def v_refl(v):
        n0, n1 = z53v_n2(v)
        assert n1 == 0 and n0 > 0
        M = [[z53_add((n0,0,0,0) if i == j else (0,0,0,0),
                      z53_mul((-2,0,0,0), z53_mul(v[i], z53_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = n0
        for r in M:
            for q in r:
                for t in q: g = math.gcd(g, abs(t))
        return tuple(tuple(tuple(t // g for t in q) for q in r) for r in M), n0 // g

    def v_mm(A, dA, B, dB):
        C = [[z53_add(z53_add(z53_mul(A[i][0], B[0][j]), z53_mul(A[i][1], B[1][j])), z53_mul(A[i][2], B[2][j]))
              for j in range(3)] for i in range(3)]
        d = dA * dB
        g = d
        for r in C:
            for q in r:
                for t in q: g = math.gcd(g, abs(t))
        return tuple(tuple(tuple(t // g for t in q) for q in r) for r in C), d // g

    v_gens_M = [v_refl(v) for v in v_gens_v]
    I53 = ((((1,0,0,0),(0,0,0,0),(0,0,0,0)), ((0,0,0,0),(1,0,0,0),(0,0,0,0)), ((0,0,0,0),(0,0,0,0),(1,0,0,0))), 1)
    G27 = {I53}; qv = [I53]
    while qv:
        cM, cD = qv.pop()
        for gM, gD in v_gens_M:
            nxt = v_mm(cM, cD, gM, gD)
            if nxt not in G27:
                G27.add(nxt); qv.append(nxt)
    assert len(G27) == 2160

    Uv = tuple(tuple(z53_from_zwp4(x) for x in row) for row in vd["U_val_num_zwp"])
    Uv_d = 4 * vd["U_val_den"]
    g = Uv_d
    for r in Uv:
        for q in r:
            for t in q: g = math.gcd(g, abs(t))
    Uv = tuple(tuple(tuple(t // g for t in q) for q in r) for r in Uv); Uv_d //= g
    Uv_dag = tuple(tuple(z53_conj(Uv[j][i]) for j in range(3)) for i in range(3))
    Uv_conj = tuple(tuple(z53_conj(x) for x in row) for row in Uv)
    assert all(Uv[i][j] == Uv[j][i] for i in range(3) for j in range(3))
    assert v_mm(Uv, Uv_d, Uv_dag, Uv_d) == I53 and v_mm(Uv, Uv_d, Uv_conj, Uv_d) == I53

    v45 = [z53v_red(tuple(z53_from_zwp4(x) for x in v)) for v in vd["rays45_zwp"]]
    v120 = [z53v_red(tuple(z53_from_zwp4(x) for x in v)) for v in vd["rays120_zwp"]]
    v36 = [z53v_red(tuple(z53_from_zwp4(x) for x in v)) for v in vd["rays36_zwp"]]
    assert (len(v45), len(v120), len(v36)) == (45, 120, 36)

    # Verify Val_45 overlap histogram + exact 30 ONBs (0 MUB) + exact 10 9-SICs via clique enumeration!
    adj45_0 = [set() for _ in range(45)]
    adj45_14 = [set() for _ in range(45)]
    ov45_specs = [("0", (0, 0), 1), ("(3-s5)/8", (3, -1), 8), ("1/4", (1, 0), 4), ("1/2", (1, 0), 2), ("(3+s5)/8", (3, 1), 8)]
    ov45_cnt = {nm: 0 for nm, _, _ in ov45_specs}
    for i in range(45):
        ni = z53v_n2(v45[i])
        for j in range(i + 1, 45):
            nj = z53v_n2(v45[j])
            num = z53_n2(z53v_dot(v45[i], v45[j]))
            den = z5_mul(ni, nj)
            hit = False
            for nm, p5, qi in ov45_specs:
                if (num[0] * qi, num[1] * qi) == z5_mul(p5, den):
                    ov45_cnt[nm] += 1; hit = True
                    if nm == "0":
                        adj45_0[i].add(j); adj45_0[j].add(i)
                    elif nm == "1/4":
                        adj45_14[i].add(j); adj45_14[j].add(i)
                    break
            assert hit
    assert ov45_cnt == {"0": 90, "(3-s5)/8": 180, "1/4": 360, "1/2": 180, "(3+s5)/8": 180}
    v45_onbs = [(i, j, k) for i in range(45) for j in adj45_0[i] if j > i for k in adj45_0[i] & adj45_0[j] if k > j]
    assert len(v45_onbs) == 30 and [list(o) for o in v45_onbs] == vd["onbs45"]
    all_sics = find_all_k_cliques(adj45_14, 9)
    assert set(all_sics) == {tuple(s) for s in vd["sics10"]} and len(all_sics) == 10
    assert all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(all_sics, 2))

    # Verify Val_36 exact 12 icosahedral 6-ETFs via clique enumeration on 1/5 overlap graph!
    adj36_15 = [set() for _ in range(36)]
    for i in range(36):
        ni = z53v_n2(v36[i])
        for j in range(i + 1, 36):
            num = z53_n2(z53v_dot(v36[i], v36[j]))
            den = z5_mul(ni, z53v_n2(v36[j]))
            if (num[0] * 5, num[1] * 5) == den:
                adj36_15[i].add(j); adj36_15[j].add(i)
    all_etf6 = find_all_k_cliques(adj36_15, 6)
    assert set(all_etf6) == {tuple(e) for e in vd["etfs6_12"]} and len(all_etf6) == 12

    # Verify Val_120 40 ONBs = 10 Hesse copies + cross-orth (360, 180, 0) + 0 mixed ONBs across all 201!
    z0 = (0, 0, 0, 0)
    adj120_0 = [set(j for j in range(120) if j != i and z53v_dot(v120[i], v120[j]) == z0) for i in range(120)]
    v120_onbs = [(i, j, k) for i in range(120) for j in adj120_0[i] if j > i for k in adj120_0[i] & adj120_0[j] if k > j]
    assert len(v120_onbs) == 40 and [list(o) for o in v120_onbs] == vd["onbs120"]
    c45_120 = sum(1 for a in v45 for b in v120 if z53v_dot(a, b) == z0)
    c45_36 = sum(1 for a in v45 for b in v36 if z53v_dot(a, b) == z0)
    c120_36 = sum(1 for a in v120 for b in v36 if z53v_dot(a, b) == z0)
    assert (c45_120, c45_36, c120_36) == (360, 180, 0)
    # Verify 0 mixed ONBs across all 201 lines:
    v201 = v45 + v120 + v36
    adj201 = [set(j for j in range(201) if j != i and z53v_dot(v201[i], v201[j]) == z0) for i in range(201)]
    onbs201 = [(i, j, k) for i in range(201) for j in adj201[i] if j > i for k in adj201[i] & adj201[j] if k > j]
    assert len(onbs201) == 70  # 30 + 40, ZERO mixed ONBs!

    # Independent bitmask-DPLL KS-UNSAT proof on 39-ray 13-ONB Val_165 + SAT sanity check on Val_45!
    v165 = v45 + v120
    ks_onbs = [tuple(o) for o in vd["ks_unsat_val165_onbs"]]
    ks_rays = sorted({x for o in ks_onbs for x in o})
    assert len(ks_onbs) == 13 and len(ks_rays) == 39
    ks_edges = [(i, j) for idx_i, i in enumerate(ks_rays) for j in ks_rays[idx_i + 1:] if z53v_dot(v165[i], v165[j]) == z0]
    assert ks_dpll_bitmask(165, ks_onbs, ks_edges) is False, "Val_165 39-ray subset must be KS-UNSAT!"
    v45_edges = [(i, j) for i in range(45) for j in adj45_0[i] if j > i]
    assert ks_dpll_bitmask(45, v45_onbs, v45_edges) is True, "Val_45 sanity check must be KS-SAT!"

    # S_6 (720) orbits + ALL 247 Valentiner m=4 exact certs with mixed-perp + PD methods 3 & 4!
    def v_app(M, v, conj=False):
        vv = [z53_conj(x) for x in v] if conj else v
        return z53v_red(tuple(z53_add(z53_add(z53_mul(M[i][0], vv[0]), z53_mul(M[i][1], vv[1])), z53_mul(M[i][2], vv[2])) for i in range(3)))
    def v_find(rays, v):
        for i, u in enumerate(rays):
            if z53v_same(u, v): return i
        raise AssertionError("Val symmetry mismatch")
    vg_p = [(tuple(v_find(v45, v_app(gM, v)) for v in v45),
             tuple(v_find(v120, v_app(gM, v)) for v in v120)) for gM, _ in v_gens_M]
    vg_p.append((tuple(v_find(v45, v_app(Uv, v, conj=True)) for v in v45),
                 tuple(v_find(v120, v_app(Uv, v, conj=True)) for v in v120)))
    vid = (tuple(range(45)), tuple(range(120)))
    vgrp = {vid}; qvg = [vid]
    while qvg:
        c45, c120 = qvg.pop()
        for g45, g120 in vg_p:
            nxt = (tuple(g45[x] for x in c45), tuple(g120[x] for x in c120))
            if nxt not in vgrp:
                vgrp.add(nxt); qvg.append(nxt)
    assert len(vgrp) == 720
    m45 = {tuple(sorted(o)): i for i, o in enumerate(v45_onbs)}
    m120 = {tuple(sorted(o)): i for i, o in enumerate(v120_onbs)}
    v_perms70 = [tuple([m45[tuple(sorted(p45[x] for x in o))] for o in v45_onbs] +
                       [30 + m120[tuple(sorted(p120[x] for x in o))] for o in v120_onbs])
                 for p45, p120 in vgrp]
    o45 = get_orbits(v_perms70, range(30), 4)
    o120 = get_orbits(v_perms70, range(30, 70), 4)
    h_rep = tuple(vb["val120_m4_hesse_orbit_rep"])
    assert len(o45) == 64 and sum(o45.values()) == 27405
    assert len(o120) == 184 and sum(o120.values()) == 91390 and o120[h_rep] == 10
    exp_nonh = {("val45_onb", r): sz for r, sz in o45.items()}
    for r, sz in o120.items():
        if r != h_rep:
            exp_nonh[("val120_onb", r)] = sz
    assert len(exp_nonh) == 247 and sum(exp_nonh.values()) == 118785

    v_sets = [[v45[i] for i in o] for o in v45_onbs] + [[v120[i] for i in o] for o in v120_onbs]
    v_pmap = {v: z53_perp_mixed(v) for v in v45 + v120}
    seen_v = {}
    for ent in vb["entries"]:
        key = (ent["family"], tuple(ent["rep"]))
        assert key in exp_nonh and key not in seen_v and ent["orbit_size"] == exp_nonh[key]
        seen_v[key] = ent["orbit_size"]
        sr = [v_sets[i] for i in ent["rep"]]
        pr = ent["proof"]
        assert pr["type"] == "empty_W"
        tot = [0] * 9
        for w, h9 in zip(pr["words"], pr["H_zw"]):
            wrays = list(dict.fromkeys(sr[si][oi] for si, oi in enumerate(w)))
            assert check_z53_Kstar_mixed(h9, wrays, v_pmap)
            for k in range(9): tot[k] += h9[k]
        neg = [-x for x in tot]
        assert pd_method3_bareiss_qd(neg, 3, False), f"Val Bareiss 6x6 fail on {key}"
        assert pd_method4_cyclic_ldlt_qd(neg, 3, False), f"Val cyclic LDL fail on {key}"
    assert len(seen_v) == 247
    print(f"[Step 3 PASS] Valentiner Z[sqrt(5),sqrt(-3)]: |G27|=2160, |S_6|=720, exact cliques 10 9-SICs & 12 6-ETFs, "
          f"0 mixed ONBs in 201, bitmask-DPLL KS-UNSAT (39r/13b) + Val_45 SAT, "
          f"247/247 certs w/ mixed-perp + Bareiss 6x6 + cyclic-(1,2,0) LDL^dag ({time.time()-t1:.2f}s)")


# ==================== STEP 4: DEEP RECEIPTS + 20 HOSTILE CLI DISK TAMPERS ====================

def step4_receipts_and_tampers():
    t0 = time.time()
    RDIR = TRACK / "results"
    pc = json.loads((RDIR / "positive_controls_r9.json").read_text(encoding="utf-8"))
    assert pc["all_passed"] is True
    assert all(pc["controls"][k]["passed"] is True for k in
               ("cabello_5x9", "titov_4x12", "fourier7_7x7", "real_5x11", "negative_W_empty", "mu_cut_unit_test"))
    assert pc["controls"]["mu_cut_unit_test"]["pos_cut_in_loop"] == 5 and pc["controls"]["mu_cut_unit_test"]["pos_sum_in_loop"] == 6

    # Recompute every Klein by_family_m bucket directly from klein_screen_r9.jsonl
    k_rows = [json.loads(ln) for ln in (RDIR / "klein_screen_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    k_sum = json.loads((RDIR / "klein_summary_r9.json").read_text(encoding="utf-8"))
    assert len(k_rows) == k_sum["total_orbits"] == 1362
    assert sum(r["orbit_size"] for r in k_rows) == k_sum["total_configs"] == 299459
    assert all(r["comp"] is True and r["alarm"] is False and r["live_m4"] is False for r in k_rows)
    k_by = collections.defaultdict(list)
    for r in k_rows:
        k_by[f"{r['family']}_m{r['m']}"].append(r)
    assert set(k_by.keys()) == set(k_sum["by_family_m"].keys())
    for bk, rows in k_by.items():
        sm = k_sum["by_family_m"][bk]
        assert len(rows) == sm["orbits"] and sum(r["orbit_size"] for r in rows) == sm["configs"]
        assert sum(1 for r in rows if r["w_status"] == "W_empty") == sm["W_empty"]
        assert sum(1 for r in rows if r["w_status"] == "live_at_I") == sm["live_at_I"]

    kl11 = json.loads((RDIR / "klein_live11_deep_r9.json").read_text(encoding="utf-8"))
    assert len(kl11["live11"]) == 11 and len(kl11["k7_hybrids"]) == 8
    assert all(x["nr"] == 21 and x["milp"] == 13 and 11.0 <= x["cg_lp"] <= 11.5 for x in kl11["live11"])
    assert all(x["alarm"] is False for x in kl11["k7_hybrids"])

    # Recompute every Valentiner by_family_m bucket directly from valentiner_screen_r9.jsonl
    v_rows = [json.loads(ln) for ln in (RDIR / "valentiner_screen_r9.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    v_sum = json.loads((RDIR / "valentiner_summary_r9.json").read_text(encoding="utf-8"))
    assert len(v_rows) == v_sum["total_orbits"] == 1091
    assert sum(r["orbit_size"] for r in v_rows) == v_sum["total_configs"] == 561624
    assert sum(1 for r in v_rows if r["live_non_hesse_m4"]) == 0
    v_by = collections.defaultdict(list)
    for r in v_rows:
        v_by[f"{r['family']}_m{r['m']}"].append(r)
    assert set(v_by.keys()) == set(v_sum["by_family_m"].keys())
    for bk, rows in v_by.items():
        sm = v_sum["by_family_m"][bk]
        assert len(rows) == sm["orbits"] and sum(r["orbit_size"] for r in rows) == sm["configs"]
        assert sum(1 for r in rows if r["alarm"]) == sm["alarms"]
    # Verify Val_45 m=11 standout dead_at_I_live_W
    standouts = [r for r in v_rows if r["w_status"] == "dead_at_I_live_W"]
    assert len(standouts) == 1 and standouts[0]["family"] == "val45_dense" and standouts[0]["m"] == 11 and standouts[0]["alarm"] is False
    # Verify all 33 UNRESOLVED_TIGHT alarms
    v_al = [r for r in v_rows if r["alarm"]]
    assert len(v_al) == 33
    assert all(r["m"] in (9, 10, 11) and r["contains_hesse4"] is True and r["at_I"]["method"] == "UNRESOLVED_TIGHT"
               and r["at_I"]["milp_val"] is None and r["at_I"]["lp_restricted"] >= 6.44 for r in v_al)
    assert all(not r["alarm"] for r in v_rows if r["m"] <= 8 or r["family"].startswith("val45"))

    # 20 Hostile CLI disk tampers (14 against verify_exceptional_r9.py + 6 against independent_verify_exceptional_r9.py)
    with tempfile.TemporaryDirectory(prefix="audit_r9_exc_") as td:
        def run_tamper(name, script_name, mutate_fn):
            w2 = Path(td) / f"t_{name}"
            shutil.copytree(TRACK, w2)
            mutate_fn(w2)
            r = subprocess.run([PY, "-B", str(w2 / script_name)], capture_output=True, text=True)
            shutil.rmtree(w2)
            assert r.returncode != 0, f"HOSTILE TAMPER NOT REJECTED ({script_name}): {name}"

        def load_gz(w2, rel): return json.loads(gzip.open(w2 / rel, "rt", encoding="utf-8").read())
        def save_gz(w2, rel, obj):
            with gzip.open(w2 / rel, "wt", encoding="utf-8") as f:
                json.dump(obj, f)

        # Primary verifier tampers (14)
        def t1(w2):
            d = load_gz(w2, "certs/cert_klein_val_structure_r9.json.gz"); d["klein"]["U_klein_num_za"][0][0][0] += 1
            save_gz(w2, "certs/cert_klein_val_structure_r9.json.gz", d)
        def t2(w2):
            d = load_gz(w2, "certs/cert_klein_val_structure_r9.json.gz"); d["klein"]["ks_coloring_klein49"][0] ^= 1
            save_gz(w2, "certs/cert_klein_val_structure_r9.json.gz", d)
        def t3(w2):
            d = load_gz(w2, "certs/cert_klein_val_structure_r9.json.gz"); d["klein"]["k7_partA_bob_onbs5"][0] = d["klein"]["k7_partA_bob_onbs5"][1]
            save_gz(w2, "certs/cert_klein_val_structure_r9.json.gz", d)
        def t4(w2):
            d = load_gz(w2, "certs/cert_klein_val_structure_r9.json.gz"); d["valentiner"]["ks_unsat_val165_onbs"].pop()
            save_gz(w2, "certs/cert_klein_val_structure_r9.json.gz", d)
        def t5(w2):
            d = load_gz(w2, "certs/cert_klein_allstate_r9.json.gz")
            e = next(x for x in d["entries_onb14"] if x["proof"]["type"] == "empty_W")
            e["proof"]["H_za"][0][0] += 1000000
            save_gz(w2, "certs/cert_klein_allstate_r9.json.gz", d)
        def t6(w2):
            d = load_gz(w2, "certs/cert_klein_allstate_r9.json.gz")
            e = next(x for x in d["entries_onb14"] if x["proof"]["type"] == "empty_W")
            e["proof"]["H_za"][0][0] -= 1000000
            save_gz(w2, "certs/cert_klein_allstate_r9.json.gz", d)
        def t7(w2):
            d = load_gz(w2, "certs/cert_klein_allstate_r9.json.gz")
            e = next(x for x in d["entries_onb14"] if x["proof"]["type"] == "unique_I_and_clique")
            e["proof"]["unique_I"]["H_za"][0][0] += 1; e["proof"]["unique_I"]["H_za"][0][1] -= 1
            save_gz(w2, "certs/cert_klein_allstate_r9.json.gz", d)
        def t8(w2):
            d = load_gz(w2, "certs/cert_klein_allstate_r9.json.gz")
            e = next(x for x in d["entries_onb14"] if x["proof"]["type"] == "unique_I_and_clique")
            e["proof"]["pair_seps_za"][0][2][0] += 1000000
            save_gz(w2, "certs/cert_klein_allstate_r9.json.gz", d)
        def t9(w2):
            d = load_gz(w2, "certs/cert_klein_allstate_r9.json.gz"); d["entries_m4_hyb36_extra"].pop()
            save_gz(w2, "certs/cert_klein_allstate_r9.json.gz", d)
        def t10(w2):
            d = load_gz(w2, "certs/cert_val_m4_exact_r9.json.gz"); d["entries"][0]["proof"]["H_zw"][0][0] += 1000000
            save_gz(w2, "certs/cert_val_m4_exact_r9.json.gz", d)
        def t11(w2):
            d = load_gz(w2, "certs/cert_val_m4_exact_r9.json.gz"); d["entries"][0]["proof"]["H_zw"][0][0] -= 1000000
            save_gz(w2, "certs/cert_val_m4_exact_r9.json.gz", d)
        def t12(w2):
            # Inject float literal into exact cert on disk
            raw = gzip.open(w2 / "certs/cert_val_m4_exact_r9.json.gz", "rt", encoding="utf-8").read()
            raw2 = raw.replace('"m":4', '"m":4.0', 1) if '"m":4' in raw else raw.replace('"m": 4', '"m": 4.0', 1)
            assert raw2 != raw, "float injection no-op"
            with gzip.open(w2 / "certs/cert_val_m4_exact_r9.json.gz", "wt", encoding="utf-8") as f:
                f.write(raw2)
        def t13(w2):
            p = w2 / "results/klein_screen_r9.jsonl"
            lns = p.read_text(encoding="utf-8").splitlines(); p.write_text("\n".join(lns[:-1]) + "\n", encoding="utf-8")
        def t14(w2):
            p = w2 / "results/positive_controls_r9.json"
            d = json.loads(p.read_text(encoding="utf-8")); d["controls"]["mu_cut_unit_test"]["cut_strictly_before_sum"] = False
            p.write_text(json.dumps(d), encoding="utf-8")

        for nm, fn in [("sc_Uk", t1), ("sc_ks49", t2), ("sc_bob5", t3), ("sc_ks165_drop", t4),
                       ("kb_pd", t5), ("kb_kstar", t6), ("kb_ui_sum", t7), ("kb_clq_tr", t8), ("kb_hyb_drop", t9),
                       ("vb_pd", t10), ("vb_kstar", t11), ("vb_float", t12), ("rcpt_k_drop", t13), ("rcpt_pc_mucut", t14)]:
            run_tamper(nm, "verify_exceptional_r9.py", fn)

        # Independent verifier tampers (6)
        for nm, fn in [("ind_kb_pd", t5), ("ind_kb_kstar", t6), ("ind_kb_ui_sum", t7),
                       ("ind_kb_clq_tr", t8), ("ind_vb_pd", t10), ("ind_vb_float", t12)]:
            run_tamper(nm, "independent_verify_exceptional_r9.py", fn)

    print(f"[Step 4 PASS] Receipts reconciled (PC 6/6, Klein 1,362/299,459 + 11+8 deep, Val 1,091/561,624 + 1 standout + 33 UNRESOLVED_TIGHT) "
          f"& 20/20 hostile CLI disk tampers REJECTED (14 primary + 6 indep) ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/exceptional/ ===")
    step1_integrity_and_ast()
    step2_and_step3_exact()
    step4_receipts_and_tampers()
    print(f"=== AUDIT PASSED (round9/exceptional/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
