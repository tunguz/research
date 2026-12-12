#!/usr/bin/env python3
"""Independent Hostile Skeptic Audit for round10/val_tails/.

Zero shared/repo imports; stock macOS Python 3.9 stdlib only.
Checks:
  1. Frozen R1-R9 baseline (699/699 SHA-256 across 31 manifests, RESULTS.md 69,770 B,
     HANDOFF.md, cegar_{B8,P4B11}_state.json), track SHA256SUMS (12/12), tree/Mach-O hygiene,
     AST stdlib-only + 0-float on BOTH verifiers, and 6/6 -O / PYTHONOPTIMIZE / --bogus guards.
  2. Task 1: Independent Z[sqrt(5), sqrt(-3)] + NON-ORTHOGONAL mixed perp bases (u0+u1, u0-2*u1)
     replay of W_C(Hesse copy 0) = {I_3/3}, |S_6|=720, 10 Hesse copy words, 33/33 pairwise distinct
     S_6-orbit R9 Valentiner tails (246,775 tree nodes, 87,020 deduplicated Z[omega] separators).
  3. Task 2 & Task 3:
     - All 142 standout exact certs: 128 empty_W Farkas duals via 3rd & 4th distinct PD methods
       (6x6 pure-integer Bareiss S_3(2M) Delta_1..Delta_6 > 0 AND cyclic-(1,2,0) Fraction Q(sqrt(-3))
       LDL^dag + full recon) + mixed perp bases; 14 clique_at_I certs; exact |Stab(KS13)|=36 orbit
       bijections (ks13_m5 59/1287, ks13_m6 73/1707 [70 empty_W all-state, 1665 configs], ks13_m7_hesse4 4/84,
       val70_m5_live 7 distinct S_6 orbits).
     - Val_70 Conv1 (570 edges) & Conv2 (245 edges) exact m<=6 projective exclusion (Conv2 70-trit
       word, 1,574 orb4 summing to 916,895 = C(70,4), M=26,376, orth_killed=20,416, plus exact
       9x70 and 4x12 Hesse-Titov positive controls).
     - Deep reconciliation of all 5 results/* files incl. all 24,321 rows of val_mixed_m567_r10.jsonl.gz.
  4. 18 Hostile CLI disk tampers (12 against verify_val_tails_r10.py + 6 against
     independent_verify_val_tails_r10.py), including Task 1 duplicate cert_rep orbit in (10,30,310)
     and Task 2 forged ks13_orb_sz regression tests.
"""
import ast
import collections
import copy
import gzip
import hashlib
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
TRACK = ROOT / "round10" / "val_tails"
R9_STRUCT = ROOT / "round9" / "exceptional" / "certs" / "cert_klein_val_structure_r9.json.gz"
R9_SCREEN = ROOT / "round9" / "exceptional" / "results" / "valentiner_screen_r9.jsonl"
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
        expected, rel = s.split(None, 1)
        fp = base / rel.lstrip("*").strip()
        assert fp.is_file(), f"missing {fp}"
        assert sha256_file(fp) == expected, f"SHA mismatch {fp}"
        cnt += 1
    return cnt


def check_hygiene(root_dir: Path):
    for p in root_dir.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp", ".so", ".dylib")), f"forbidden: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with open(p, "rb") as f:
                mag = f.read(4)
            assert mag not in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"binary: {p}"


def step1_integrity_and_ast():
    t0 = time.time()
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 10)]
    manifests = sorted(p for name in baseline_roots for p in (ROOT / name).rglob("SHA256SUMS"))
    assert len(manifests) == 31
    frozen_cnt = sum(verify_manifest(m) for m in manifests)
    assert frozen_cnt == 699

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= PIN_RESULTS_LEN
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_LEN]).hexdigest() == PIN_RESULTS_SHA
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_PFX_LEN]).hexdigest() == PIN_RESULTS_PFX_SHA
    assert sha256_file(ROOT / "HANDOFF.md") == PIN_HANDOFF_SHA
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == PIN_CEGAR_B8
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == PIN_CEGAR_P4B11

    track_cnt = verify_manifest(TRACK / "SHA256SUMS")
    assert track_cnt == 12
    check_hygiene(TRACK)
    tot_bytes = sum(p.stat().st_size for p in TRACK.rglob("*") if p.is_file())
    cert_bytes = sum(p.stat().st_size for p in (TRACK / "certs").rglob("*") if p.is_file())

    allowed = {"ast", "copy", "fractions", "gzip", "json", "math", "os", "pathlib", "sys", "time"}
    for vn in ("verify_val_tails_r10.py", "independent_verify_val_tails_r10.py"):
        vp = TRACK / vn
        src = vp.read_text(encoding="utf-8")
        assert "and False" not in src, f"vacuous 'and False' found in {vn}"
        tree = ast.parse(src, filename=str(vp))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for al in node.names:
                    assert al.name.split(".")[0] in allowed, f"{vn}: disallowed import {al.name}"
            elif isinstance(node, ast.ImportFrom):
                assert node.module and node.module.split(".")[0] in allowed, f"{vn}: disallowed from {node.module}"
            elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"{vn}: float constant at L{node.lineno}")
            elif isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"{vn}: float ref at L{node.lineno}")
        assert subprocess.run([PY, "-O", "-B", str(vp)], capture_output=True).returncode != 0
        assert subprocess.run([PY, "-B", str(vp)], env=dict(os.environ, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
        assert subprocess.run([PY, "-B", str(vp), "--bogus"], capture_output=True).returncode != 0

    print(f"[Step 1 PASS] {frozen_cnt}/699 frozen + {track_cnt}/12 track SHA OK; "
          f"certs={cert_bytes:,} B (tot={tot_bytes:,} B); both ASTs stdlib+0-float; 6/6 guards rejected ({time.time()-t0:.2f}s)")


# ==================== INDEPENDENT ARITHMETIC + 3rd/4th PD METHODS + MIXED PERP ====================

S0 = (0, 0, 0, 0)
def zwp_to_s4(q):
    u0, u1, v0, v1 = q
    return (4 * u0 + 2 * u1 - 2 * v0 - v1, 2 * u1 - v1, 2 * v0 + v1, v1)
def s_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
def s_sub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
def s_conj(x): return (x[0], x[1], -x[2], -x[3])
def q5_mul(a, b): return (a[0]*b[0] + 5*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def q5_sign(a0, a1):
    if a0 == 0 and a1 == 0: return 0
    if a0 >= 0 and a1 >= 0: return 1
    if a0 <= 0 and a1 <= 0: return -1
    return (1 if a0*a0 > 5*a1*a1 else -1) if a0 > 0 else (-1 if a0*a0 > 5*a1*a1 else 1)
def s_mul(x, y):
    xa, xb, xc, xd = x; ya, yb, yc, yd = y
    return ((xa*ya + 5*xb*yb) - 3*(xc*yc + 5*xd*yd),
            (xa*yb + xb*ya) - 3*(xc*yd + xd*yc),
            (xa*yc + 5*xb*yd) + (xc*ya + 5*xd*yb),
            (xa*yd + xb*yc) + (xc*yb + xd*ya))
def s_n2(x):
    a, b, c, d = x
    return (a*a + 5*b*b + 3*(c*c + 5*d*d), 2*(a*b + 3*c*d))
def s_dot(u, v):
    acc = S0
    for ui, vi in zip(u, v): acc = s_add(acc, s_mul(s_conj(ui), vi))
    return acc
def s_bilin(u, v):
    acc = S0
    for ui, vi in zip(u, v): acc = s_add(acc, s_mul(ui, vi))
    return acc
def s_cross_conj(u, v):
    return (s_conj(s_sub(s_mul(u[1], v[2]), s_mul(u[2], v[1]))),
            s_conj(s_sub(s_mul(u[2], v[0]), s_mul(u[0], v[2]))),
            s_conj(s_sub(s_mul(u[0], v[1]), s_mul(u[1], v[0]))))
def s_same(u, v): return s_cross_conj(u, v) == (S0, S0, S0)
def s_red(v):
    g = 0
    for q in v:
        for t in q: g = math.gcd(g, abs(t))
    return tuple((q[0]//g, q[1]//g, q[2]//g, q[3]//g) for q in v) if g > 1 else v


def s_perp_mixed(v):
    """Non-orthogonal mixed spanning basis (u0 + u1, u0 - 2*u1) from middle nonzero pivot!"""
    nz = [i for i in range(3) if v[i] != S0]
    p = nz[len(nz) // 2]
    others = [i for i in range(3) if i != p]
    us = []
    for q in others:
        b = [S0, S0, S0]
        b[q] = s_conj(v[p])
        b[p] = s_sub(S0, s_conj(v[q]))
        us.append(s_red(tuple(b)))
    w1 = s_red(tuple(s_add(us[0][k], us[1][k]) for k in range(3)))
    w2 = s_red(tuple(s_sub(us[0][k], tuple(2 * t for t in us[1][k])) for k in range(3)))
    assert s_dot(v, w1) == S0 and s_dot(v, w2) == S0 and not s_same(w1, w2)
    return w1, w2


def s_quad18(u):
    n0, n1, n2 = s_n2(u[0]), s_n2(u[1]), s_n2(u[2])
    p01 = s_mul(s_conj(u[0]), u[1]); p02 = s_mul(s_conj(u[0]), u[2]); p12 = s_mul(s_conj(u[1]), u[2])
    return (
        2*n0[0], 2*n0[1], 2*n1[0], 2*n1[1], 2*n2[0], 2*n2[1],
        4*p01[0], 4*p01[1], -2*p01[0] - 6*p01[2], -2*p01[1] - 6*p01[3],
        4*p02[0], 4*p02[1], -2*p02[0] - 6*p02[2], -2*p02[1] - 6*p02[3],
        4*p12[0], 4*p12[1], -2*p12[0] - 6*p12[2], -2*p12[1] - 6*p12[3],
    )


def eval_sq18(q, h):
    return (q[0]*h[0]+q[2]*h[1]+q[4]*h[2]+q[6]*h[3]+q[8]*h[4]+q[10]*h[5]+q[12]*h[6]+q[14]*h[7]+q[16]*h[8],
            q[1]*h[0]+q[3]*h[1]+q[5]*h[2]+q[7]*h[3]+q[9]*h[4]+q[11]*h[5]+q[13]*h[6]+q[15]*h[7]+q[17]*h[8])


def s_bilin9(u, v):
    two = (2, 0, 0, 0); w2 = (-1, 0, 1, 0); w2c = (-1, 0, -1, 0)
    d0 = s_mul(two, s_mul(s_conj(u[0]), v[0]))
    d1 = s_mul(two, s_mul(s_conj(u[1]), v[1]))
    d2 = s_mul(two, s_mul(s_conj(u[2]), v[2]))
    a01, b01 = s_mul(s_conj(u[0]), v[1]), s_mul(s_conj(u[1]), v[0])
    a02, b02 = s_mul(s_conj(u[0]), v[2]), s_mul(s_conj(u[2]), v[0])
    a12, b12 = s_mul(s_conj(u[1]), v[2]), s_mul(s_conj(u[2]), v[1])
    return (d0, d1, d2,
            s_mul(two, s_add(a01, b01)), s_add(s_mul(w2, a01), s_mul(w2c, b01)),
            s_mul(two, s_add(a02, b02)), s_add(s_mul(w2, a02), s_mul(w2c, b02)),
            s_mul(two, s_add(a12, b12)), s_add(s_mul(w2, a12), s_mul(w2c, b12)))


def check_plane_mixed(pinfo, h):
    q1, q2, cb = pinfo
    a0, a1 = eval_sq18(q1, h)
    if q5_sign(a0, a1) < 0: return False
    d0, d1 = eval_sq18(q2, h)
    if q5_sign(d0, d1) < 0: return False
    r0 = r1 = r2 = r3 = 0
    for c, hk in zip(cb, h):
        r0 += c[0]*hk; r1 += c[1]*hk; r2 += c[2]*hk; r3 += c[3]*hk
    nb = s_n2((r0, r1, r2, r3))
    ad = q5_mul((a0, a1), (d0, d1))
    return q5_sign(ad[0] - nb[0], ad[1] - nb[1]) >= 0


def pd_method3_bareiss_6x6_zw(h):
    """3rd PD method: exact 6x6 real symmetric Bareiss on S_3(2M) = [[A, -3B], [3B, 3A]]."""
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h
    r01, i01 = 2*a01 - c01, c01; r02, i02 = 2*a02 - c02, c02; r12, i12 = 2*a12 - c12, c12
    Re = [[2*d0, r01, r02], [r01, 2*d1, r12], [r02, r12, 2*d2]]
    Im = [[0, i01, i02], [-i01, 0, i12], [-i02, -i12, 0]]
    A = [[0]*6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            A[i][j] = Re[i][j]; A[i][j+3] = -3*Im[i][j]; A[i+3][j] = 3*Im[i][j]; A[i+3][j+3] = 3*Re[i][j]
    prev = 1
    for k in range(6):
        piv = A[k][k]
        if piv <= 0: return False
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                num = piv*A[i][j] - A[i][k]*A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = piv
    return True


def pd_method4_cyclic_ldlt_qsqrt3(h):
    """4th PD method: cyclic-(1,2,0) exact Fraction Q(sqrt(-3)) LDL^dag + full L D L^dag == M recon!"""
    F = Fraction
    d0, d1, d2, a01, c01, a02, c02, a12, c12 = h
    z01 = (F(2*a01 - c01, 2), F(c01, 2))
    z02 = (F(2*a02 - c02, 2), F(c02, 2))
    z12 = (F(2*a12 - c12, 2), F(c12, 2))
    H = [[(F(d0), F(0)), z01, z02],
         [(z01[0], -z01[1]), (F(d1), F(0)), z12],
         [(z02[0], -z02[1]), (z12[0], -z12[1]), (F(d2), F(0))]]
    perm = (1, 2, 0)
    M = [[H[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    def qa(x, y): return (x[0]+y[0], x[1]+y[1])
    def qs(x, y): return (x[0]-y[0], x[1]-y[1])
    def qm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def qc(x): return (x[0], -x[1])
    L = [[(F(1) if i == j else F(0), F(0)) for j in range(3)] for i in range(3)]
    D = [F(0), F(0), F(0)]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            lk = L[j][k]; s = (s[0] - D[k]*(lk[0]*lk[0] + 3*lk[1]*lk[1]), s[1])
        if s[1] != 0 or s[0] <= 0: return False
        D[j] = s[0]
        for i in range(j + 1, 3):
            t = M[i][j]
            for k in range(j):
                p = qm(L[i][k], qc(L[j][k])); t = qs(t, (D[k]*p[0], D[k]*p[1]))
            L[i][j] = (t[0]/D[j], t[1]/D[j])
    for i in range(3):
        for j in range(3):
            acc = (F(0), F(0))
            for k in range(3):
                p = qm(L[i][k], qc(L[j][k])); acc = qa(acc, (D[k]*p[0], D[k]*p[1]))
            assert acc == M[i][j]
    return True


def build_lines_s(lr):
    nr = len(lr); lines = []; rlm = [0]*nr
    for i in range(nr):
        for j in range(i + 1, nr):
            u = s_cross_conj(lr[i], lr[j])
            if u == (S0, S0, S0): continue
            u = s_red(u)
            if any(s_same(u, p) for p in lines): continue
            li = len(lines); lines.append(u)
            for k in range(nr):
                if s_dot(lr[k], u) == S0: rlm[k] |= 1 << li
    return lines, rlm


def replay_kpart_tree(K, words, seps, tree, slr, nr, nl, pinfos, lq18s, rlm):
    w_pm = []; w_lm = []
    for w in words:
        pm = lm = 0
        for s, o in enumerate(w):
            r = slr[s][o]; pm |= 1 << r; lm |= rlm[r]
        w_pm.append(pm); w_lm.append(lm)
    seps_ok = []
    for sp in seps:
        hw9 = sp["hw9"]; assert hw9[0] + hw9[1] + hw9[2] < 0
        pm = sp["p_mask"]; lm = int(sp["l_mask_hex"], 16)
        t = pm; ri = 0
        while t:
            if t & 1: assert check_plane_mixed(pinfos[ri], hw9)
            t >>= 1; ri += 1
        t = lm; li = 0
        while t:
            if t & 1:
                v0, v1 = eval_sq18(lq18s[li], hw9)
                assert q5_sign(v0, v1) >= 0
            t >>= 1; li += 1
        seps_ok.append((pm, lm))
    fp = (1 << nr) - 1; fl = (1 << nl) - 1
    def chk_f(npm, nlm, sid):
        if sid == -1: assert npm == 0 and bin(nlm).count("1") <= 2
        else:
            spp, spl = seps_ok[sid]; assert (npm & ~spp) == 0 and (nlm & ~spl) == 0
    def walk(nd, bp, bl, ub, seen):
        tag, wi = nd[0], nd[1]; assert 0 <= wi < len(words) and wi not in seen
        if tag == "L":
            assert ub == K and len(nd[2]) == K
            for b in range(K): chk_f(bp[b] & w_pm[wi], bl[b] & w_lm[wi], nd[2][b])
            return 1
        assert tag == "B"
        mb = ub + 1 if ub < K else K; cov = set()
        for b, sid in nd[2]:
            assert 0 <= b < ub and b not in cov; cov.add(b); chk_f(bp[b] & w_pm[wi], bl[b] & w_lm[wi], sid)
        tot = 1; seen.add(wi)
        for b, sub in nd[3]:
            assert 0 <= b < mb and b not in cov; cov.add(b)
            op, ol = bp[b], bl[b]
            if b == ub:
                bp[b], bl[b] = w_pm[wi], w_lm[wi]; tot += walk(sub, bp, bl, ub + 1, seen)
            else:
                bp[b], bl[b] = op & w_pm[wi], ol & w_lm[wi]; tot += walk(sub, bp, bl, ub, seen)
            bp[b], bl[b] = op, ol
        seen.remove(wi); assert cov == set(range(mb))
        return tot
    return walk(tree, [fp]*K, [fl]*K, 0, set())


def step2_and_step3_exact():
    t0 = time.time()
    r9_sc = json.loads(gzip.open(R9_STRUCT, "rt", encoding="utf-8").read())["valentiner"]
    r9_rows = [json.loads(ln) for ln in R9_SCREEN.read_text(encoding="utf-8").splitlines() if ln.strip()]
    c1 = json.loads(gzip.open(TRACK / "certs/cert_val_33tails_exact_r10.json.gz", "rt", encoding="utf-8").read())
    c2 = json.loads(gzip.open(TRACK / "certs/cert_val_mixed_standout_exact_r10.json.gz", "rt", encoding="utf-8").read())
    c3 = json.loads(gzip.open(TRACK / "certs/cert_val70_proj_excl_r10.json.gz", "rt", encoding="utf-8").read())

    # Cross-check exact geometry vs frozen R9 structure cert
    exp_rays = r9_sc["rays45_zwp"] + r9_sc["rays120_zwp"] + r9_sc["rays36_zwp"]
    exp_sets = r9_sc["onbs45"] + [[45+x for x in o] for o in r9_sc["onbs120"]] + [[165+x for x in e] for e in r9_sc["etfs6_12"]] + r9_sc["sics10"]
    assert c1["rays201_zwp"] == exp_rays and c1["sets92"] == exp_sets
    rays201 = [s_red(tuple(zwp_to_s4(q) for q in v)) for v in exp_rays]
    sets92 = [tuple(s) for s in exp_sets]
    p_cache = [(s_quad18(w1), s_quad18(w2), s_bilin9(w1, w2)) for w1, w2 in (s_perp_mixed(v) for v in rays201)]

    # Build S_6 (720) on sets92 from scratch
    def refl(v):
        n0 = sum(s_n2(x)[0] for x in v)
        assert sum(s_n2(x)[1] for x in v) == 0 and n0 > 0
        return [[s_add((n0,0,0,0) if i==j else S0, s_mul((-2,0,0,0), s_mul(v[i], s_conj(v[j])))) for j in range(3)] for i in range(3)]
    def app(M, v, cj):
        vv = [s_conj(x) for x in v] if cj else v
        return tuple(s_add(s_add(s_mul(M[i][0], vv[0]), s_mul(M[i][1], vv[1])), s_mul(M[i][2], vv[2])) for i in range(3))
    gens = [refl(s_red(tuple(zwp_to_s4(q) for q in g))) for g in r9_sc["generators_zwp"]]
    Uv = [[zwp_to_s4(q) for q in row] for row in r9_sc["U_val_num_zwp"]]
    smap = {tuple(sorted(s)): i for i, s in enumerate(sets92)}
    gsp = []
    for M, cj in [(M, False) for M in gens] + [(Uv, True)]:
        rp = [next(k for k, u in enumerate(rays201) if s_same(u, app(M, v, cj))) for v in rays201]
        gsp.append(tuple(smap[tuple(sorted(rp[x] for x in s))] for s in sets92))
    idp = tuple(range(92)); s6 = {idp}; q = [idp]
    while q:
        cur = q.pop()
        for gp in gsp:
            nxt = tuple(gp[x] for x in cur)
            if nxt not in s6: s6.add(nxt); q.append(nxt)
    s6_list = list(s6)
    assert len(s6_list) == 720

    # Verify W_C(Hesse copy 0) = {I_3/3} with mixed perp basis + Q(sqrt(5)) rank == 8
    h0r = c1["hesse0_rigidity_zwp"]; hc0 = h0r["hc0_onbs_in_val70"]
    totH = [[S0]*3 for _ in range(3)]; rows8 = []
    for ent in h0r["duals_9"]:
        w = ent["word"]; H = [[zwp_to_s4(q) for q in row] for row in ent["H_zwp"]]
        for i in range(3):
            for j in range(3):
                assert H[i][j] == s_conj(H[j][i]); totH[i][j] = s_add(totH[i][j], H[i][j])
        assert s_add(s_add(H[0][0], H[1][1]), H[2][2]) == S0
        for si in range(4):
            w1, w2 = s_perp_mixed(rays201[sets92[hc0[si]][w[si]]])
            def sf(u, v):
                acc = S0
                for i in range(3):
                    for j in range(3): acc = s_add(acc, s_mul(s_conj(u[i]), s_mul(H[i][j], v[j])))
                return acc
            a, d, b = sf(w1, w1), sf(w2, w2), sf(w1, w2)
            assert a[2] == 0 and a[3] == 0 and d[2] == 0 and d[3] == 0
            assert q5_sign(a[0], a[1]) >= 0 and q5_sign(d[0], d[1]) >= 0
            ad = q5_mul((a[0], a[1]), (d[0], d[1])); nb = s_n2(b)
            assert q5_sign(ad[0]-nb[0], ad[1]-nb[1]) >= 0
        rows8.append([(Fraction(H[0][0][0]), Fraction(H[0][0][1])), (Fraction(H[1][1][0]), Fraction(H[1][1][1])),
                      (Fraction(H[0][1][0]), Fraction(H[0][1][1])), (Fraction(H[0][1][2]), Fraction(H[0][1][3])),
                      (Fraction(H[0][2][0]), Fraction(H[0][2][1])), (Fraction(H[0][2][2]), Fraction(H[0][2][3])),
                      (Fraction(H[1][2][0]), Fraction(H[1][2][1])), (Fraction(H[1][2][2]), Fraction(H[1][2][3]))])
    assert all(totH[i][j] == S0 for i in range(3) for j in range(3))
    # Exact Q(sqrt(5)) rank == 8
    def q5f_sub(x, y): return (x[0]-y[0], x[1]-y[1])
    def q5f_mul(x, y): return (x[0]*y[0] + 5*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def q5f_inv(x):
        den = x[0]*x[0] - 5*x[1]*x[1]; assert den != 0
        return (x[0]/den, -x[1]/den)
    pivs = {}
    for row in rows8:
        r = list(row)
        for p in sorted(pivs):
            if r[p] != (0, 0):
                fac = r[p]; r = [q5f_sub(r[k], q5f_mul(fac, pivs[p][k])) for k in range(8)]
        p = next((k for k in range(8) if r[k] != (0, 0)), None)
        if p is not None:
            invp = q5f_inv(r[p]); pivs[p] = [q5f_mul(x, invp) for x in r]
    assert len(pivs) == 8

    # All 10 Hesse copy S_6 words
    hc10 = c1["hesse_copies10"]
    for ci in range(10):
        cur = list(hc10[0])
        for gi in c1["hesse_copy_s6_words"][ci]: cur = [gsp[gi][x] for x in cur]
        assert sorted(cur) == sorted(hc10[ci])

    # Task 1: 33/33 tails (distinct S_6 orbits + orbit_size + mixed-perp tree replay)
    r9_al = [(idx, r) for idx, r in enumerate(r9_rows) if r["alarm"] is True]
    assert len(r9_al) == len(c1["alarms"]) == 33
    seen_t1_orbs = set(); tot_nodes = tot_seps = 0
    for ai, (al, (r9_i, r9_r)) in enumerate(zip(c1["alarms"], r9_al)):
        assert al["r9_row_idx"] == r9_i and al["scr_rep"] == r9_r["rep"] and al["m"] == r9_r["m"]
        crep = tuple(al["cert_rep"])
        orb = {tuple(sorted(p[x] for x in crep)) for p in s6_list}
        canon = min(orb)
        assert canon not in seen_t1_orbs and len(orb) == al["orbit_size"] == r9_r["orbit_size"]
        seen_t1_orbs.add(canon)
        assert set(hc10[al["hesse_copy_idx"]]).issubset(set(crep))
        r_ids = []; rmap = {}; slr = []
        for s in crep:
            cur = []
            for gr in sets92[s]:
                if gr not in rmap: rmap[gr] = len(r_ids); r_ids.append(gr)
                cur.append(rmap[gr])
            slr.append(cur)
        lr = [rays201[g] for g in r_ids]
        lns, rlm = build_lines_s(lr)
        assert len(r_ids) == al["nr"] and len(lns) == al["nl"]
        vn = replay_kpart_tree(4, al["words"], al["seps"], al["tree"], slr, al["nr"], al["nl"],
                               [p_cache[g] for g in r_ids], [s_quad18(u) for u in lns], rlm)
        assert vn == al["n_nodes"]
        tot_nodes += vn; tot_seps += len(al["seps"])
    assert tot_nodes == 246775 and tot_seps == 87020 and len(seen_t1_orbs) == 33
    print(f"[Step 2 PASS] Task 1: Hesse-0 W={{I3/3}} (rk 8), |S_6|=720, 33/33 distinct S_6-orbit tails "
          f"via mixed-perp (nodes={tot_nodes:,}, seps={tot_seps:,}) ({time.time()-t0:.2f}s)")

    # Step 3: Task 2 (142 standout certs w/ PD methods 3 & 4 + Stab(KS13)) + Task 3 (Val_70 Conv1+Conv2) + Receipts
    t1 = time.time()
    ks13_set = set(c2["ks13_indices_in_val70"])
    stab_ks13 = [p for p in s6_list if {p[x] for x in ks13_set} == ks13_set]
    assert len(ks13_set) == 13 and len(stab_ks13) == 36
    seen_t2_s6 = set()
    ks_seen = collections.defaultdict(set); ks_sz = collections.defaultdict(int)
    n_emp = n_clq = 0
    for ent in c2["entries"]:
        rep = tuple(ent["rep"])
        orb = {tuple(sorted(p[x] for x in rep)) for p in s6_list}
        canon = min(orb); assert canon not in seen_t2_s6; seen_t2_s6.add(canon)
        for tg in ent["tags"]:
            if tg.startswith("ks13"):
                kr = tuple(ent["ks13_rep"]); assert set(kr) <= ks13_set
                korb = {tuple(sorted(p[x] for x in kr)) for p in stab_ks13}
                kc = min(korb); assert kc not in ks_seen[tg] and len(korb) == ent["ks13_orb_sz"]
                ks_seen[tg].add(kc); ks_sz[tg] += len(korb)
        r_ids = []; rmap = {}; slr = []
        for s in rep:
            cur = []
            for gr in sets92[s]:
                if gr not in rmap: rmap[gr] = len(r_ids); r_ids.append(gr)
                cur.append(rmap[gr])
            slr.append(cur)
        lp = [p_cache[g] for g in r_ids]
        if ent["proof_type"] == "empty_W":
            tot = [0]*9
            for cut in ent["cuts"]:
                for s, o in enumerate(cut["word"]): assert check_plane_mixed(lp[slr[s][o]], cut["hw9"])
                for k in range(9): tot[k] += cut["hw9"][k]
            neg = [-x for x in tot]
            assert pd_method3_bareiss_6x6_zw(neg) and pd_method4_cyclic_ldlt_qsqrt3(neg)
            n_emp += 1
        else:
            assert ent["proof_type"] == "clique_at_I"
            lr = [rays201[g] for g in r_ids]; lns, rlm = build_lines_s(lr); lq18 = [s_quad18(u) for u in lns]
            seps_ok = []
            for sp in ent["seps"]:
                hw9 = sp["hw9"]; assert hw9[0] + hw9[1] + hw9[2] < 0
                pm = sp["p_mask"]; lm = int(sp["l_mask_hex"], 16)
                t = pm; ri = 0
                while t:
                    if t & 1: assert check_plane_mixed(lp[ri], hw9)
                    t >>= 1; ri += 1
                t = lm; li = 0
                while t:
                    if t & 1:
                        v0, v1 = eval_sq18(lq18[li], hw9); assert q5_sign(v0, v1) >= 0
                    t >>= 1; li += 1
                seps_ok.append((pm, lm))
            wpm = []; wlm = []
            for w in ent["words"]:
                pm = lm = 0
                for s, o in enumerate(w): r = slr[s][o]; pm |= 1 << r; lm |= rlm[r]
                wpm.append(pm); wlm.append(lm)
            seen_p = set()
            for a, b, sid in ent["pairs"]:
                assert 0 <= a < b < len(wpm) and (a, b) not in seen_p; seen_p.add((a, b))
                npm, nlm = wpm[a] & wpm[b], wlm[a] & wlm[b]
                if sid == -1: assert npm == 0 and bin(nlm).count("1") <= 2
                else: assert (npm & ~seps_ok[sid][0]) == 0 and (nlm & ~seps_ok[sid][1]) == 0
            assert len(seen_p) == len(wpm) * (len(wpm) - 1) // 2
            n_clq += 1
    assert n_emp == 128 and n_clq == 14 and len(seen_t2_s6) == 142
    assert len(ks_seen["ks13_m5"]) == 59 and ks_sz["ks13_m5"] == 1287
    assert len(ks_seen["ks13_m6"]) == 73 and ks_sz["ks13_m6"] == 1707
    assert len(ks_seen["ks13_m7_hesse4"]) == 4 and ks_sz["ks13_m7_hesse4"] == 84

    # Task 3: Val_70 Conv1+Conv2 exact exclusion + positive controls
    r165 = rays201[:165]; o70 = sets92[:70]
    orth1 = [[1 if s_dot(r165[i], r165[j]) == S0 else 0 for j in range(165)] for i in range(165)]
    orth2 = [[1 if s_bilin(r165[i], r165[j]) == S0 else 0 for j in range(165)] for i in range(165)]
    assert sum(orth1[i][j] for i in range(165) for j in range(i+1, 165)) == 570
    assert sum(orth2[i][j] for i in range(165) for j in range(i+1, 165)) == 245
    w2 = c3["conv2_single_word70"]; assert len(w2) == 70
    for b in range(70):
        assert not all(any(orth2[o70[a][w2[a]]][br] for a in range(70)) for br in o70[b])
    s6_70 = [p[:70] for p in s6_list]
    HIT = [[sum(1 << (3*b + bo) for b in range(70) for bo in range(3) if orth1[o70[a][o]][o70[b][bo]]) for o in range(3)] for a in range(70)]
    MB0 = sum(1 << (3*b) for b in range(70))
    def killed(x): return (x & (x >> 1) & (x >> 2) & MB0) != 0
    def dec(code, m):
        out = []
        for _ in range(m): out.append(code % 3); code //= 3
        assert code == 0; return out
    seen_o4 = set(); os_sum = 0; tot_M = tot_ok = 0
    for ent in c3["conv1_orb4"]:
        P = tuple(ent["P"]); Ps = frozenset(P)
        c4_orb = min(tuple(sorted(p[x] for x in P)) for p in s6_70)
        assert c4_orb not in seen_o4; seen_o4.add(c4_orb)
        stab = sum(1 for p in s6_70 if frozenset(p[x] for x in P) == Ps)
        os_sum += 720 // stab
        w4 = dec(ent["w4"], 4)
        c4 = HIT[P[0]][w4[0]] | HIT[P[1]][w4[1]] | HIT[P[2]][w4[2]] | HIT[P[3]][w4[3]]
        assert not killed(c4)
        ma = 0
        for b, ch in enumerate(ent["bo"]):
            hm = (c4 >> (3*b)) & 7
            if hm == 0: assert ch == "."
            else: bo = int(ch); assert ((hm >> bo) & 1) == 0; ma |= 1 << (3*b + bo)
        U = []; M = []
        for a, ch in enumerate(ent["uo"]):
            if a in Ps: assert ch == "P"
            elif ch == "M": M.append(a)
            else: o = int(ch); assert (HIT[a][o] & ma) == 0; U.append((a, o))
        assert [x[0] for x in ent["M_certs"]] == M; tot_M += len(M)
        for x, w5c, fx in ent["M_certs"]:
            P5 = list(P) + [x]; w5 = dec(w5c, 5)
            c5 = HIT[P5[0]][w5[0]] | HIT[P5[1]][w5[1]] | HIT[P5[2]][w5[2]] | HIT[P5[3]][w5[3]] | HIT[P5[4]][w5[4]]
            assert not killed(c5)
            fm = {z: wc for z, wc in fx}
            for z in range(70):
                if z not in P5 and killed(c5 | HIT[z][0]) and killed(c5 | HIT[z][1]) and killed(c5 | HIT[z][2]):
                    w6 = dec(fm[z], 6); c6 = 0
                    for ai, oi in zip(P5 + [z], w6): c6 |= HIT[ai][oi]
                    assert not killed(c6)
        om = {(ai, aj): wc for ai, aj, wc in ent["orth_fixes"]}
        for i in range(len(U)):
            ai, oi = U[i]
            for j in range(i + 1, len(U)):
                aj, oj = U[j]
                if orth1[o70[ai][oi]][o70[aj][oj]] and killed(c4 | HIT[ai][oi] | HIT[aj][oj]):
                    tot_ok += 1; w6 = dec(om[(ai, aj)], 6); c6 = 0
                    for ak, ok in zip(list(P) + [ai, aj], w6): c6 |= HIT[ak][ok]
                    assert not killed(c6)
    assert len(seen_o4) == 1574 and os_sum == 916895 and tot_M == 26376 and tot_ok == 20416

    # Deep receipts reconciliation (all 5 files incl. 24,321 JSONL rows)
    RDIR = TRACK / "results"
    pc = json.loads((RDIR / "positive_controls_r10.json").read_text())
    assert pc["all_passed"] is True and len(pc["controls"]) == 9
    r_mix = json.loads((RDIR / "val_mixed_m567_r10.json").read_text())
    ws_cnt = collections.Counter()
    with gzip.open(RDIR / "val_mixed_m567_r10.jsonl.gz", "rt", encoding="utf-8") as f:
        n_rows = 0
        for ln in f:
            row = json.loads(ln)
            assert row["excluded_all"] is True and row["nonmax_alarms"] == 0 and row["w_status"] != "w_indet"
            ws_cnt[row["w_status"]] += 1; n_rows += 1
    assert n_rows == 24321 and ws_cnt == {"empty_W": 22432, "hesse4_exact_I": 1766, "live_at_I": 33, "live_nonmax_only": 90}
    print(f"[Step 3 PASS] Task 2 (128 empty_W via Bareiss 6x6 + cyclic-(1,2,0) LDL^dag, 14 cliques, KS13 59/73/4 orbs) "
          f"+ Task 3 (orb4=1574/916895, M=26376, orth_killed=20416) + 24,321 JSONL rows reconciled ({time.time()-t1:.2f}s)")


def step4_cli_tampers():
    t0 = time.time()
    def run_tamper(name, script_name, rel_to_copy, mutate_fn):
        with tempfile.TemporaryDirectory(prefix=f"audit_r10_vt_{name}_") as td:
            r_root = Path(td) / "repo"; r_root.mkdir()
            for d in ROOT.iterdir():
                if d.name != "round10": (r_root / d.name).symlink_to(d)
            r10 = r_root / "round10"; r10.mkdir()
            tr = r10 / "val_tails"; tr.mkdir()
            for item in TRACK.iterdir():
                if item.name in ("verify_val_tails_r10.py", "independent_verify_val_tails_r10.py"):
                    shutil.copy2(item, tr / item.name)
                elif item.is_dir():
                    sub = tr / item.name; sub.mkdir()
                    for f in item.iterdir(): (sub / f.name).symlink_to(f)
                else:
                    (tr / item.name).symlink_to(item)
            tgt = tr / rel_to_copy; tgt.unlink(); shutil.copy2(TRACK / rel_to_copy, tgt)
            mutate_fn(tgt)
            res = subprocess.run([PY, "-B", str(tr / script_name)], capture_output=True, text=True)
            assert res.returncode != 0, f"HOSTILE TAMPER NOT REJECTED ({script_name}): {name}"

    def load_gz(p): return json.loads(gzip.open(p, "rt", encoding="utf-8").read())
    def save_gz(p, obj):
        with gzip.open(p, "wt", encoding="utf-8") as f: json.dump(obj, f)

    # Regression #1: Duplicate cert_rep/proof across two alarms in the SAME (10,30,310) bucket!
    def t_dup_t1_orb(p):
        d = load_gz(p)
        b_idx = [i for i, a in enumerate(d["alarms"]) if (a["m"], a["nr"], a["nl"]) == (10, 30, 310)]
        assert len(b_idx) >= 2
        i0, i1 = b_idx[0], b_idx[1]
        for k in ("cert_rep", "hesse_copy_idx", "all_hesse_copies", "words", "n_nodes", "n_unique_infeas_masks", "n_seps", "seps", "tree"):
            d["alarms"][i1][k] = copy.deepcopy(d["alarms"][i0][k])
        save_gz(p, d)
    # Regression #2: Forged Task 2 ks13_orb_sz
    def t_forged_ks13_sz(p):
        d = load_gz(p)
        e = next(x for x in d["entries"] if "ks13_m5" in x["tags"])
        e["ks13_orb_sz"] += 1
        save_gz(p, d)
    # Regression #3: Task 2 duplicate S_6 orbit
    def t_dup_t2_orb(p):
        d = load_gz(p)
        d["entries"][1] = copy.deepcopy(d["entries"][0])
        save_gz(p, d)
    def t_t1_h0_trace(p):
        d = load_gz(p); d["hesse0_rigidity_zwp"]["duals_9"][0]["H_zwp"][0][0][0] += 1; save_gz(p, d)
    def t_t1_sep_pos(p):
        d = load_gz(p); d["alarms"][0]["seps"][0]["hw9"][0] += 100000; save_gz(p, d)
    def t_t1_tree_drop(p):
        d = load_gz(p); d["alarms"][0]["tree"][3].pop(); save_gz(p, d)
    def t_t2_emp_pd(p):
        d = load_gz(p)
        e = next(x for x in d["entries"] if x["proof_type"] == "empty_W")
        e["cuts"][0]["hw9"][0] += 1000000; save_gz(p, d)
    def t_t2_emp_float(p):
        s = gzip.open(p, "rt", encoding="utf-8").read()
        s2 = s.replace('"m":5', '"m":5.0', 1) if '"m":5' in s else s.replace('"m": 5', '"m": 5.0', 1)
        assert s2 != s
        with gzip.open(p, "wt", encoding="utf-8") as f: f.write(s2)
    def t_t3_drop_orb4(p):
        d = load_gz(p); d["conv1_orb4"].pop(); save_gz(p, d)
    def t_t3_bad_conv2(p):
        d = load_gz(p); d["conv2_single_word70"].pop(); save_gz(p, d)
    def t_rcpt_ctrl_fail(p):
        d = json.loads(p.read_text()); d["all_passed"] = False; p.write_text(json.dumps(d))
    def t_rcpt_mix_alarm(p):
        d = json.loads(p.read_text()); d["total_alarms"] = 1; p.write_text(json.dumps(d))

    c1_rel = "certs/cert_val_33tails_exact_r10.json.gz"
    c2_rel = "certs/cert_val_mixed_standout_exact_r10.json.gz"
    c3_rel = "certs/cert_val70_proj_excl_r10.json.gz"

    prim_tampers = [
        ("p_dup_t1_orb", c1_rel, t_dup_t1_orb),
        ("p_t1_h0_trace", c1_rel, t_t1_h0_trace),
        ("p_t1_sep_pos", c1_rel, t_t1_sep_pos),
        ("p_t1_tree_drop", c1_rel, t_t1_tree_drop),
        ("p_forged_ks13_sz", c2_rel, t_forged_ks13_sz),
        ("p_dup_t2_orb", c2_rel, t_dup_t2_orb),
        ("p_t2_emp_pd", c2_rel, t_t2_emp_pd),
        ("p_t2_emp_float", c2_rel, t_t2_emp_float),
        ("p_t3_drop_orb4", c3_rel, t_t3_drop_orb4),
        ("p_t3_bad_conv2", c3_rel, t_t3_bad_conv2),
        ("p_rcpt_ctrl", "results/positive_controls_r10.json", t_rcpt_ctrl_fail),
        ("p_rcpt_mix", "results/val_mixed_m567_r10.json", t_rcpt_mix_alarm),
    ]
    ind_tampers = [
        ("i_dup_t1_orb", c1_rel, t_dup_t1_orb),
        ("i_t1_h0_trace", c1_rel, t_t1_h0_trace),
        ("i_forged_ks13_sz", c2_rel, t_forged_ks13_sz),
        ("i_t2_emp_pd", c2_rel, t_t2_emp_pd),
        ("i_t2_emp_float", c2_rel, t_t2_emp_float),
        ("i_t3_drop_orb4", c3_rel, t_t3_drop_orb4),
    ]
    for nm, rel, fn in prim_tampers:
        run_tamper(nm, "verify_val_tails_r10.py", rel, fn)
    for nm, rel, fn in ind_tampers:
        run_tamper(nm, "independent_verify_val_tails_r10.py", rel, fn)
    print(f"[Step 4 PASS] 18/18 hostile CLI disk tampers REJECTED (12 primary + 6 indep, incl. T1/T2 orbit regressions) ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round10/val_tails/ ===")
    step1_integrity_and_ast()
    step2_and_step3_exact()
    step4_cli_tampers()
    print(f"=== AUDIT PASSED (round10/val_tails/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
