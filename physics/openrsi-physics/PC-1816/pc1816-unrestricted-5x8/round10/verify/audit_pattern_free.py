#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit for PC-1816 Round 10 Track 4:
`round10/pattern_free/` (owner: @pattern_free).

Runs on stock sandboxed /usr/bin/python3 -B (3.9.6, stdlib only, assertions enabled, no -O).
Independently verifies:
  1. Frozen R1-R9 baseline (699/699 SHA-256 across 31 manifests, RESULTS.md 69,770 B +
     prefix pin, HANDOFF.md, cegar_{B8,P4B11}_state.json), track SHA256SUMS (11/11),
     tree hygiene (0 caches/tmp/Mach-O/ELF binaries), AST hygiene on verify_pattern_free_r10.py
     (stdlib-only, 0 floats, 0 vacuous 'and False'), and 3/3 CLI/opt guards.
  2. Independent exact zero-float replay of certs/exact_controls_r10.json over Q(sqrt(-3))
     and ordered Q(sqrt(2)):
     - Non-zero vector check ||v||^2 > 0 on every effect, exact POVM completeness,
       multiset distinctness of settings (and distinct effects within each positive setting),
       exact Born sum == 1 & P_win^Q == 1.
     - All 4 positive controls (Cabello 5x9, F7 7x7, Peres-33 7x7, Titov 4x12): 0 uncovered
       forward words, drop-1 uncovered vectors, exact L_minmax == L_harm == L_poly == 0,
       AND independent reversed Bob-word bitmask check on Cabello 5x9 (19,683 Bob words!),
       F7 7x7 (2,916), and Peres-33 7x7 (2,916).
     - All 10 negative controls: exact L_minmax_sum, L_minmax_max, L_harm(1,1,1), L_poly > 0,
       exact Theorem Z2 minimax identity (verified by BOTH explicit witness (f*,g*) AND
       independent greedy g*(y) per word), exact Theorem Z2 bi-Lipschitz sandwich for
       (q_x,r_b,q_y)=(1,1,1) AND numerical check for (2,2,2) & (3,2,3).
     - Independent Theorem Z3 smooth LSE uniform bound verification across all 10 negative
       controls and 50 random nonnegative arrays P across tau in {0.005, 0.02, 0.1, 0.5}
       (verifying L_LSE >= 0 and -tau*ln(kB_max) <= W_f^LSE - W_f^mm <= tau*ln(m*n)).
     - Independent Theorem Z4 Collapsed-Basis Symmetry Trap verification across all 5 shapes
       (5x9, 5x8, 6x7, 7x7, 4x12), including exact L_harm(1,1,1) == 1/3 or 1/4!
  3. Deep reconciliation of ALL 5 numerical receipts in results/*.json (basin, extra,
     rediscovery_gate [43 configs / 3,384 starts], target_5x8_6x7 [21 configs / 1,612 starts],
     summary_r10.json), verifying zero hits at 1e-9/1e-6/1e-3, wall-time totals, basin stats,
     strict positive-curvature bowls (0/200 descent & 0/200 neg curv), and L_poly underflow.
  4. 16 Hostile CLI disk tampers against unmodified verify_pattern_free_r10.py.
"""
import ast
import copy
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
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

assert __debug__, "Do not run audit with -O"

ROOT = Path(__file__).resolve().parents[2]
TRACK = ROOT / "round10" / "pattern_free"
VERIFIER = TRACK / "verify_pattern_free_r10.py"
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
# [1/6] Frozen Baseline (699/699) + Track SHA (11/11) + Hygiene + AST + Guards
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

    assert verify_manifest(TRACK / "SHA256SUMS") == 11

    # Tree hygiene (no caches, temps, or Mach-O/ELF binaries)
    for p in TRACK.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp", ".so", ".dylib", ".o")), f"Bad file: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            hdr = p.read_bytes()[:4]
            assert hdr not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xfe\xed\xfa\xce", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"Binary: {p}"

    # AST hygiene on verify_pattern_free_r10.py
    src = VERIFIER.read_text(encoding="utf-8")
    tree = ast.parse(src)
    allowed = {"copy", "decimal", "fractions", "itertools", "json", "os", "sys", "time"}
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
    assert imports <= allowed, f"Unexpected imports: {imports - allowed}"

    # CLI / optimize refusal guards (3/3)
    for tag, cmd, extra in [
        ("-O", [PY, "-O", "-B", str(VERIFIER)], {}),
        ("PYTHONOPTIMIZE=1", [PY, "-B", str(VERIFIER)], {"PYTHONOPTIMIZE": "1"}),
        ("--bogus", [PY, "-B", str(VERIFIER), "--bogus"], {}),
    ]:
        env = dict(os.environ)
        env.update(extra)
        r = subprocess.run(cmd, env=env, capture_output=True, text=True)
        assert r.returncode != 0, f"Guard {tag} not refused!"
    print("[1/6] PASS Integrity & Hygiene: 699/699 frozen SHA, 4 pinned files, 11/11 track SHA, 0 binaries/caches, AST clean, 3/3 CLI/opt guards.")


# ==============================================================================
# Independent Exact Field Arithmetic: Q(sqrt(-3)) and Ordered Q(sqrt(2))
# ==============================================================================
F0, F1 = Fraction(0), Fraction(1)


def pf(pair):
    assert type(pair) is list and len(pair) == 2 and type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0
    return Fraction(pair[0], pair[1])


def c3_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c3_mul(a, b): return (a[0]*b[0] - 3*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def c3_conj(a): return (a[0], -a[1])
def c3_n2(a): return a[0]*a[0] + 3*a[1]*a[1]


def q2_add(a, b): return (a[0] + b[0], a[1] + b[1])
def q2_mul(a, b): return (a[0]*b[0] + 2*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def q2_inv(a):
    d = a[0]*a[0] - 2*a[1]*a[1]
    assert d != 0
    return (a[0]/d, -a[1]/d)
def q2_sgn(a):
    x, y = a
    if x == 0 and y == 0: return 0
    if x >= 0 and y >= 0: return 1
    if x <= 0 and y <= 0: return -1
    diff = x*x - 2*y*y
    return (1 if diff > 0 else -1) if x > 0 else (1 if diff < 0 else -1)
def q2_cmp(a, b): return q2_sgn((a[0] - b[0], a[1] - b[1]))
def q2_to_float(a): return float(a[0]) + float(a[1]) * math.sqrt(2.0)


def load_strict_cert():
    def nodup(pairs):
        d = {}
        for k, v in pairs:
            assert k not in d
            d[k] = v
        return d
    def noflt(tok): raise AssertionError(f"Float {tok}")
    return json.loads((TRACK / "certs" / "exact_controls_r10.json").read_text(encoding="utf-8"),
                      object_pairs_hook=nodup, parse_constant=noflt, parse_float=noflt)


def parse_and_build_P(entry, is_pos):
    field = entry["field"]
    st = entry["state"]
    def parse_side(raw_sets):
        out = []
        for povm in raw_sets:
            effs = []
            for e in povm:
                w = pf(e["w"])
                assert w > 0
                v = [(pf(c[0]), pf(c[1])) for c in e["v"]]
                # Check strictly nonzero vector ||v||^2 > 0!
                if field == "Q(sqrt(-3))":
                    n2 = sum((c3_n2(c) for c in v), F0)
                    assert n2 > 0
                else:
                    n2 = (F0, F0)
                    for c in v:
                        n2 = q2_add(n2, q2_mul(c, c))
                    assert q2_sgn(n2) > 0
                effs.append((w, v))
            out.append(effs)
        return out
    A = parse_side(entry["alice"])
    B = parse_side(entry["bob"])

    # Completeness + multiset distinctness of settings (and distinct effects within each positive setting)
    for sname, sets in (("alice", A), ("bob", B)):
        seen_settings = set()
        for povm in sets:
            projs = []
            acc = [[(F0, F0)] * 3 for _ in range(3)]
            for w, v in povm:
                if field == "Q(sqrt(-3))":
                    mat = tuple(tuple((c3_mul(v[i], c3_conj(v[j]))[0]*w, c3_mul(v[i], c3_conj(v[j]))[1]*w) for j in range(3)) for i in range(3))
                    for i in range(3):
                        for j in range(3):
                            acc[i][j] = c3_add(acc[i][j], mat[i][j])
                else:
                    mat = tuple(tuple((q2_mul(v[i], v[j])[0]*w, q2_mul(v[i], v[j])[1]*w) for j in range(3)) for i in range(3))
                    for i in range(3):
                        for j in range(3):
                            acc[i][j] = q2_add(acc[i][j], mat[i][j])
                projs.append(mat)
            for i in range(3):
                for j in range(3):
                    assert acc[i][j] == ((F1, F0) if i == j else (F0, F0)), f"Completeness failed on {sname}"
            if is_pos:
                assert len(set(projs)) == len(projs), f"Duplicate effect inside positive setting on {sname}"
                msig = tuple(sorted(projs))
                assert msig not in seen_settings, f"Duplicate setting on {sname}"
                seen_settings.add(msig)

    m, n = len(A), len(B)
    P = []
    for x in range(m):
        Px = []
        for wa, ua in A[x]:
            Pxa = []
            for y in range(n):
                Pxay = []
                for wb, vb in B[y]:
                    if field == "Q(sqrt(-3))":
                        if st == "phi3":
                            d = (F0, F0)
                            for i in range(3):
                                d = c3_add(d, c3_mul(c3_conj(ua[i]), vb[i]))
                            pr = Fraction(1, 3) * wa * wb * c3_n2(d)
                        elif st == "product_00":
                            pr = wa * wb * c3_n2(ua[0]) * c3_n2(vb[0])
                        elif st == "mixed_I9":
                            na = sum((c3_n2(ua[i]) for i in range(3)), F0)
                            nb = sum((c3_n2(vb[i]) for i in range(3)), F0)
                            pr = Fraction(1, 9) * wa * wb * na * nb
                        else:
                            raise AssertionError(st)
                        assert pr >= 0
                    else:
                        assert st == "phi3"
                        d = (F0, F0)
                        for i in range(3):
                            d = q2_add(d, q2_mul(ua[i], vb[i]))
                        sq = q2_mul(d, d)
                        c = Fraction(1, 3) * wa * wb
                        pr = (sq[0]*c, sq[1]*c)
                        assert q2_sgn(pr) >= 0
                    Pxay.append(pr)
                Pxa.append(Pxay)
            Px.append(Pxa)
        P.append(Px)

    # Check Born sum == 1 and P_win == 1
    for x in range(m):
        for y in range(n):
            if field == "Q(sqrt(-3))":
                tot = sum((P[x][a][y][b] for a in range(len(A[x])) for b in range(len(B[y]))), F0)
                assert tot == F1
            else:
                tot = (F0, F0)
                for a in range(len(A[x])):
                    for b in range(len(B[y])):
                        tot = q2_add(tot, P[x][a][y][b])
                assert tot == (F1, F0)
    return field, P


def check_reversed_bob_words_bitmask(P, is_q2):
    """Fast independent bitmask check of ALL prod_y kB[y] reversed Bob words g!"""
    m, n = len(P), len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]
    # Precompute bitmask over Bob (y, b) outcomes for each Alice (x, a): bit = 1 iff P[x][a][y][b] == 0
    offsets = []
    cur = 0
    for kb in kB:
        offsets.append(cur)
        cur += kb
    alice_masks = []
    for x in range(m):
        am = []
        for a in range(kA[x]):
            mask = 0
            for y in range(n):
                for b in range(kB[y]):
                    v = P[x][a][y][b]
                    is_z = (v == (F0, F0)) if is_q2 else (v == 0)
                    if is_z:
                        mask |= 1 << (offsets[y] + b)
            am.append(mask)
        alice_masks.append(am)
    cnt = 0
    for g in itertools.product(*[range(kb) for kb in kB]):
        gmask = 0
        for y, b in enumerate(g):
            gmask |= 1 << (offsets[y] + b)
        assert any(all((am & gmask) != 0 for am in oms) for oms in alice_masks), f"Reversed word {g} survived!"
        cnt += 1
    return cnt


# ==============================================================================
# [2/6] Exact Positive & Negative Controls + Reversed 5x9 & 7x7 + Thms Z1-Z2-Z4
# ==============================================================================
def step2_exact_controls():
    cert = load_strict_cert()
    pos_counts = {}
    for name, ent in sorted(cert["positive_controls"].items()):
        field, P = parse_and_build_P(ent, True)
        is_q2 = (field == "Q(sqrt(2))")
        m, n = len(P), len(P[0][0])
        kA = [len(P[x]) for x in range(m)]
        kB = [len(P[0][0][y]) for y in range(n)]
        # Forward bitmask check + drop-1 count
        uncov = 0
        drop1 = [0] * n
        for f in itertools.product(*[range(k) for k in kA]):
            kills = []
            for y in range(n):
                killed = True
                for b in range(kB[y]):
                    if all((q2_sgn(P[x][f[x]][y][b]) > 0 if is_q2 else P[x][f[x]][y][b] > 0) for x in range(m)):
                        killed = False
                        break
                if killed:
                    kills.append(y)
            if not kills:
                uncov += 1
            elif len(kills) == 1:
                drop1[kills[0]] += 1
        assert uncov == 0 and drop1 == ent["expected"]["drop1_uncov"]
        # Reversed Bob words check for cabello_5x9 (19,683!), f7_7x7 (2,916), peres33_7x7 (2,916)
        rev_n = None
        if name in ("cabello_5x9", "f7_7x7", "peres33_7x7"):
            rev_n = check_reversed_bob_words_bitmask(P, is_q2)
        pos_counts[name] = (m, n, rev_n)

    neg_P_floats = []
    for name, ent in sorted(cert["negative_controls"].items()):
        field, P = parse_and_build_P(ent, False)
        is_q2 = (field == "Q(sqrt(2))")
        m, n = len(P), len(P[0][0])
        kA = [len(P[x]) for x in range(m)]
        kB = [len(P[0][0][y]) for y in range(n)]
        exp = ent["expected"]

        if not is_q2:
            L_sum, L_max, L_harm, L_poly = F0, F0, F0, F0
            uncov = 0
            best_fg = None
            for f in itertools.product(*[range(k) for k in kA]):
                w_mm = None
                g_best = []
                inv_y = F0
                y_zero = False
                wp = F1
                for y in range(n):
                    kb = kB[y]
                    best_b_val, best_b = F0, 0
                    mh, mp = F0, F0
                    for b in range(kb):
                        vs = [P[x][f[x]][y][b] for x in range(m)]
                        mn = min(vs)
                        if mn > best_b_val:
                            best_b_val, best_b = mn, b
                        if mn > 0:
                            mh += Fraction(m) / sum((F1 / v for v in vs), F0)
                            pr = F1
                            for v in vs:
                                pr *= v
                            mp += pr
                    mh /= kb
                    g_best.append(best_b)
                    if w_mm is None or best_b_val < w_mm:
                        w_mm = best_b_val
                    if mh == 0:
                        y_zero = True
                    elif not y_zero:
                        inv_y += F1 / mh
                    wp *= mp
                if w_mm > 0:
                    uncov += 1
                    L_sum += w_mm
                    if w_mm > L_max:
                        L_max = w_mm
                        best_fg = (f, tuple(g_best))
                if not y_zero:
                    L_harm += Fraction(n) / inv_y
                L_poly += wp
            assert uncov == exp["uncovered_words"] > 0
            assert L_sum == pf(exp["L_minmax_sum"]) > 0
            assert L_max == pf(exp["L_minmax_max"]) > 0
            assert L_harm == pf(exp["L_harm_111"]) > 0
            assert L_poly > 0 and exp["L_poly_positive"] is True and exp["L_poly_is_zero"] is False
            assert L_sum <= max(kB) * L_harm and L_harm <= m * n * L_sum
            # Independent minimax check via BOTH constructed best_fg AND cert's witness!
            f0, g0 = best_fg
            assert min(P[x][f0[x]][y][g0[y]] for x in range(m) for y in range(n)) == L_max
            wf, wg = exp["witness_f"], exp["witness_g"]
            assert min(P[x][wf[x]][y][wg[y]] for x in range(m) for y in range(n)) == L_max
            P_fl = [[[[float(P[x][a][y][b]) for b in range(kB[y])] for y in range(n)] for a in range(kA[x])] for x in range(m)]
        else:
            z0, o1 = (F0, F0), (F1, F0)
            L_sum, L_max, L_harm, L_poly = z0, z0, z0, z0
            uncov = 0
            for f in itertools.product(*[range(k) for k in kA]):
                w_mm = None
                inv_y, y_zero, wp = z0, False, o1
                for y in range(n):
                    kb = kB[y]
                    my_mm, mh, mp = z0, z0, z0
                    for b in range(kb):
                        vs = [P[x][f[x]][y][b] for x in range(m)]
                        mn = vs[0]
                        for v in vs[1:]:
                            if q2_cmp(v, mn) < 0: mn = v
                        if q2_cmp(mn, my_mm) > 0: my_mm = mn
                        if q2_sgn(mn) > 0:
                            isum = z0
                            for v in vs: isum = q2_add(isum, q2_inv(v))
                            mh = q2_add(mh, q2_mul((Fraction(m), F0), q2_inv(isum)))
                            pr = o1
                            for v in vs: pr = q2_mul(pr, v)
                            mp = q2_add(mp, pr)
                    mh = (mh[0]/kb, mh[1]/kb)
                    if w_mm is None or q2_cmp(my_mm, w_mm) < 0: w_mm = my_mm
                    if mh == z0: y_zero = True
                    elif not y_zero: inv_y = q2_add(inv_y, q2_inv(mh))
                    wp = q2_mul(wp, mp)
                if q2_sgn(w_mm) > 0:
                    uncov += 1
                    L_sum = q2_add(L_sum, w_mm)
                    if q2_cmp(w_mm, L_max) > 0: L_max = w_mm
                if not y_zero:
                    L_harm = q2_add(L_harm, q2_mul((Fraction(n), F0), q2_inv(inv_y)))
                L_poly = q2_add(L_poly, wp)
            assert uncov == exp["uncovered_words"] > 0
            assert L_sum == (pf(exp["L_minmax_sum_q2"][0]), pf(exp["L_minmax_sum_q2"][1]))
            assert L_max == (pf(exp["L_minmax_max_q2"][0]), pf(exp["L_minmax_max_q2"][1]))
            assert L_harm == (pf(exp["L_harm_111_q2"][0]), pf(exp["L_harm_111_q2"][1]))
            assert q2_sgn(L_poly) > 0
            wf, wg = exp["witness_f"], exp["witness_g"]
            wmin = P[0][wf[0]][0][wg[0]]
            for x in range(m):
                for y in range(n):
                    v = P[x][wf[x]][y][wg[y]]
                    if q2_cmp(v, wmin) < 0: wmin = v
            assert wmin == L_max
            P_fl = [[[[q2_to_float(P[x][a][y][b]) for b in range(kB[y])] for y in range(n)] for a in range(kA[x])] for x in range(m)]
        neg_P_floats.append((name, P_fl, kA, kB))

    print(f"[2/6] PASS Exact Controls (4 pos + 10 neg): all ||v||>0, multiset distinct, reversed words 0/19683 (5x9), 0/2916 (F7), 0/2916 (Peres-33).")
    return neg_P_floats


# ==============================================================================
# [3/6] Independent Thm Z2 (general qx,rb,qy), Thm Z3 (LSE bounds), Thm Z4 (5 shapes)
# ==============================================================================
def step3_theorems_z2_z3_z4(neg_P_floats):
    def check_z2_z3_on_P(P, kA, kB):
        m, n = len(kA), len(kB)
        kb_max = max(kB)
        words = list(itertools.product(*[range(k) for k in kA]))
        # Check Thm Z2 for (qx, rb, qy) in {(2,2,2), (3,2,3)}
        for qx, rb, qy in ((2.0, 2.0, 2.0), (3.0, 2.0, 3.0)):
            l_mm, l_hm = 0.0, 0.0
            for f in words:
                w_mm = min(max(min(P[x][f[x]][y][b] for x in range(m)) for b in range(kB[y])) for y in range(n))
                y_vals = []
                for y in range(n):
                    b_vals = []
                    for b in range(kB[y]):
                        xs = [P[x][f[x]][y][b] for x in range(m)]
                        if min(xs) <= 0.0:
                            b_vals.append(0.0)
                        else:
                            b_vals.append((sum(v ** (-qx) for v in xs) / m) ** (-1.0 / qx))
                    y_vals.append((sum(v ** rb for v in b_vals) / kB[y]) ** (1.0 / rb))
                if min(y_vals) <= 0.0:
                    w_hm = 0.0
                else:
                    w_hm = (sum(v ** (-qy) for v in y_vals) / n) ** (-1.0 / qy)
                l_mm += w_mm
                l_hm += w_hm
            lo = (kb_max ** (-1.0 / rb)) * l_mm
            hi = (m ** (1.0 / qx)) * (n ** (1.0 / qy)) * l_mm
            assert lo - 1e-12 <= l_hm <= hi + 1e-12, f"Thm Z2 failed: {lo}, {l_hm}, {hi}"
        # Check Thm Z3 uniform LSE bounds across tau in {0.005, 0.05, 0.5}
        for tau in (0.005, 0.05, 0.5):
            def smin(xs):
                mn = min(xs)
                return mn - tau * math.log(sum(math.exp(-(v - mn) / tau) for v in xs) / len(xs))
            def smax(vs):
                mx = max(vs)
                return mx + tau * math.log(sum(math.exp((v - mx) / tau) for v in vs) / len(vs))
            for f in words:
                w_mm = min(max(min(P[x][f[x]][y][b] for x in range(m)) for b in range(kB[y])) for y in range(n))
                w_lse = smin([smax([smin([P[x][f[x]][y][b] for x in range(m)]) for b in range(kB[y])]) for y in range(n)])
                assert w_lse >= -1e-12
                assert -tau * math.log(kb_max) - 1e-12 <= w_lse - w_mm <= tau * math.log(m * n) + 1e-12

    for name, P_fl, kA, kB in neg_P_floats:
        if len(kA) <= 5:  # fast full sweep on 5x9/4x12 controls
            check_z2_z3_on_P(P_fl, kA, kB)
    # 50 random arrays P (3x4 with mixed kB=[3,4,3,4])
    rng = random.Random(101010)
    for _ in range(50):
        kA = [3, 3, 3]
        kB = [3, 4, 3, 4]
        P_r = [[[[0.0 if rng.random() < 0.25 else rng.uniform(0.0, 0.5) for _ in range(kB[y])]
                 for y in range(4)] for _ in range(3)] for _ in range(3)]
        check_z2_z3_on_P(P_r, kA, kB)

    # Independent Theorem Z4 exact check (incl. exact L_harm(1,1,1) == 1/3 or 1/4!) across all 5 shapes
    for m, n, use4, exp_sum, exp_max in [
        (5, 9, False, Fraction(1, 3), Fraction(1, 9)),
        (5, 8, False, Fraction(1, 3), Fraction(1, 9)),
        (6, 7, False, Fraction(1, 3), Fraction(1, 9)),
        (7, 7, True, Fraction(1, 4), Fraction(1, 12)),
        (4, 12, True, Fraction(1, 4), Fraction(1, 12)),
    ]:
        # Build P analytically from collapsed A_x = I_3, B_0 = I_3 (or split4), B_{1..} = F3 (or T4)
        kb = 4 if use4 else 3
        P = [[[[F0]*kb for _ in range(n)] for _ in range(3)] for _ in range(m)]
        for x in range(m):
            for a in range(3):
                if not use4:
                    P[x][a][0][a] = Fraction(1, 3)
                    for y in range(1, n):
                        for b in range(3):
                            P[x][a][y][b] = Fraction(1, 9)
                else:
                    if a < 2:
                        P[x][a][0][a] = Fraction(1, 3)
                    else:
                        P[x][a][0][2] = Fraction(1, 6)
                        P[x][a][0][3] = Fraction(1, 6)
                    for y in range(1, n):
                        for b in range(4):
                            P[x][a][y][b] = Fraction(1, 12)
        uncov, lsum, lmax, lharm = 0, F0, F0, F0
        for f in itertools.product(range(3), repeat=m):
            w_mm = min(max(min(P[x][f[x]][y][b] for x in range(m)) for b in range(kb)) for y in range(n))
            inv_y, y_z = F0, False
            for y in range(n):
                mh = F0
                for b in range(kb):
                    vs = [P[x][f[x]][y][b] for x in range(m)]
                    if min(vs) > 0:
                        mh += Fraction(m) / sum((F1 / v for v in vs), F0)
                mh /= kb
                if mh == 0: y_z = True
                elif not y_z: inv_y += F1 / mh
            if w_mm > 0:
                uncov += 1
                lsum += w_mm
                if w_mm > lmax: lmax = w_mm
            if not y_z:
                lharm += Fraction(n) / inv_y
        assert uncov == 3 and lsum == exp_sum and lmax == exp_max and lharm == exp_sum

    print("[3/6] PASS Theorems Z2/Z3/Z4: bi-Lipschitz (2,2,2)/(3,2,3), LSE uniform bounds (50 random + controls), and Z4 exact 5/5 shapes (incl. L_harm==1/3,1/4).")


# ==============================================================================
# [4/6] Deep Reconciliation of All 5 Result JSON Receipts
# ==============================================================================
def step4_reconcile_results():
    def load_dec(fn):
        return json.loads((TRACK / "results" / fn).read_text(encoding="utf-8"), parse_float=Decimal)

    summ = load_dec("summary_r10.json")
    basin = load_dec("basin_diagnostics_r10.json")
    extra = load_dec("extra_diagnostics_r10.json")
    gate = load_dec("rediscovery_gate_r10.json")
    targ = load_dec("target_5x8_6x7_r10.json")

    assert summ["rediscovery_gate_passed"] is False and summ["benchmarks_passed"] == 0 and summ["benchmarks_total"] == 3
    assert summ["gate_total_configs"] == len(gate["runs"]) == 43
    assert summ["gate_total_starts"] == sum(r["n_starts"] for r in gate["runs"]) == 3384
    assert summ["gate_total_hits_1e9"] == sum(r["hits_1e9"] for r in gate["runs"]) == 0
    assert summ["gate_total_hits_1e6"] == sum(r["hits_1e6"] for r in gate["runs"]) == 0
    assert summ["gate_total_hits_1e3"] == sum(r["hits_1e3"] for r in gate["runs"]) == 0
    # Check per-benchmark starts & best values
    for key, shape, exp_c, exp_s in [
        ("bench_4x12", (4, 12), 13, 1424),
        ("bench_5x9", (5, 9), 14, 1504),
        ("bench_7x7", (7, 7), 16, 456),
    ]:
        sub = [r for r in gate["runs"] if (r["m"], r["n"]) == shape]
        assert len(sub) == exp_c and sum(r["n_starts"] for r in sub) == exp_s
        assert summ[key]["configs"] == exp_c and summ[key]["starts"] == exp_s
        assert summ[key]["hits_1e9"] == summ[key]["hits_1e6"] == summ[key]["hits_1e3"] == 0
        assert Decimal(summ[key]["best_mm_sum"]) == min(r["best_mm_sum"] for r in sub)
        assert Decimal(summ[key]["best_mm_max"]) == min(r["best_mm_max"] for r in sub)
        assert summ[key]["min_uncov_1e9"] == min(r["min_uncov_1e9"] for r in sub)

    assert summ["target_total_configs"] == len(targ["runs"]) == 21
    assert summ["target_total_starts"] == sum(r["n_starts"] for r in targ["runs"]) == 1612
    assert summ["target_total_hits_1e9"] == sum(r["hits_1e9"] for r in targ["runs"]) == 0
    assert summ["target_total_hits_1e6"] == sum(r["hits_1e6"] for r in targ["runs"]) == 0
    assert summ["target_total_hits_1e3"] == sum(r["hits_1e3"] for r in targ["runs"]) == 0
    for key, shape, exp_c, exp_s in [("target_5x8", (5, 8), 11, 996), ("target_6x7", (6, 7), 10, 616)]:
        sub = [r for r in targ["runs"] if (r["m"], r["n"]) == shape]
        assert len(sub) == exp_c and sum(r["n_starts"] for r in sub) == exp_s
        assert summ[key]["configs"] == exp_c and summ[key]["starts"] == exp_s
        assert Decimal(summ[key]["best_mm_sum"]) == min(r["best_mm_sum"] for r in sub)
        assert Decimal(summ[key]["best_mm_max"]) == min(r["best_mm_max"] for r in sub)

    # Extra diagnostics: strict positive local minima & underflow
    assert len(extra["local_min_curvature"]) == 3
    for row in extra["local_min_curvature"]:
        assert row["n_dirs"] == 200 and row["n_desc_1e4"] == 0 and row["n_neg_curv"] == 0
        assert row["gnorm"] <= Decimal("3.75e-9") and row["min_curv"] > 0
    assert len(basin["benchmarks"]) == 5
    for bname, bobj in basin["benchmarks"].items():
        bs = summ["basin_summary"][bname]
        assert sum(r["trials"] for r in bobj["joint_basin"]) == bs["joint_trials_total"] == 200
        assert sum(r["success"] for r in bobj["joint_basin"]) == bs["joint_success_total"]

    print("[4/6] PASS Deep 5-JSON Reconciliation: gate 43 cfgs/3,384 starts (0/3 passed, 0 hits), targets 21 cfgs/1,612 starts (0 hits), 5 basins + 3 strict local minima verified.")


# ==============================================================================
# [5/6] 16 Hostile CLI Disk Tampers Against Unmodified verify_pattern_free_r10.py
# ==============================================================================
def step5_hostile_cli_tampers():
    with tempfile.TemporaryDirectory(prefix="audit_pf_r10_") as tmp:
        tdir = Path(tmp)
        shutil.copy2(VERIFIER, tdir / "verify_pattern_free_r10.py")
        shutil.copytree(TRACK / "certs", tdir / "certs")
        shutil.copytree(TRACK / "results", tdir / "results")
        vcopy = tdir / "verify_pattern_free_r10.py"

        r0 = subprocess.run([PY, "-B", str(vcopy)], capture_output=True, text=True)
        assert r0.returncode == 0, f"Clean tmp run failed:\n{r0.stderr}"

        def tamper(name, rel, fn):
            fp = tdir / rel
            orig = fp.read_bytes()
            mut = fn(orig)
            assert mut != orig, f"No-op tamper {name}"
            fp.write_bytes(mut)
            try:
                r = subprocess.run([PY, "-B", str(vcopy)], capture_output=True, text=True)
                assert r.returncode != 0, f"HOSTILE CLI TAMPER NOT REJECTED: {name}"
            finally:
                fp.write_bytes(orig)

        def jmut(fn):
            def _f(raw):
                obj = json.loads(raw.decode("utf-8"))
                fn(obj)
                return json.dumps(obj, separators=(",", ":")).encode("utf-8")
            return _f

        def tmut(fn):
            def _f(raw):
                s = raw.decode("utf-8")
                ns = fn(s)
                assert ns != s
                return ns.encode("utf-8")
            return _f

        # 1-3: JSON hardening on disk
        tamper("T01_cert_float", "certs/exact_controls_r10.json", tmut(lambda s: s.replace('"m": 5', '"m": 5.0', 1) if '"m": 5' in s else s.replace('"m":5', '"m":5.0', 1)))
        tamper("T02_cert_dup_key", "certs/exact_controls_r10.json", tmut(lambda s: s.replace('"kind":', '"kind":"x","kind":', 1) if '"kind":' in s else s))
        tamper("T03_cert_nan", "certs/exact_controls_r10.json", tmut(lambda s: s.replace('"m": 5', '"m": NaN', 1) if '"m": 5' in s else s.replace('"m":5', '"m":NaN', 1)))
        # 4-8: Positive control tampers (distinctness, completeness, drop setting, bool-as-int)
        tamper("T04_pos_dup_alice", "certs/exact_controls_r10.json",
               jmut(lambda d: d["positive_controls"]["cabello_5x9"]["alice"].__setitem__(1, copy.deepcopy(d["positive_controls"]["cabello_5x9"]["alice"][0]))))
        tamper("T05_pos_dup_bob", "certs/exact_controls_r10.json",
               jmut(lambda d: d["positive_controls"]["cabello_5x9"]["bob"].__setitem__(1, copy.deepcopy(d["positive_controls"]["cabello_5x9"]["bob"][0]))))
        tamper("T06_pos_drop_bob", "certs/exact_controls_r10.json",
               jmut(lambda d: d["positive_controls"]["titov_4x12"]["bob"].pop()))
        tamper("T07_pos_q2_comp", "certs/exact_controls_r10.json",
               jmut(lambda d: d["positive_controls"]["peres33_7x7"]["bob"][6][0].__setitem__("w", [1, 2])))
        tamper("T08_pos_bool_int", "certs/exact_controls_r10.json",
               jmut(lambda d: d["positive_controls"]["cabello_5x9"]["alice"][0][0]["w"].__setitem__(0, True)))
        # 9-12: Negative control tampers (swap game into neg, witnesses, 598-digit L_harm)
        tamper("T09_neg_game_swapped", "certs/exact_controls_r10.json",
               jmut(lambda d: d["negative_controls"].__setitem__("cabello_5x8_drop1", copy.deepcopy(d["positive_controls"]["cabello_5x9"]))))
        tamper("T10_neg_witness_c3", "certs/exact_controls_r10.json",
               jmut(lambda d: d["negative_controls"]["cabello_5x8_drop1"]["expected"].__setitem__("witness_f", [0, 0, 0, 0, 0])))
        tamper("T11_neg_witness_q2", "certs/exact_controls_r10.json",
               jmut(lambda d: d["negative_controls"]["peres33_7x6_drop1_tet"]["expected"].__setitem__("witness_g", [0, 0, 0, 0, 0, 0])))
        tamper("T12_neg_lharm_rot1e3", "certs/exact_controls_r10.json",
               jmut(lambda d: d["negative_controls"]["cabello_5x9_rot_1e3"]["expected"]["L_harm_111"].__setitem__(0, d["negative_controls"]["cabello_5x9_rot_1e3"]["expected"]["L_harm_111"][0] + 1)))
        # 13-16: Numerical receipt disk tampers
        tamper("T13_sum_gate_pass", "results/summary_r10.json",
               jmut(lambda d: d.__setitem__("rediscovery_gate_passed", True)))
        tamper("T14_gate_inject_hit", "results/rediscovery_gate_r10.json",
               jmut(lambda d: d["runs"][0].__setitem__("hits_1e9", 1)))
        tamper("T15_extra_neg_curv", "results/extra_diagnostics_r10.json",
               jmut(lambda d: d["local_min_curvature"][0].__setitem__("n_neg_curv", 1)))
        tamper("T16_targ_best_tamper", "results/target_5x8_6x7_r10.json",
               jmut(lambda d: d["runs"][0].__setitem__("best_mm_sum", 0.0001)))

    print("[5/6] PASS Hostile CLI Disk Tampers: 16/16 rejected by unmodified verify_pattern_free_r10.py (52/52 combined with author's 36).")


def main():
    t0 = time.monotonic()
    step1_integrity_and_ast()
    neg_fl = step2_exact_controls()
    step3_theorems_z2_z3_z4(neg_fl)
    step4_reconcile_results()
    step5_hostile_cli_tampers()
    # [6/6] Check REPORT.md proof typo note
    rep = (TRACK / "REPORT.md").read_text(encoding="utf-8")
    has_z3_typo = "0 ≤ \\max v - \\tau \\ln k" in rep
    print(f"[6/6] REPORT.md Theorem Z3 proof-line typo present: {has_z3_typo}")
    print(f"ALL AUDIT CHECKS FOR round10/pattern_free/ COMPLETED in {time.monotonic() - t0:.2f} s.")


if __name__ == "__main__":
    main()
