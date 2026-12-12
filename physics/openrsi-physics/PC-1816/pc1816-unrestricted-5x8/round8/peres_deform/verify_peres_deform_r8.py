#!/usr/bin/env python3
"""Standalone trusted exact verifier for PC-1816 Round 8 Wave 2 (`round8/peres_deform/`).

Stock system `python3 -B` (Python 3.9+, stdlib ONLY, zero repo or third-party imports).
Refuses `-O` and any nonzero `PYTHONOPTIMIZE`. Zero floating-point arithmetic in ALL proofs!

Verifies:
  1. Read-only SHA-256 pinned `Peres-33 7x7 = 49` exact game over `Q(sqrt(2))`
     (`0/2,187` fwd, `0/2,916` rev, Bob `drop1 = [36]*6 + [48]`).
  2. New-in-repo genuinely-complex `P7(i) 7x7 = 49` exact game (`certs/p7_imag_7x7_game_r8.json`)
     over `Q(i*sqrt(2))`: completeness, explicit `F_{y,b}^T` Born rule (`0/2,187` fwd,
     `0/2,916` rev, Bob `drop1 = [36]*6 + [48]`), exact unitary/anti-unitary inequivalence
     to real `Peres-33 7x7` (exact Bargmann imaginary part `|Im B|^2 = 25/512 > 0`, i.e.
     `+-5*sqrt(2)/32`, AND exact `7` rational squared overlaps `{0,1/16,1/4,3/8,1/2,9/16,1}`
     vs `9` irrational in `Q(sqrt(2))` for `P7(0)`), plus exact built-in DPLL proof that
     33-ray `Peres-33(i)` (`72` edges, `16` ONBs) is KS-uncolorable!
  3. Theorem P1 (exact zero-float Gaussian elimination over `Q(sqrt(2))`):
     - `p7` real `SO(3)^7` coplanarity Jacobian: `76 x 21`, `rank = 18`, `null = 3`, `NONTRIV = 0` (rigid!).
     - `p7` complex flag Jacobian `J_R (+) J_im`: `rank = 18 + 15 = 33`, `null = 9 = 8 + 1`, `NONTRIV = 1`,
       with exact `P7(z)` tangent vector verified in `ker(J_im)` outside `su(3)/so(3)`!
     - `b6` real (`rk = 9, nontriv = 6`) & complex (`rk = 18, nontriv = 10`).
     - `b6 + tet` real (`rk = 15, nontriv = 6`) & complex (`rk = 27, nontriv = 12`).
  4. Theorem P2 (exact symbolic Laurent ring `Q(sqrt(2))[z, z^{-1}]`, `conj(z) = z^{-1}`, `|z|=1`):
     - `P7(z)` (`sqrt(2) -> z*sqrt(2)`): all `7` ONBs complete identically in `z`; all `210` ray
       pairs strictly distinct for EVERY `z in U(1)`; all `30` orthogonal pairs and `76` coplanar
       triples (`85` lines: `36` deg-2, `40` deg-3, `9` deg-4) hold identically in `z`; exact
       splitting `v_+^dag w_+- = sqrt(2)(1 +- z^{-2}) == 0 <=> z^4 == 1`; `4` symmetric generalized
       Bob POVMs (`3` five-outcome + `1` tetrahedron) complete identically in `z` and cover
       `1,611 / 2,187` (`576` uncovered) with `0` accidental zeros for EVERY `z in U(1)`!
  5. Exact zero-float completeness of all symmetric polyhedral tight-frame POVMs over `Q`,
     `Q(sqrt(2))`, `Q(i*sqrt(2))`, `Q(sqrt(3))`, `Q(sqrt(5))`, and `Q(omega)` (tetrahedron,
     all `5` inscribed dodecahedral tetrahedra, icosahedron, cuboctahedron, dodecahedron,
     real `60`-deg trine+`e_k`, 5-out skew-crosses `r in {sqrt(2), 2, phi, i*sqrt(2)}`,
     Real `5x11` 8-out POVMs, complex Eisenstein trine+`e_k`, and Hesse SIC-9).
  6. Strict JSON receipt audits (`results/{p7_deform_and_jac,polyhedral_sweep,peres_synth}_r8.json`,
     `mu_cut` source order check, explicit `s3_min`, strict-only vs all-pattern min check, 0 alarms).
  7. `--selftest`: 32 hostile negative controls.
"""
import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("REFUSED: verify_peres_deform_r8.py requires assertions enabled (no -O / PYTHONOPTIMIZE).\n")
    sys.exit(2)

_ok_assert = False
try:
    assert False
except AssertionError:
    _ok_assert = True
if not _ok_assert:
    sys.stderr.write("REFUSED: assertions are disabled.\n")
    sys.exit(2)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RES_DIR = HERE / "results"
CERT_DIR = HERE / "certs"
PERES_REAL_PATH = ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json"
PERES_REAL_SHA256 = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"

ALLOWED_STDLIB = frozenset({
    "argparse", "ast", "copy", "fractions", "hashlib",
    "itertools", "json", "math", "os", "pathlib", "sys", "time",
})

F0 = Fraction(0)
F1 = Fraction(1)


class CertError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def req_int(v, lbl, lo=None, hi=None):
    need(type(v) is int, f"{lbl}: expected int, got {type(v).__name__} ({v!r})")
    if lo is not None:
        need(v >= lo, f"{lbl}: {v} < {lo}")
    if hi is not None:
        need(v <= hi, f"{lbl}: {v} > {hi}")
    return v


def req_bool(v, lbl):
    need(type(v) is bool, f"{lbl}: expected bool, got {type(v).__name__}")
    return v


def req_num(v, lbl, lo=None, hi=None):
    need(type(v) in (int, float), f"{lbl}: expected number, got {type(v).__name__}")
    fv = float(v)
    need(math.isfinite(fv), f"{lbl}: non-finite {v!r}")
    if lo is not None:
        need(fv >= lo, f"{lbl}: {fv} < {lo}")
    if hi is not None:
        need(fv <= hi, f"{lbl}: {fv} > {hi}")
    return fv


def req_dict(v, lbl):
    need(type(v) is dict, f"{lbl}: expected dict, got {type(v).__name__}")
    return v


def req_key(d, k, lbl):
    need(k in d, f"{lbl}: missing required key {k!r}")
    return d[k]


def req_list(v, lbl, exact_len=None, min_len=None):
    need(type(v) is list, f"{lbl}: expected list, got {type(v).__name__}")
    if exact_len is not None:
        need(len(v) == exact_len, f"{lbl}: len {len(v)} != {exact_len}")
    if min_len is not None:
        need(len(v) >= min_len, f"{lbl}: len {len(v)} < {min_len}")
    return v


def strict_json_loads(text, lbl="<json>"):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise CertError(f"{lbl}: duplicate JSON key {k!r}")
            d[k] = v
        return d

    def bad_const(tok):
        raise CertError(f"{lbl}: forbidden constant {tok!r}")

    try:
        return json.loads(text, object_pairs_hook=no_dups, parse_constant=bad_const)
    except CertError:
        raise
    except Exception as exc:
        raise CertError(f"{lbl}: parse error: {exc}") from exc


def load_strict_json(path):
    need(path.is_file(), f"missing file: {path}")
    return strict_json_loads(path.read_text(encoding="utf-8"), path.name)


def check_ast_stdlib_only(py_path):
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                need(a.name.split(".")[0] in ALLOWED_STDLIB, f"disallowed import {a.name!r}")
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module is not None, "relative import forbidden")
            need(node.module.split(".")[0] in ALLOWED_STDLIB, f"disallowed from-import {node.module!r}")


# ==================== 1. Generic Exact Quadratic Field Q(sqrt(D)) ====================
# Elements (a, b) = a + b * sqrt(D), a, b in Fraction.
# If D < 0, complex conjugation is (a, -b); if D > 0, real conjugation is (a, b).

def qd_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qd_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qd_neg(x):
    return (-x[0], -x[1])


def qd_mul(x, y, D):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qd_scale(fr, x):
    return (fr * x[0], fr * x[1])


def qd_inv(x, D):
    den = x[0] * x[0] - D * x[1] * x[1]
    need(den != 0, f"division by zero in Q(sqrt({D}))")
    return (x[0] / den, -x[1] / den)


def qd_conj(x, D):
    return (x[0], -x[1]) if D < 0 else x


def qd_vdot(u, v, D):
    s = (F0, F0)
    for uk, vk in zip(u, v):
        s = qd_add(s, qd_mul(qd_conj(uk, D), vk, D))
    return s


def qd_det3(r0, r1, r2, D):
    t0 = qd_sub(qd_mul(r1[1], r2[2], D), qd_mul(r1[2], r2[1], D))
    t1 = qd_sub(qd_mul(r1[0], r2[2], D), qd_mul(r1[2], r2[0], D))
    t2 = qd_sub(qd_mul(r1[0], r2[1], D), qd_mul(r1[1], r2[0], D))
    return qd_add(qd_sub(qd_mul(r0[0], t0, D), qd_mul(r0[1], t1, D)), qd_mul(r0[2], t2, D))


def qd_pos_real(x, D):
    """Exact check a + b*sqrt(D) > 0 for real quadratic field D > 0."""
    need(D > 0, "qd_pos_real requires D > 0")
    a, b = x
    if a == 0 and b == 0:
        return False
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    if a > 0:
        return a * a > D * b * b
    return D * b * b > a * a


def qd_same_ray(u, v, D):
    ip = qd_vdot(u, v, D)
    lhs = qd_mul(ip, qd_conj(ip, D), D)
    rhs = qd_mul(qd_vdot(u, u, D), qd_vdot(v, v, D), D)
    return lhs == rhs


def qd_matrix_rank(rows, D):
    """Exact zero-float Gaussian elimination rank over Q(sqrt(D))."""
    if not rows:
        return 0
    M = [list(r) for r in rows]
    nr = len(M)
    nc = len(M[0])
    zero = (F0, F0)
    rk = 0
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if M[r][c] != zero:
                piv = r
                break
        if piv is None:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        inv_p = qd_inv(M[rk][c], D)
        prow = [qd_mul(v, inv_p, D) for v in M[rk]]
        M[rk] = prow
        for r in range(rk + 1, nr):
            fac = M[r][c]
            if fac != zero:
                for j in range(c, nc):
                    if prow[j] != zero:
                        M[r][j] = qd_sub(M[r][j], qd_mul(fac, prow[j], D))
        rk += 1
    return rk


def verify_povm_qd(label, effs, D):
    """effs = list of (unit_weight: Fraction > 0, unnorm_vec: 3-tuple in Q(sqrt(D))).
    Checks sum_o w_o (v_o v_o^dag) / ||v_o||^2 == I_3 and pairwise non-proportional rays."""
    zero = (F0, F0)
    one = (F1, F0)
    need(len(effs) >= 3, f"{label}: < 3 outcomes")
    n2s = []
    for a, (wa, va) in enumerate(effs):
        need(isinstance(wa, Fraction) and wa > 0, f"{label}[{a}]: non-positive weight")
        n2 = qd_vdot(va, va, D)
        need(n2 != zero, f"{label}[{a}]: zero vector")
        if D < 0:
            need(n2[1] == 0 and n2[0] > 0, f"{label}[{a}]: invalid Hermitian norm^2")
        else:
            need(qd_pos_real(n2, D), f"{label}[{a}]: non-positive norm^2")
        n2s.append(n2)
        for b in range(a + 1, len(effs)):
            need(not qd_same_ray(va, effs[b][1], D), f"{label}: duplicate ray ({a},{b})")
    for i in range(3):
        for j in range(3):
            acc = zero
            for (wa, va), n2 in zip(effs, n2s):
                coef = qd_mul((wa, F0), qd_inv(n2, D), D)
                term = qd_mul(coef, qd_mul(va[i], qd_conj(va[j], D), D), D)
                acc = qd_add(acc, term)
            need(acc == (one if i == j else zero), f"{label}: completeness fail ({i},{j}): {acc}")


def count_uncovered_qd(alice, bob_steered, D):
    m = len(alice)
    n = len(bob_steered)
    oa = [len(p) for p in alice]
    ob = [len(p) for p in bob_steered]
    full = [(1 << b) - 1 for b in ob]
    zero = (F0, F0)
    zm = []
    n_zeros = 0
    for x in range(m):
        xm = []
        for a in range(oa[x]):
            ua = alice[x][a][1]
            ym = []
            for y in range(n):
                bm = 0
                for b in range(ob[y]):
                    if qd_vdot(ua, bob_steered[y][b][1], D) == zero:
                        bm |= 1 << b
                        n_zeros += 1
                ym.append(bm)
            xm.append(ym)
        zm.append(xm)
    cur = [tuple([0] * n)]
    unc = 0
    for x in range(m):
        nxt = []
        zmx = zm[x]
        for st in cur:
            for a in range(oa[x]):
                zxa = zmx[a]
                if x == m - 1:
                    if not any((st[y] | zxa[y]) == full[y] for y in range(n)):
                        unc += 1
                else:
                    ns = tuple(st[y] | zxa[y] for y in range(n))
                    if not any(ns[y] == full[y] for y in range(n)):
                        nxt.append(ns)
        cur = nxt
    return unc, n_zeros


def parse_qd_side(vecs_raw, wts_raw, lbl):
    req_list(vecs_raw, f"{lbl}_vecs")
    req_list(wts_raw, f"{lbl}_wts", exact_len=len(vecs_raw))
    out = []
    for i, (pv, pw) in enumerate(zip(vecs_raw, wts_raw)):
        req_list(pv, f"{lbl}[{i}]_v")
        req_list(pw, f"{lbl}[{i}]_w", exact_len=len(pv))
        effs = []
        for a, (v, wp) in enumerate(zip(pv, pw)):
            req_list(v, f"{lbl}[{i}][{a}]", exact_len=3)
            qv = tuple((Fraction(req_int(req_list(c, "c", exact_len=2)[0], "a")),
                        Fraction(req_int(c[1], "b"))) for c in v)
            req_list(wp, "wp", exact_len=2)
            wn = req_int(wp[0], "wn", lo=1)
            wd = req_int(wp[1], "wd", lo=1)
            effs.append((Fraction(wn, wd), qv))
        out.append(effs)
    return out


# ==================== 2. Verify Peres-33 7x7 (real) & P7(i) 7x7 (complex) ====================

def ks_is_uncolorable_exact(n_rays, edges, bases):
    """Exact pure-Python backtracking prover that no 0-1 KS coloring exists
    (no two orthogonal rays both 1; every ONB triple sums to 1)."""
    adj = [set() for _ in range(n_rays)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    b_of = [[] for _ in range(n_rays)]
    for bi, b in enumerate(bases):
        for r in b:
            b_of[r].append(bi)
    assign = [-1] * n_rays  # -1 unset, 0 green, 1 red

    def propagate(trail):
        changed = True
        while changed:
            changed = False
            for bi, (i, j, k) in enumerate(bases):
                vals = (assign[i], assign[j], assign[k])
                c1 = vals.count(1)
                if c1 > 1:
                    return False
                if c1 == 1:
                    for r in (i, j, k):
                        if assign[r] == -1:
                            assign[r] = 0; trail.append(r); changed = True
                elif vals.count(0) == 3:
                    return False
                elif vals.count(0) == 2:
                    r_u = i if assign[i] == -1 else (j if assign[j] == -1 else k)
                    for nb in adj[r_u]:
                        if assign[nb] == 1:
                            return False
                    assign[r_u] = 1; trail.append(r_u); changed = True
                    for nb in adj[r_u]:
                        if assign[nb] == -1:
                            assign[nb] = 0; trail.append(nb)
        return True

    def backtrack():
        # Pick unassigned vertex appearing in most bases
        pick = -1; best_d = -1
        for r in range(n_rays):
            if assign[r] == -1 and len(b_of[r]) > best_d:
                best_d = len(b_of[r]); pick = r
        if pick == -1:
            return True  # found valid KS coloring!
        for val in (1, 0):
            if val == 1 and any(assign[nb] == 1 for nb in adj[pick]):
                continue
            trail = [pick]
            assign[pick] = val
            ok = True
            if val == 1:
                for nb in adj[pick]:
                    if assign[nb] == -1:
                        assign[nb] = 0; trail.append(nb)
            if ok and propagate(trail):
                if backtrack():
                    return True
            for r in trail:
                assign[r] = -1
        return False

    return not backtrack()


def verify_peres_real_and_imag(mutate=None):
    need(PERES_REAL_PATH.is_file(), f"missing read-only {PERES_REAL_PATH}")
    raw_r = PERES_REAL_PATH.read_bytes()
    sha_r = hashlib.sha256(raw_r).hexdigest()
    need(sha_r == PERES_REAL_SHA256, f"Peres-33 7x7 SHA-256 drift: {sha_r}")
    dr = strict_json_loads(raw_r.decode("utf-8"), PERES_REAL_PATH.name)
    ar = parse_qd_side(dr["alice_z2"], dr["alice_unit_weights"], "peres_a")
    br = parse_qd_side(dr["bob_z2"], dr["bob_unit_weights"], "peres_b")
    if mutate == "real_drop_bob":
        br = br[:6]
    need(len(ar) == 7 and len(br) == 7, "Peres-33 real shape != 7x7")
    need([len(p) for p in ar] == [3]*7 and [len(p) for p in br] == [3]*6 + [4], "Peres-33 real outcome profile mismatch")
    for x, p in enumerate(ar): verify_povm_qd(f"peres_a[{x}]", p, 2)
    for y, p in enumerate(br): verify_povm_qd(f"peres_b[{y}]", p, 2)
    uf, nz_r = count_uncovered_qd(ar, br, 2)
    ur, _ = count_uncovered_qd(br, ar, 2)
    need(uf == 0 and ur == 0, f"Peres-33 real uncovered fwd={uf} rev={ur}")
    d1_r = [count_uncovered_qd(ar, [br[j] for j in range(7) if j != y], 2)[0] for y in range(7)]
    need(d1_r == [36, 36, 36, 36, 36, 36, 48], f"Peres-33 real drop1={d1_r}")

    # Distinct squared overlaps of real P7(0)
    r_rays = [v for p in ar for (_, v) in p]
    ov_r = set()
    for u in r_rays:
        nu = qd_vdot(u, u, 2)
        for v in r_rays:
            ip = qd_vdot(u, v, 2)
            ov_r.add(qd_mul(qd_mul(ip, ip, 2), qd_inv(qd_mul(nu, qd_vdot(v, v, 2), 2), 2), 2))
    need(len(ov_r) == 9, f"P7(0) distinct sq overlaps={len(ov_r)} != 9")

    # New-in-repo P7(i) 7x7 = 49 over Q(i*sqrt(2)) (D = -2)
    ci_path = CERT_DIR / "p7_imag_7x7_game_r8.json"
    ci_raw = ci_path.read_bytes()
    ci_sha = hashlib.sha256(ci_raw).hexdigest()
    di = strict_json_loads(ci_raw.decode("utf-8"), ci_path.name)
    need(di["kind"] == "p7_imag_complex_7x7_game_zisqrt2_r8", "P7(i) kind mismatch")
    need(di["source_real_cert_sha256"] == PERES_REAL_SHA256, "P7(i) source SHA mismatch")
    ai = parse_qd_side(di["alice_zi2"], di["alice_unit_weights"], "p7i_a")
    bi = parse_qd_side(di["bob_steered_zi2"], di["bob_unit_weights"], "p7i_b")
    if mutate == "imag_bad_wt":
        bi[6][0] = (Fraction(1, 2), bi[6][0][1])
    elif mutate == "imag_bad_vec":
        bi[0][1] = (bi[0][1][0], ((F0, F0), (F1, F0), (F1, F0)))
    elif mutate == "imag_drop_bob":
        bi = bi[:6]
    need(len(ai) == 7 and len(bi) == 7, "P7(i) shape != 7x7")
    need([len(p) for p in ai] == [3]*7 and [len(p) for p in bi] == [3]*6 + [4], "P7(i) outcome profile mismatch")
    for x, p in enumerate(ai): verify_povm_qd(f"p7i_a[{x}]", p, -2)
    for y, p in enumerate(bi): verify_povm_qd(f"p7i_b[{y}]", p, -2)
    ufi, nz_i = count_uncovered_qd(ai, bi, -2)
    uri, _ = count_uncovered_qd(bi, ai, -2)
    need(ufi == 0 and uri == 0, f"P7(i) uncovered fwd={ufi} rev={uri}")
    d1_i = [count_uncovered_qd(ai, [bi[j] for j in range(7) if j != y], -2)[0] for y in range(7)]
    need(d1_i == [36, 36, 36, 36, 36, 36, 48], f"P7(i) drop1={d1_i}")
    need(nz_r == nz_i, f"zero count mismatch {nz_r} vs {nz_i}")

    # Exact Bargmann invariant proof of unitary & anti-unitary inequivalence vs real P7(0)!
    # Maximize |Im(B)|^2 over all 27 triples across ai[1], ai[3], ai[5]:
    best_im_sq = F0
    barg = (F0, F0)
    for aa in range(3):
        for bb in range(3):
            for cc in range(3):
                u = ai[1][aa][1]; v = ai[3][bb][1]; w = ai[5][cc][1]
                bn = qd_mul(qd_mul(qd_vdot(u, v, -2), qd_vdot(v, w, -2), -2), qd_vdot(w, u, -2), -2)
                bd = qd_vdot(u, u, -2)[0] * qd_vdot(v, v, -2)[0] * qd_vdot(w, w, -2)[0]
                bg = (bn[0] / bd, bn[1] / bd)
                isq = 2 * bg[1] * bg[1]
                if isq > best_im_sq:
                    best_im_sq = isq
                    barg = bg
    if mutate == "imag_zero_barg":
        barg = (barg[0], F0); best_im_sq = F0
    need(best_im_sq == Fraction(25, 512) and best_im_sq > 0, f"P7(i) max Bargmann |Im|^2={best_im_sq} != 25/512")

    # Exact 7 rational squared overlaps of P7(i)
    i_rays = [rv for p in ai for (_, rv) in p]
    ov_i = set()
    for uu in i_rays:
        nu = qd_vdot(uu, uu, -2)[0]
        for vv in i_rays:
            ip = qd_vdot(uu, vv, -2)
            nv = qd_vdot(vv, vv, -2)[0]
            ov_i.add((ip[0] * ip[0] + 2 * ip[1] * ip[1]) / (nu * nv))
    exp_ov = {F0, Fraction(1, 16), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(9, 16), F1}
    need(ov_i == exp_ov, f"P7(i) sq overlaps mismatch: {sorted(ov_i)}")

    # Exact Peres-33(i) KS-uncolorability proof (33 rays, 72 edges, 16 ONBs)
    p33i_rays = list(i_rays) + [bi[y][b][1] for y in range(6) for b in (1, 2)]
    need(len(p33i_rays) == 33, "Peres-33(i) count != 33")
    for a in range(33):
        for b in range(a + 1, 33):
            need(not qd_same_ray(p33i_rays[a], p33i_rays[b], -2), f"Peres-33(i) dup ray {a},{b}")
    edges = [(a, b) for a in range(33) for b in range(a + 1, 33) if qd_vdot(p33i_rays[a], p33i_rays[b], -2) == (F0, F0)]
    eset = set(edges)
    bases = [(a, b, c) for a in range(33) for b in range(a + 1, 33) if (a, b) in eset
             for c in range(b + 1, 33) if (a, c) in eset and (b, c) in eset]
    need(len(edges) == 72 and len(bases) == 16, f"Peres-33(i) e={len(edges)} b={len(bases)}")
    if mutate == "ks_drop_bases":
        bases = bases[:10]
    need(ks_is_uncolorable_exact(33, edges, bases), "Peres-33(i) unexpectedly 0-1 colorable!")
    return ar, br, ci_sha, nz_r, barg


# ==================== 3. Theorem P1: Exact Zero-Float Jacobians over Q(sqrt(2)) ====================

def exact_onb_jacobian_ranks_q2(povms, mutate_drop_row=False):
    """For a list of real ONBs over Q(sqrt(2)) (unnormalized orthogonal rows r_a with norm^2 n_a),
    compute EXACT real block rank (SO(3)^m) and EXACT imag block rank (i*sym^m) over Q(sqrt(2))!
    Since all rows are real, J_C = J_R (+) J_im block-diagonalizes cleanly."""
    m = len(povms)
    raw = [[v for (_, v) in p] for p in povms]
    norms = [[qd_vdot(v, v, 2) for v in p] for p in raw]
    flat = [(x, a, raw[x][a]) for x in range(m) for a in range(3)]
    N = len(flat)
    zero = (F0, F0)
    tris = [
        (i, j, k)
        for i in range(N) for j in range(i + 1, N) for k in range(j + 1, N)
        if qd_det3(flat[i][2], flat[j][2], flat[k][2], 2) == zero
    ]
    if mutate_drop_row:
        tris = tris[:10]
    pairs = ((0, 1), (0, 2), (1, 2))
    rows_R = []
    rows_I = []
    for i, j, k in tris:
        xi, ai, ui = flat[i]; xj, aj, uj = flat[j]; xk, ak, uk = flat[k]
        rR = [zero] * (3 * m)
        rI = [zero] * (3 * m)
        for x in range(m):
            if x not in (xi, xj, xk):
                continue
            for pi, (p, q) in enumerate(pairs):
                np_, nq_ = norms[x][p], norms[x][q]
                rp, rq = raw[x][p], raw[x][q]
                # Real skew generator: d(r_p) = n_p r_q, d(r_q) = -n_q r_p (preserves r_p^T r_q = 0 & ||r||^2!)
                # Imag sym  generator: d(r_p) = i n_p r_q, d(r_q) = +i n_q r_p (preserves Hermitian orth!)
                valR = zero; valI = zero
                for (xs, as_, pos_slot) in ((xi, ai, 0), (xj, aj, 1), (xk, ak, 2)):
                    if xs != x or as_ not in (p, q):
                        continue
                    if as_ == p:
                        dv = tuple(qd_mul(np_, c, 2) for c in rq)
                        d_det = qd_det3(dv, uj, uk, 2) if pos_slot == 0 else (qd_det3(ui, dv, uk, 2) if pos_slot == 1 else qd_det3(ui, uj, dv, 2))
                        valR = qd_add(valR, d_det)
                        valI = qd_add(valI, d_det)
                    else:
                        dv = tuple(qd_mul(nq_, c, 2) for c in rp)
                        d_det = qd_det3(dv, uj, uk, 2) if pos_slot == 0 else (qd_det3(ui, dv, uk, 2) if pos_slot == 1 else qd_det3(ui, uj, dv, 2))
                        valR = qd_sub(valR, d_det)
                        valI = qd_add(valI, d_det)
                rR[3 * x + pi] = valR
                rI[3 * x + pi] = valI
        rows_R.append(rR)
        rows_I.append(rI)
    rkR = qd_matrix_rank(rows_R, 2)
    rkI = qd_matrix_rank(rows_I, 2)
    return len(tris), rkR, rkI, rows_R, rows_I


def exact_b6_tet_jacobian_ranks_q2(br):
    """Exact Q(sqrt(2)) Jacobian rank for `b6 + tet` (6 ONBs + 1 regular tetrahedron)!
    Tetrahedron has 4 integer rows A = [[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]] (A^T A = 4 I_3):
      - Real Stiefel tangent `dA^T A + A^T dA = 0`: dim = 12 - 6 = 6 exact rational matrices!
      - Imag Hermitian Stiefel tangent `dA^T A - A^T dA = 0` (since dA = i B real -> (iB)^T A + A^T (-iB) = i(B^T A - A^T B) = 0)
        mod 4 ray-phase eqs `A[a] . B[a] = 0`: dim = 12 - 3 - 4 = 5 exact rational matrices!"""
    zero = (F0, F0)
    one = (F1, F0)
    # Solve exact rational nullspaces for tetrahedron rows
    T = [[Fraction(x) for x in r] for r in ((1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1))]
    def nullspace_q(eqs, nv):
        M = [list(r) for r in eqs]
        nr = len(M)
        pivs = []
        rk = 0
        for c in range(nv):
            pv = None
            for r in range(rk, nr):
                if M[r][c] != 0:
                    pv = r; break
            if pv is None:
                continue
            M[rk], M[pv] = M[pv], M[rk]
            inv = F1 / M[rk][c]
            M[rk] = [v * inv for v in M[rk]]
            for r in range(nr):
                if r != rk and M[r][c] != 0:
                    f = M[r][c]
                    M[r] = [M[r][j] - f * M[rk][j] for j in range(nv)]
            pivs.append(c); rk += 1
        pset = set(pivs)
        basis = []
        for fc in range(nv):
            if fc in pset:
                continue
            vec = [F0] * nv; vec[fc] = F1
            for r, pc in enumerate(pivs):
                vec[pc] = -M[r][fc]
            basis.append(vec)
        return basis

    # Real eqs: dA^T T + T^T dA = 0 (6 eqs on 12 vars)
    eqR = []
    for p in range(3):
        for q in range(p, 3):
            row = [F0] * 12
            for a in range(4):
                row[3 * a + p] += T[a][q]
                row[3 * a + q] += T[a][p]
            eqR.append(row)
    bas_tet_R = [[tuple((v[3*a+c], F0) for c in range(3)) for a in range(4)] for v in nullspace_q(eqR, 12)]
    need(len(bas_tet_R) == 6, f"tet real tangent dim={len(bas_tet_R)} != 6")

    # Imag eqs: B^T T - T^T B = 0 (3 eqs) + T[a].B[a] = 0 (4 eqs) -> dim 5
    eqI = []
    for p in range(3):
        for q in range(p + 1, 3):
            row = [F0] * 12
            for a in range(4):
                row[3 * a + p] += T[a][q]
                row[3 * a + q] -= T[a][p]
            eqI.append(row)
    for a in range(4):
        row = [F0] * 12
        for c in range(3):
            row[3 * a + c] = T[a][c]
        eqI.append(row)
    bas_tet_I = [[tuple((v[3*a+c], F0) for c in range(3)) for a in range(4)] for v in nullspace_q(eqI, 12)]
    need(len(bas_tet_I) == 5, f"tet imag tangent dim={len(bas_tet_I)} != 5")

    raw = [[v for (_, v) in p] for p in br]
    norms = [[qd_vdot(v, v, 2) for v in p] for p in raw[:6]]
    flat = [(x, a, raw[x][a]) for x in range(7) for a in range(len(raw[x]))]
    N = len(flat)
    need(N == 22, "b6+tet outcomes != 22")
    tris = [(i, j, k) for i in range(N) for j in range(i + 1, N) for k in range(j + 1, N)
            if qd_det3(flat[i][2], flat[j][2], flat[k][2], 2) == zero]
    pairs = ((0, 1), (0, 2), (1, 2))
    rows_R = []; rows_I = []
    for i, j, k in tris:
        xi, ai, ui = flat[i]; xj, aj, uj = flat[j]; xk, ak, uk = flat[k]
        rR = [zero] * 24; rI = [zero] * 23
        for x in range(6):
            if x not in (xi, xj, xk):
                continue
            for pi, (p, q) in enumerate(pairs):
                np_, nq_ = norms[x][p], norms[x][q]
                rp, rq = raw[x][p], raw[x][q]
                vR = zero; vI = zero
                for (xs, as_, slot) in ((xi, ai, 0), (xj, aj, 1), (xk, ak, 2)):
                    if xs != x or as_ not in (p, q):
                        continue
                    dv = tuple(qd_mul(np_ if as_ == p else nq_, c, 2) for c in (rq if as_ == p else rp))
                    dd = qd_det3(dv, uj, uk, 2) if slot == 0 else (qd_det3(ui, dv, uk, 2) if slot == 1 else qd_det3(ui, uj, dv, 2))
                    vR = qd_add(vR, dd) if as_ == p else qd_sub(vR, dd)
                    vI = qd_add(vI, dd)
                rR[3 * x + pi] = vR; rI[3 * x + pi] = vI
        if 6 in (xi, xj, xk):
            for ti, dA in enumerate(bas_tet_R):
                acc = zero
                if xi == 6: acc = qd_add(acc, qd_det3(dA[ai], uj, uk, 2))
                if xj == 6: acc = qd_add(acc, qd_det3(ui, dA[aj], uk, 2))
                if xk == 6: acc = qd_add(acc, qd_det3(ui, uj, dA[ak], 2))
                rR[18 + ti] = acc
            for ti, dA in enumerate(bas_tet_I):
                acc = zero
                if xi == 6: acc = qd_add(acc, qd_det3(dA[ai], uj, uk, 2))
                if xj == 6: acc = qd_add(acc, qd_det3(ui, dA[aj], uk, 2))
                if xk == 6: acc = qd_add(acc, qd_det3(ui, uj, dA[ak], 2))
                rI[18 + ti] = acc
        rows_R.append(rR); rows_I.append(rI)
    return len(tris), qd_matrix_rank(rows_R, 2), qd_matrix_rank(rows_I, 2)


def verify_theorem_p1(ar, br, mutate=None):
    nt_p7, rkR_p7, rkI_p7, _, rows_I_p7 = exact_onb_jacobian_ranks_q2(ar, mutate_drop_row=(mutate == "drop_tri"))
    need(nt_p7 == 76, f"p7 triples={nt_p7} != 76")
    need(rkR_p7 == 18, f"p7 real rank={rkR_p7} != 18 (real rigidity)")
    need(rkI_p7 == 15, f"p7 imag rank={rkI_p7} != 15")
    # Complex rank = 18 + 15 = 33, ambient = 42, null = 9 = 8 (SU(3)) + 1 (P7(z))!
    # Explicitly verify exact P7(z) tangent vector v_P7 = (0,0,0) on basis 0, (0,0,1) [pair (1,2)!] on bases 1..6!
    # Check: d/ddelta (1, -1, e^{id} s2) = i (0, 0, s2) = (i/2)[(1,-1,s2) - (1,-1,-s2)] -> off-diag coeff (1,2) is -1!
    # Since n_1 = n_2 = 4 on every basis 1..6, generator (p=1,q=2) shifts r_1 -> 4 i r_2, r_2 -> 4 i r_1,
    # and on basis 1..6 the exact P7(z) direction has uniform entry 1 on slot (1,2) (index 3*x + 2)!
    v_p7 = [(F1, F0) if (x >= 1 and pi == 2) else (F0, F0) for x in range(7) for pi in range(3)]
    if mutate == "bad_vp7":
        v_p7[5] = (Fraction(2), F0)
    for ri, row in enumerate(rows_I_p7):
        dot = (F0, F0)
        for a, b in zip(row, v_p7):
            if a != (F0, F0) and b != (F0, F0):
                dot = qd_add(dot, qd_mul(a, b, 2))
        need(dot == (F0, F0), f"v_p7 not in ker(J_im) at triple {ri}: {dot}")
    # Also verify v_p7 is NOT in the 5D global traceless real symmetric gauge su(3)/so(3)
    # (basis 0 = I_3 fixes all 3 off-diag entries of any real sym H to 0; diag(a,b,-a-b) moves (1,2)
    #  of bases 1,2 by (a+b)/2 - (-a-b) = 3/2(a+b), bases 3,4 by 3/2(a+c), bases 5,6 by 3/2(b+c);
    #  their sum is 3(a+b+c) == 0 != 1+1+1 = 3 -> STRICTLY OUTSIDE su(3)/so(3)!)
    # Verify explicitly by exact rank check of [global_5; v_p7] == 6!
    sym5 = [
        [[1,0,0],[0,-1,0],[0,0,0]],
        [[1,0,0],[0,0,0],[0,0,-1]],
        [[0,1,0],[1,0,0],[0,0,0]],
        [[0,0,1],[0,0,0],[1,0,0]],
        [[0,0,0],[0,0,1],[0,1,0]],
    ]
    g_rows = []
    raw_p7 = [[v for (_, v) in p] for p in ar]
    nrm_p7 = [[qd_vdot(v, v, 2) for v in p] for p in raw_p7]
    for H in sym5:
        gr = []
        for x in range(7):
            for p, q in ((0, 1), (0, 2), (1, 2)):
                # Component along (d r_p = n_p r_q, d r_q = n_q r_p) for d r_p = H r_p is (r_q^T H r_p)/(n_p n_q)
                rp, rq = raw_p7[x][p], raw_p7[x][q]
                Hrp = [qd_add(qd_add(qd_scale(Fraction(H[r][0]), rp[0]), qd_scale(Fraction(H[r][1]), rp[1])),
                              qd_scale(Fraction(H[r][2]), rp[2])) for r in range(3)]
                val = qd_mul(qd_vdot(rq, Hrp, 2), qd_inv(qd_mul(nrm_p7[x][p], nrm_p7[x][q], 2), 2), 2)
                gr.append(val)
        g_rows.append(gr)
    need(qd_matrix_rank(g_rows, 2) == 5, "global su(3)/so(3) gauge rank != 5")
    need(qd_matrix_rank(g_rows + [v_p7], 2) == 6, "v_p7 lies inside global gauge!")

    nt_b6, rkR_b6, rkI_b6, _, _ = exact_onb_jacobian_ranks_q2(br[:6])
    need((nt_b6, rkR_b6, rkI_b6) == (180, 9, 9), f"b6 jac mismatch {(nt_b6, rkR_b6, rkI_b6)}")
    nt_bt, rkR_bt, rkI_bt = exact_b6_tet_jacobian_ranks_q2(br)
    need((nt_bt, rkR_bt, rkI_bt) == (204, 15, 12), f"b6+tet jac mismatch {(nt_bt, rkR_bt, rkI_bt)}")
    return {"p7": (nt_p7, rkR_p7, rkR_p7 + rkI_p7),
            "b6": (nt_b6, rkR_b6, rkR_b6 + rkI_b6),
            "b6_tet": (nt_bt, rkR_bt, rkR_bt + rkI_bt)}


# ==================== 4. Theorem P2: Exact Laurent Ring Q(sqrt(2))[z, z^{-1}] ====================

L0 = {}
L1 = {0: (F1, F0)}
LS2Z = {1: (F0, F1)}  # z * sqrt(2)


def l_add(x, y):
    out = dict(x)
    for k, v in y.items():
        nv = qd_add(out.get(k, (F0, F0)), v)
        if nv == (F0, F0):
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def l_sub(x, y):
    return l_add(x, {k: qd_neg(v) for k, v in y.items()})


def l_mul(x, y):
    out = {}
    for k1, v1 in x.items():
        for k2, v2 in y.items():
            k = k1 + k2
            nv = qd_add(out.get(k, (F0, F0)), qd_mul(v1, v2, 2))
            if nv == (F0, F0):
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def l_scale(fr, x):
    if fr == 0:
        return {}
    return {k: qd_scale(fr, v) for k, v in x.items() if qd_scale(fr, v) != (F0, F0)}


def l_conj(x):
    # Real Q(sqrt(2)) coefficients, unit-circle conj(z^k) = z^{-k}
    return {(-k): v for k, v in x.items()}


def l_vdot(u, v):
    s = L0
    for uk, vk in zip(u, v):
        s = l_add(s, l_mul(l_conj(uk), vk))
    return s


def l_det3(r0, r1, r2):
    t0 = l_sub(l_mul(r1[1], r2[2]), l_mul(r1[2], r2[1]))
    t1 = l_sub(l_mul(r1[0], r2[2]), l_mul(r1[2], r2[0]))
    t2 = l_sub(l_mul(r1[0], r2[1]), l_mul(r1[1], r2[0]))
    return l_add(l_sub(l_mul(r0[0], t0), l_mul(r0[1], t1)), l_mul(r0[2], t2))


def q2_abs_le_upper(x, B):
    """Exact check |a + b*sqrt(2)| <= B (for B: Fraction >= 0) via |a| + |b|*sqrt(2)? No,
    exact check (B - x) >= 0 and (B + x) >= 0 in Q(sqrt(2))!"""
    return (qd_sub((B, F0), x) == (F0, F0) or qd_pos_real(qd_sub((B, F0), x), 2)) and \
           (qd_add((B, F0), x) == (F0, F0) or qd_pos_real(qd_add((B, F0), x), 2))


def laurent_strictly_below_const(p, C_bound):
    """Exact proof that for ALL z in U(1), real Laurent poly p(z) = c_0 + sum_{k>=1} c_k (z^k + z^{-k})
    satisfies p(z) < C_bound (where C_bound is exact (a, b) in Q(sqrt(2))) via triangle inequality:
    c_0 + 2 * sum_{k>=1} |c_k| < C_bound!"""
    s = p.get(0, (F0, F0))
    for k, v in p.items():
        if k > 0:
            need(p.get(-k, (F0, F0)) == v, f"non-real Laurent poly at k={k}")
            av = v if qd_pos_real(v, 2) else qd_neg(v)
            s = qd_add(s, qd_scale(Fraction(2), av))
    return qd_pos_real(qd_sub(C_bound, s), 2)


def laurent_never_zero_on_u1(p):
    """Exact proof that p(z) != 0 for ALL z in U(1) using reverse triangle inequality on |p(z)|^2
    or on the dominant coefficient: |c_k0| > sum_{k != k0} |c_k|!"""
    if not p:
        return False
    # Try reverse triangle inequality directly on p(z)
    items = [(k, v if qd_pos_real(v, 2) else qd_neg(v)) for k, v in p.items()]
    tot = (F0, F0)
    for _, av in items:
        tot = qd_add(tot, av)
    for _, av in items:
        rem = qd_sub(tot, av)
        if qd_pos_real(qd_sub(av, rem), 2):
            return True
    return False


def verify_laurent_povm(lbl, effs):
    """effs = [(w: Fraction, vec)] where each vec has CONSTANT rational norm^2 in Q(sqrt(2))[z,z^-1]."""
    n2s = []
    for a, (wa, va) in enumerate(effs):
        n2 = l_vdot(va, va)
        need(set(n2.keys()) == {0} and n2[0][1] == 0 and n2[0][0] > 0, f"{lbl}[{a}]: non-const norm^2 {n2}")
        n2s.append(n2[0][0])
    for i in range(3):
        for j in range(3):
            acc = L0
            for (wa, va), n2 in zip(effs, n2s):
                acc = l_add(acc, l_scale(wa / n2, l_mul(va[i], l_conj(va[j]))))
            need(acc == (L1 if i == j else L0), f"{lbl}: completeness fail ({i},{j}): {acc}")


def verify_theorem_p2(ar, mutate=None):
    """Exact symbolic proof over Q(sqrt(2))[z, z^{-1}] (|z|=1) of P7(z)."""
    # Map every (a, b) = a + b*sqrt(2) in `ar` to a + b*z*sqrt(2)!
    p7z = []
    for povm in ar:
        ep = []
        for wa, va in povm:
            lv = tuple(l_add({0: (c[0], F0)} if c[0] != 0 else L0,
                             {1: (F0, c[1])} if c[1] != 0 else L0) for c in va)
            ep.append((wa, lv))
        p7z.append(ep)
    if mutate == "bad_basis":
        p7z[1][1] = (F1, (L1, L1, L0))
    for x, p in enumerate(p7z):
        verify_laurent_povm(f"P7(z)[{x}]", p)

    # All 210 pairs strictly distinct for EVERY z in U(1) + exactly 30 exact orth pairs!
    flat = [v for p in p7z for (_, v) in p]
    n2_flat = [l_vdot(v, v)[0][0] for v in flat]
    n_orth = 0
    for i in range(21):
        for j in range(i + 1, 21):
            ip = l_vdot(flat[i], flat[j])
            if ip == L0:
                n_orth += 1
                continue
            n2_ip = l_mul(ip, l_conj(ip))
            need(laurent_strictly_below_const(n2_ip, (n2_flat[i] * n2_flat[j], F0)),
                 f"P7(z) pair ({i},{j}) distinctness triangle bound failed: {n2_ip}")
    need(n_orth == 30, f"P7(z) orth pairs={n_orth} != 30")

    # Exactly 76 coplanar triples vanishing identically in z!
    n_tri = 0
    for i in range(21):
        for j in range(i + 1, 21):
            for k in range(j + 1, 21):
                if l_det3(flat[i], flat[j], flat[k]) == L0:
                    n_tri += 1
    if mutate == "bad_tri_count":
        n_tri += 1
    need(n_tri == 76, f"P7(z) exact coplanar triples={n_tri} != 76")

    # Exact splitting identity v_+^dag w_+- = sqrt(2) * (1 +- z^{-2}) == 0 <=> z^4 == 1!
    ls2 = {0: (F0, F1)}
    lz = {1: (F1, F0)}
    lzm = {-1: (F0, F1)}  # z^{-1} * sqrt(2)
    vp = (L0, ls2, lz)
    wp = (L0, L1, lzm)
    wm = (L0, L1, l_scale(Fraction(-1), lzm))
    ip_pp = l_vdot(vp, wp)
    ip_pm = l_vdot(vp, wm)
    if mutate == "bad_split":
        ip_pp = L0
    need(ip_pp == {0: (F0, F1), -2: (F0, F1)}, f"v+^dag w+ mismatch: {ip_pp}")
    need(ip_pm == {0: (F0, F1), -2: (F0, Fraction(-1))}, f"v+^dag w- mismatch: {ip_pm}")

    # Universal 4 generalized Bob POVMs (3 five-outcome + 1 four-outcome regular tetrahedron)
    b4 = []
    for perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        def mk(a, b, c):
            arr = [L0, L0, L0]; arr[perm[0]] = a; arr[perm[1]] = b; arr[perm[2]] = c; return tuple(arr)
        w_half = Fraction(1, 2) if mutate != "bad_b4_wt" else Fraction(1, 3)
        b4.append([
            (F1, mk(L1, L0, L0)),
            (w_half, mk(L0, ls2, lz)),
            (w_half, mk(L0, ls2, l_scale(Fraction(-1), lz))),
            (w_half, mk(L0, L1, lzm)),
            (w_half, mk(L0, L1, l_scale(Fraction(-1), lzm))),
        ])
    lm1 = {0: (Fraction(-1), F0)}
    b4.append([(Fraction(3, 4), v) for v in ((L1,L1,L1),(L1,L1,lm1),(L1,lm1,L1),(L1,lm1,lm1))])
    for y, p in enumerate(b4):
        verify_laurent_povm(f"P7(z)_B4[{y}]", p)

    # Check ZERO accidental zeros in B4 against P7(z) for ANY z in U(1) + exact 576/2187 uncovered!
    zm = [[[0] * 4 for _ in range(3)] for _ in range(7)]
    for x in range(7):
        for a in range(3):
            ua = p7z[x][a][1]
            for y in range(4):
                bm = 0
                for b, (_, rb) in enumerate(b4[y]):
                    ip = l_vdot(ua, rb)
                    if ip == L0:
                        bm |= 1 << b
                    else:
                        # Prove ip(z) != 0 for EVERY z in U(1)! (No accidental zero at any delta!)
                        # Wait: check whether any single (x,a,y,b) CAN vanish at special delta:
                        # For (1,-1,z s2)^dag (0,1,z^-1 s2) = -1 + 2 z^-2 (|2|>|-1| -> NEVER 0!)
                        # For (1,1,0)^dag (1,1,1) = 2 (const -> NEVER 0!)
                        # For (1,-1,z s2)^dag (1,1,1) = z^-1 s2 (monomial -> NEVER 0!)
                        need(laurent_never_zero_on_u1(ip), f"possible accidental zero at ({x},{a},{y},{b}): {ip}")
                zm[x][a][y] = bm
    full = (31, 31, 31, 15)
    unc = 0
    for wd in itertools.product(range(3), repeat=7):
        if not any((zm[0][wd[0]][y] | zm[1][wd[1]][y] | zm[2][wd[2]][y] | zm[3][wd[3]][y]
                    | zm[4][wd[4]][y] | zm[5][wd[5]][y] | zm[6][wd[6]][y]) == full[y] for y in range(4)):
            unc += 1
    need(unc == 576, f"P7(z) B4 uncovered={unc} != 576")
    return {"orth_pairs": n_orth, "triples": n_tri, "b4_covered": 2187 - unc, "b4_uncovered": unc}


# ==================== 5. Exact Zero-Float Polyhedral Tight-Frame Completeness ====================

def verify_all_polyhedral_frames_exact(mutate=None):
    """Exact zero-float completeness over Q, Q(sqrt(2)), Q(i*sqrt(2)), Q(sqrt(3)), Q(sqrt(5)), Q(sqrt(-3))."""
    q0 = (F0, F0); q1 = (F1, F0); qm1 = (Fraction(-1), F0)
    cnt = 0

    # 1. Standard regular tetrahedron (Q, w=3/4)
    wt_tet = Fraction(3, 4) if mutate != "bad_tet" else Fraction(2, 3)
    verify_povm_qd("tet_std", [(wt_tet, (q1,q1,q1)),(wt_tet,(q1,q1,qm1)),(wt_tet,(q1,qm1,q1)),(wt_tet,(q1,qm1,qm1))], 2)
    cnt += 1

    # 2. Cuboctahedron (6-out, Q, w=1/2)
    cub = [(q1,q1,q0),(q1,qm1,q0),(q1,q0,q1),(q1,q0,qm1),(q0,q1,q1),(q0,q1,qm1)]
    verify_povm_qd("cuboct_6", [(Fraction(1, 2), v) for v in cub], 2)
    cnt += 1

    # 3. Icosahedron (6-out, Q(sqrt(5)), w=1/2), Dodecahedron (10-out, w=3/10), & ALL 5 inscribed tetrahedra!
    phi = (Fraction(1, 2), Fraction(1, 2))      # (1 + sqrt(5))/2
    mphi = (Fraction(-1, 2), Fraction(-1, 2))
    iphi = (Fraction(-1, 2), Fraction(1, 2))    # (sqrt(5) - 1)/2 = 1/phi
    ico = [(q0,q1,phi),(q0,q1,mphi),(phi,q0,q1),(mphi,q0,q1),(q1,phi,q0),(q1,mphi,q0)]
    verify_povm_qd("icosa_6", [(Fraction(1, 2), v) for v in ico], 5)
    cnt += 1
    dodec = [(q1,q1,q1),(q1,q1,qm1),(q1,qm1,q1),(q1,qm1,qm1),
             (q0,iphi,phi),(q0,iphi,mphi),(phi,q0,iphi),(mphi,q0,iphi),(iphi,phi,q0),(iphi,mphi,q0)]
    wt_dod = Fraction(3, 10) if mutate != "bad_dodec" else Fraction(1, 3)
    verify_povm_qd("dodec_10", [(wt_dod, v) for v in dodec], 5)
    cnt += 1
    n_inscr = 0
    for comb in itertools.combinations(range(10), 4):
        vs = [dodec[i] for i in comb]
        ok = True
        for a in range(4):
            na = qd_vdot(vs[a], vs[a], 5)
            for b in range(a + 1, 4):
                ip = qd_vdot(vs[a], vs[b], 5)
                if qd_scale(Fraction(9), qd_mul(ip, ip, 5)) != qd_mul(na, qd_vdot(vs[b], vs[b], 5), 5):
                    ok = False; break
            if not ok: break
        if ok:
            verify_povm_qd(f"tet_h3_{n_inscr}", [(Fraction(3, 4), v) for v in vs], 5)
            n_inscr += 1; cnt += 1
    need(n_inscr == 5, f"expected 5 inscribed tetrahedra in dodecahedron, got {n_inscr}")

    # 4. Real 60-deg trine + e_0 (Q(sqrt(3)), w=(1, 2/3, 2/3, 2/3))
    s3h = (F0, Fraction(1, 2)); ms3h = (F0, Fraction(-1, 2)); mh = (Fraction(-1, 2), F0)
    verify_povm_qd("trineR_60", [(F1,(q1,q0,q0)),(Fraction(2,3),(q0,q1,q0)),
                                 (Fraction(2,3),(q0,mh,s3h)),(Fraction(2,3),(q0,mh,ms3h))], 3)
    cnt += 1

    # 5. 5-outcome skew-crosses r in {sqrt(2), 2, phi, i*sqrt(2)} (w=(1, 1/2, 1/2, 1/2, 1/2))
    for nm, D, rv in [("s2", 2, (F0, F1)), ("2", 2, (Fraction(2), F0)),
                      ("phi", 5, phi), ("is2", -2, (F0, F1))]:
        mrv = qd_neg(rv)
        verify_povm_qd(f"cross5_{nm}", [(F1,(q1,q0,q0)),(Fraction(1,2),(q0,q1,rv)),
                                        (Fraction(1,2),(q0,q1,mrv)),(Fraction(1,2),(q0,rv,q1)),
                                        (Fraction(1,2),(q0,mrv,q1))], D)
        cnt += 1

    # 6. Complex Eisenstein trine + e_2 & Hesse SIC-9 over Q(sqrt(-3)) (D = -3)
    w_e = (Fraction(-1, 2), Fraction(1, 2))
    w2_e = (Fraction(-1, 2), Fraction(-1, 2))
    verify_povm_qd("trineC_e2", [(F1,(q0,q0,q1)),(Fraction(2,3),(q1,qm1,q0)),
                                 (Fraction(2,3),(q1,qd_neg(w_e),q0)),(Fraction(2,3),(q1,qd_neg(w2_e),q0))], -3)
    cnt += 1
    sic9 = []
    for i in range(3):
        for j in range(i + 1, 3):
            for wk in (q1, w_e, w2_e):
                v = [q0, q0, q0]; v[i] = q1; v[j] = qd_neg(wk); sic9.append((Fraction(1, 3), tuple(v)))
    if mutate == "bad_sic9":
        sic9[0] = (Fraction(1, 2), sic9[0][1])
    verify_povm_qd("hesse_sic9", sic9, -3)
    cnt += 1

    # 7. Real 5x11 two 8-outcome POVMs from frozen followup/real-analogue-game.json over Q
    r5_d = load_strict_json(ROOT / "followup" / "real-analogue-game.json")
    n8 = 0
    for pv in req_list(r5_d["bob"], "r5_bob"):
        if len(pv) == 8:
            effs = []
            for e in pv:
                wn, wd = req_int(e["weight"][0], "wn", lo=1), req_int(e["weight"][1], "wd", lo=1)
                vv = tuple((Fraction(req_int(c, "vc")), F0) for c in e["vector"])
                n2 = sum((c[0] * c[0] for c in vv), F0)
                effs.append((Fraction(wn, wd) * n2, vv))
            verify_povm_qd(f"real5x11_8out_{n8}", effs, 2)
            n8 += 1; cnt += 1
    need(n8 == 2, f"expected 2 eight-outcome POVMs in Real 5x11, got {n8}")
    return cnt


# ==================== 6. Strict JSON Receipt Audits ====================

def verify_mu_cut_order(src_text=None):
    if src_text is None:
        p = ROOT / "round5" / "lib8to11" / "e57_exact_core.py"
        need(p.is_file(), f"missing {p}")
        src_text = p.read_text(encoding="utf-8")
    i0 = src_text.index("def run_cg_rigorous(")
    body = src_text[i0:i0 + 4000]
    pc = body.rfind("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)")
    ps = body.rfind("msum = float(mu.sum())")
    need(0 <= pc < ps, f"mu_cut ordering failed ({pc}, {ps})")


def audit_p7_jac_receipt(d, p1_info, ci_sha):
    req_dict(d, "jac_receipt")
    need(req_int(d["round"], "round") == 8 and req_int(d["wave"], "wave") == 2, "round/wave mismatch")
    need(d["source_peres_cert_sha256"] == PERES_REAL_SHA256, "source SHA mismatch")
    need(d["p7_imag_cert_sha256"] == ci_sha, "p7_imag SHA mismatch")
    ps = req_dict(d["p7_imag_summary"], "p7_imag_summary")
    need(req_int(ps["fwd_uncovered"], "fwd") == 0 and req_int(ps["rev_uncovered"], "rev") == 0, "p7i uncov != 0")
    need(ps["drop1_bob_uncovered"] == [36, 36, 36, 36, 36, 36, 48], "p7i drop1 mismatch")
    need(req_bool(ps["peres33_imag_ks_uncolorable"], "ks") is True, "p33i KS not True")
    jac_list = req_list(req_key(d, "coplanarity_jacobians", "jac"), "jacs", exact_len=8)
    jacs = {req_key(req_dict(j, "jac_row"), "name", "jac_row"): j for j in jac_list}
    expected_jac_names = {
        "p7_real", "p7_complex", "p7_imag_complex",
        "b6_real", "b6_complex", "b6_plus_tet_real", "b6_plus_tet_complex", "b6i_plus_tet_complex",
    }
    need(set(jacs.keys()) == expected_jac_names, f"jac names mismatch: {sorted(jacs.keys())}")
    need(req_int(jacs["p7_real"]["jacobian_rank"], "p7r") == p1_info["p7"][1], "p7_real rank mismatch")
    need(req_int(jacs["p7_real"]["nontrivial_deform_dim"], "p7r_nt") == 0, "p7_real nontriv != 0")
    need(req_int(jacs["p7_complex"]["jacobian_rank"], "p7c") == p1_info["p7"][2], "p7_complex rank mismatch")
    need(req_int(jacs["p7_complex"]["nontrivial_deform_dim"], "p7c_nt") == 1, "p7_complex nontriv != 1")
    need(req_int(jacs["b6_real"]["jacobian_rank"], "b6r") == p1_info["b6"][1], "b6_real rank mismatch")
    need(req_int(jacs["b6_complex"]["jacobian_rank"], "b6c") == p1_info["b6"][2], "b6_complex rank mismatch")
    need(req_int(jacs["b6_plus_tet_real"]["jacobian_rank"], "btr") == p1_info["b6_tet"][1], "bt_real rank mismatch")
    need(req_int(jacs["b6_plus_tet_complex"]["jacobian_rank"], "btc") == p1_info["b6_tet"][2], "bt_complex rank mismatch")
    sw = req_list(d["p7_delta_sweep"], "p7_sweep", min_len=10)
    for r in sw:
        need(req_int(r["n_lines"], "nl") == 85, "P7(delta) n_lines != 85")
        need(req_int(r["n_orth_pairs"], "no") == 30, "P7(delta) orth != 30")
        need(req_int(r["four_povm_uncovered"], "4pu") == 576, "P7(delta) 4-POVM uncov != 576")
        if req_bool(r["is_z4_eq_1"], "z4"):
            need(req_int(r["e0_plane_2ray_pairs"], "2r") == 2, "z^4=1 should have 2 orth pairs in e0 perp")
        else:
            need(req_int(r["e0_plane_2ray_pairs"], "2r") == 0, "z^4!=1 should have 0 orth pairs in e0 perp")
    return len(sw)


def audit_polyhedral_receipt(d):
    req_dict(d, "poly_receipt")
    need(req_int(d["round"], "round") == 8 and req_int(d["wave"], "wave") == 2, "poly round/wave")
    libs = req_list(d["libraries"], "libraries", min_len=10)
    need(req_int(d["n_libraries"], "n_lib") == len(libs), "n_libraries mismatch")
    tot_t = 0; tot_a = 0; tot_ra = 0
    for lb in libs:
        req_dict(lb, "lib")
        is_r = req_bool(lb["is_real"], "is_real")
        als = req_list(lb["alarms_lt_45"], "al45")
        rals = req_list(lb["real_alarms_lt_49"], "ral49")
        tot_a += len(als); tot_ra += len(rals)
        for mk, sv in req_dict(lb["shapes"], "shapes").items():
            tot_t += req_int(sv["tested"], f"{mk}.tested", lo=0)
            bp = sv["best_prod"]
            if bp is not None:
                req_int(bp, f"{mk}.best_prod", lo=1)
                need(bp >= 45 or len(als) > 0, f"{lb['library']} {mk}: prod {bp} < 45 without alarm!")
                if is_r:
                    need(bp >= 49 or len(rals) > 0, f"{lb['library']} {mk}: real prod {bp} < 49 without alarm!")
    need(req_int(d["total_alice_tuples_tested"], "tot_t") == tot_t, "total_alice_tuples_tested mismatch")
    need(req_int(d["total_alarms_lt_45"], "tot_a") == tot_a and tot_a == 0, f"unescalated <45 alarm ({tot_a})")
    need(req_int(d["total_real_alarms_lt_49"], "tot_ra") == tot_ra and tot_ra == 0, f"unescalated real <49 alarm ({tot_ra})")
    return len(libs), tot_t


def audit_synth_receipt(d):
    req_dict(d, "synth_receipt")
    need(req_int(d["round"], "round") == 8 and req_int(d["wave"], "wave") == 2, "synth round/wave")
    need(req_num(d["mu_cut"], "mu_cut") == 1e-9, "mu_cut != 1e-9")
    thr = req_dict(req_key(d, "strict_thresholds", "synth"), "strict_thresholds")
    wt = req_num(req_key(thr, "w_min", "thr"), "w_min", lo=0.0)
    ot = req_num(req_key(thr, "ov_max", "thr"), "ov_max", lo=0.0, hi=1.0)
    ct = req_num(req_key(thr, "comp_err_max", "thr"), "comp_err_max", lo=0.0)
    s3t = req_num(req_key(thr, "s3_min", "thr"), "s3_min", lo=0.0)  # explicitly pinned!
    fd = req_dict(d["fd_cross_repulsion"], "fd")
    need(req_num(fd["rel_err"], "fd.rel", lo=0.0) < 1e-7, "FD cross repulsion rel_err >= 1e-7")
    ctrls = req_dict(d["live_recovery_controls"], "ctrls")
    for nm in ("peres33_7x7_real", "p7_imag_7x7_complex"):
        rc = req_dict(ctrls[nm], nm)
        for rk in ("fixed_I3_0p12", "joint_G_0p12", "joint_G_0p20"):
            rv = req_dict(rc[rk], f"{nm}.{rk}")
            need(req_bool(rv["recovered_ok"], "ok") is True, f"{nm}.{rk} failed")
            need(req_int(rv["recovered_uncovered"], "unc") == 0, f"{nm}.{rk} uncov != 0")
            need(req_num(rv["recovered_max_zero_amp"], "mz", lo=0.0) < 1e-10, f"{nm}.{rk} mz >= 1e-10")

    ea = req_dict(d["engine_a"], "engine_a")
    aruns = req_list(ea["runs"], "ea.runs", min_len=1)
    need(req_int(ea["n_runs"], "ea.n") == len(aruns), "ea n_runs mismatch")
    ns_a = sum(1 for r in aruns if req_bool(r["strict_valid"], "sv"))
    need(req_int(ea["n_strict_valid"], "ea.ns") == ns_a, "ea n_strict mismatch")
    need(req_int(ea["n_soft_only"], "ea.nf") == len(aruns) - ns_a, "ea n_soft mismatch")
    need(req_int(ea["n_collapsed_le6_rays"], "ea.col") == sum(1 for r in aruns if req_int(r["n_distinct_rays"], "nr") <= 6), "ea col mismatch")
    need(req_int(ea["alarms_lt_45"], "ea.a45") == 0 and req_int(ea["alarms_real_lt_49"], "ea.a49") == 0, "ea alarms != 0")
    for r in aruns:
        if r["strict_valid"]:
            need(req_num(r["w_min"], "w") >= wt - 1e-6 and req_num(r["ov_max"], "o") <= ot + 1e-6 and req_num(r["comp_err"], "c") <= ct * 1.01, "ea strict violation")
        need(not req_bool(r["alarm_lt_45"], "a45") and not req_bool(r["alarm_real_lt_49"], "a49"), "ea run alarm")

    eb = req_dict(d["engine_b"], "engine_b")
    batches = req_list(eb["batches"], "eb.batches", min_len=1)
    need(req_int(eb["n_batches"], "eb.nb") == len(batches), "eb n_batches mismatch")
    tp = 0; ts = 0; tnu = 0
    for b in batches:
        ask = req_bool(b["allow_skew_3x3"], "ask")
        ps = req_list(b["patterns"], "pats")
        np_b = req_int(b["n_patterns_solved"], "np")
        ns_b = req_int(b["n_strict_valid"], "ns")
        nf_b = req_int(b["n_soft_only"], "nf")
        nnu_b = req_int(b["n_patterns_with_non_unitary_block"], "nnu")
        need(np_b == len(ps) and ns_b + nf_b == np_b, f"{b['tag']}: count mismatch")
        if not ask:
            need(nnu_b == 0, f"{b['tag']}: unitary batch has nonU={nnu_b}")
        str_ps = []
        for p in ps:
            sv = req_bool(p["strict_valid"], "sv")
            s3 = req_num(req_list(p["schmidt"], "sch", exact_len=3)[2], "s3", lo=0.0)
            ok_thr = (req_num(p["alice_w_min"], "aw") >= wt - 1e-9 and req_num(p["bob_w_min"], "bw") >= wt - 1e-9
                      and req_num(p["alice_ov_max"], "ao") <= ot + 1e-9 and req_num(p["bob_ov_max"], "bo") <= ot + 1e-9
                      and req_num(p["comp_err"], "ce") <= ct and s3 > s3t)
            need(sv == ok_thr, f"{b['tag']} pat {p['pat_id']}: strict_valid={sv} != threshold check {ok_thr}")
            if sv:
                str_ps.append(p)
            if req_bool(p["has_non_unitary_block"], "hnu"):
                need(ask, f"{b['tag']}: non-U pat inside unitary batch")
            mz = req_num(p["max_zero_amp"], "mz", lo=0.0)
            need(mz >= 1e-4, f"{b['tag']}: unescalated low max_zero_amp={mz}")
        need(len(str_ps) == ns_b, f"{b['tag']}: strict count mismatch")
        # Verify BOTH best_strict_* and best_all_* directly against patterns[]!
        exp_am = round(min(p["max_zero_amp"] for p in ps), 6) if ps else None
        exp_ar = round(min(p["rms_zero_amp"] for p in ps), 6) if ps else None
        exp_sm = round(min(p["max_zero_amp"] for p in str_ps), 6) if str_ps else None
        exp_sr = round(min(p["rms_zero_amp"] for p in str_ps), 6) if str_ps else None
        need(b["best_all_max_zero_amp"] == exp_am and b["best_all_rms_zero_amp"] == exp_ar, f"{b['tag']}: best_all mismatch")
        need(b["best_strict_max_zero_amp"] == exp_sm and b["best_strict_rms_zero_amp"] == exp_sr, f"{b['tag']}: best_strict mismatch")
        need(req_int(b["alarms_lt_45"], "a45") == 0 and req_int(b["alarms_real_lt_49"], "a49") == 0, f"{b['tag']}: alarms != 0")
        tp += np_b; ts += ns_b; tnu += nnu_b
    need(req_int(eb["total_patterns_optimized"], "tp") == tp, "eb tp mismatch")
    need(req_int(eb["total_strict_valid"], "ts") == ts and req_int(eb["total_soft_only"], "tf") == tp - ts, "eb ts mismatch")
    need(req_int(eb["total_patterns_with_non_unitary_3x3_block"], "tnu") == tnu, "eb tnu mismatch")
    need(req_int(eb["alarms_lt_45"], "ba45") == 0 and req_int(eb["alarms_real_lt_49"], "ba49") == 0, "eb alarms != 0")
    return len(aruns), ns_a, len(batches), tp, ts, tnu


# ==================== 7. 32 Hostile Negative Controls ====================

def run_negative_controls(ar, br, p1_info, ci_sha, d_jac, d_poly, d_syn):
    n_ok = 0
    def expect_fail(name, fn):
        nonlocal n_ok
        try:
            fn()
        except CertError:
            n_ok += 1; return
        raise AssertionError(f"NEGATIVE CONTROL ACCEPTED: {name}")

    # 1-8: JSON & strict types
    expect_fail("dup_key", lambda: strict_json_loads('{"x":1,"x":2}'))
    expect_fail("nan", lambda: strict_json_loads('{"x":NaN}'))
    expect_fail("inf", lambda: strict_json_loads('{"x":Infinity}'))
    expect_fail("ninf", lambda: strict_json_loads('{"x":-Infinity}'))
    expect_fail("bool_int", lambda: req_int(True, "x"))
    expect_fail("float_int", lambda: req_int(2.0, "x"))
    expect_fail("none_int", lambda: req_int(None, "x"))
    expect_fail("bool_num", lambda: req_num(False, "x"))
    # 9-14: Real & complex Peres-33 / P7(i) game + KS mutations
    expect_fail("real_drop_bob", lambda: verify_peres_real_and_imag("real_drop_bob"))
    expect_fail("imag_bad_wt", lambda: verify_peres_real_and_imag("imag_bad_wt"))
    expect_fail("imag_bad_vec", lambda: verify_peres_real_and_imag("imag_bad_vec"))
    expect_fail("imag_drop_bob", lambda: verify_peres_real_and_imag("imag_drop_bob"))
    expect_fail("imag_zero_barg", lambda: verify_peres_real_and_imag("imag_zero_barg"))
    expect_fail("ks_drop_bases", lambda: verify_peres_real_and_imag("ks_drop_bases"))
    # 15-16: Theorem P1 Jacobian mutations
    expect_fail("p1_drop_tri", lambda: verify_theorem_p1(ar, br, "drop_tri"))
    expect_fail("p1_bad_vp7", lambda: verify_theorem_p1(ar, br, "bad_vp7"))
    # 17-20: Theorem P2 Laurent ring mutations
    expect_fail("p2_bad_basis", lambda: verify_theorem_p2(ar, "bad_basis"))
    expect_fail("p2_bad_tri_count", lambda: verify_theorem_p2(ar, "bad_tri_count"))
    expect_fail("p2_bad_split", lambda: verify_theorem_p2(ar, "bad_split"))
    expect_fail("p2_bad_b4_wt", lambda: verify_theorem_p2(ar, "bad_b4_wt"))
    # 21-23: Polyhedral tight-frame mutations
    expect_fail("poly_bad_tet", lambda: verify_all_polyhedral_frames_exact("bad_tet"))
    expect_fail("poly_bad_dodec", lambda: verify_all_polyhedral_frames_exact("bad_dodec"))
    expect_fail("poly_bad_sic9", lambda: verify_all_polyhedral_frames_exact("bad_sic9"))
    # 24-32: Source-order & JSON receipt tampering
    expect_fail("mu_cut_order", lambda: verify_mu_cut_order("def run_cg_rigorous():\n msum = float(mu.sum())\n mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)\n"))
    j1 = copy.deepcopy(d_jac); j1["p7_imag_cert_sha256"] = "0" * 64
    expect_fail("jac_bad_sha", lambda: audit_p7_jac_receipt(j1, p1_info, ci_sha))
    j2 = copy.deepcopy(d_jac); j2["coplanarity_jacobians"][0]["jacobian_rank"] = 17
    expect_fail("jac_bad_rk", lambda: audit_p7_jac_receipt(j2, p1_info, ci_sha))
    j3 = copy.deepcopy(d_jac); j3["p7_delta_sweep"][0]["four_povm_uncovered"] = 540
    expect_fail("jac_bad_4p", lambda: audit_p7_jac_receipt(j3, p1_info, ci_sha))
    p1 = copy.deepcopy(d_poly); p1["total_real_alarms_lt_49"] = 1
    expect_fail("poly_bad_alarm", lambda: audit_polyhedral_receipt(p1))
    s1 = copy.deepcopy(d_syn); del s1["strict_thresholds"]["s3_min"]
    expect_fail("syn_missing_s3min", lambda: audit_synth_receipt(s1))
    s2 = copy.deepcopy(d_syn); s2["fd_cross_repulsion"]["rel_err"] = 1e-4
    expect_fail("syn_bad_fd", lambda: audit_synth_receipt(s2))
    s3 = copy.deepcopy(d_syn); s3["engine_b"]["batches"][0]["best_strict_max_zero_amp"] = 0.001
    expect_fail("syn_bad_strict_min", lambda: audit_synth_receipt(s3))
    s4 = copy.deepcopy(d_syn)
    for b in s4["engine_b"]["batches"]:
        if not b["allow_skew_3x3"]:
            b["n_patterns_with_non_unitary_block"] = 1; break
    expect_fail("syn_unit_nonu", lambda: audit_synth_receipt(s4))
    return n_ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    t0 = time.time()

    check_ast_stdlib_only(Path(__file__).resolve())
    print("[1/6] AST stdlib-only & -O/PYTHONOPTIMIZE guard: PASS")

    ar, br, ci_sha, nz, barg = verify_peres_real_and_imag()
    print(f"[2/6] Exact zero-float Peres-33 7x7 (Q(sqrt2)) & P7(i) 7x7 (Q(i*sqrt2)): PASS "
          f"(0/2187 fwd, 0/2916 rev, nZ={nz}, Bargmann Im={barg[1]}*sqrt(2) [|Im|^2=25/512], Peres-33(i) KS UNSAT)")

    p1 = verify_theorem_p1(ar, br)
    print(f"[3/6] Theorem P1 exact Q(sqrt2) Gaussian-elim Jacobians: PASS "
          f"(p7: rkR=18[nontriv=0], rkC=33[nontriv=1, v_P7 in ker outside su(3)/so(3)]; b6: 9/18; b6+tet: 15/27)")

    p2 = verify_theorem_p2(ar)
    print(f"[4/6] Theorem P2 exact symbolic Q(sqrt2)[z,z^-1] P7(z): PASS "
          f"(210 distinct pairs all z in U(1), {p2['orth_pairs']} orth, {p2['triples']} tris, "
          f"v+^dag w_+-=sqrt2(1+-z^-2), B4={p2['b4_covered']}/2187 [{p2['b4_uncovered']} uncov, 0 accidental zeros])")

    n_pf = verify_all_polyhedral_frames_exact()
    print(f"[5/6] Exact zero-float completeness of {n_pf} core polyhedral tight-frame POVMs "
          f"(Q, Q(sqrt2), Q(i*sqrt2), Q(sqrt3), Q(sqrt5), Q(sqrt(-3))): PASS")

    verify_mu_cut_order()
    d_jac = load_strict_json(RES_DIR / "p7_deform_and_jac_r8.json")
    d_poly = load_strict_json(RES_DIR / "polyhedral_sweep_r8.json")
    d_syn = load_strict_json(RES_DIR / "peres_synth_r8.json")
    n_sw = audit_p7_jac_receipt(d_jac, p1, ci_sha)
    n_lib, n_tup = audit_polyhedral_receipt(d_poly)
    an, ans, bnb, bnp, bns, bnu = audit_synth_receipt(d_syn)
    print(f"[6/6] Strict JSON receipt audits (P7_sweep={n_sw}, poly={n_lib} libs/{n_tup} tuples, "
          f"A={an}[{ans} strict], B={bnb} batches/{bnp} pats[{bns} strict, {bnu} nonU], 0 alarms): PASS")

    if args.selftest:
        nn = run_negative_controls(ar, br, p1, ci_sha, d_jac, d_poly, d_syn)
        print(f"[SELFTEST] {nn}/{nn} hostile negative controls REJECTED as required: PASS")

    print(f"ALL CHECKS PASSED in {time.time() - t0:.2f}s (Python {sys.version.split()[0]}, stdlib-only).")


if __name__ == "__main__":
    main()
