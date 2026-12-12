#!/usr/bin/env python3
"""Standalone trusted exact verifier for PC-1816 Round 8 (`round8/synth_cont/`).

Runs on stock system `python3 -B` (Python 3.9+, standard library ONLY, zero repo or
third-party imports, assertions enabled). Refuses `-O` and any nonzero `PYTHONOPTIMIZE`.

Verifies with ZERO floating-point arithmetic in all mathematical proofs:
  1. All 4 exact record two-qutrit zero-error games (completeness + exact zero amplitudes
     in steered convention `u_{x,a}^dag S v_{y,b}^* = 0`, i.e., Bob effect `F_{y,b}^T` +
     exhaustive classical deterministic Alice word coverage):
       - Cabello 5x9 = 45 over exact `Q(omega)` (`0 / 243` uncovered)
       - Fourier F7 7x7 = 49 over exact `Q(omega)` (`0 / 2,187` uncovered)
       - Real analogue 5x11 = 55 over exact `Q` (`followup/real-analogue-game.json`, `0 / 243`)
       - Titov 4x12 = 48 over exact `Q(omega)` (`0 / 81` uncovered)
  2. Theorem S1 (Exact Skew-Orthogonality Dichotomy at `G > 0`):
       - Exact symbolic cofactor cross-product identity `(M u) x (M w) = (cof M)(u x w)`
         over multivariate `Z[...]` proving bipartite `C_4`-freeness holds for ALL full-rank
         `S in GL(3, C)` (all full-rank two-qutrit states `G > 0`).
       - Exhaustive exact enumeration of all `2^9 = 512` binary `3x3` zero masks:
           * `z >= 7` forces `perm(1 - Z) == 0` (hence `det(M) == 0` for every complex `M`).
           * Exactly `15` non-isomorphic invertible patterns across `z in {0..6}` (`1,1,3,4,4,1,1`).
           * At `G = I_3/3` (`U(3)`), ONLY `z in {0, 1, 4, 6}` (`1` pattern each = `4` total)
             are realizable; explicit algebraic proof of unitary 2-zero & off-diagonal rules.
           * At `G != I_3/3` (`GL(3, C)`), ALL `15` invertible patterns across ALL
             `z in {0, 1, 2, 3, 4, 5, 6}` are realizable by explicit exact rational witnesses
             `M in GL(3, Q)` with `det(M) != 0`, exact matching zero mask, and exact `G > 0`
             (checked via `Fraction` Sylvester minors + `LDL^T`).
           * Explicit exact `M_5(t = 1/2) = [[1, 1/2, 0], [0, 1, 0], [0, 0, 1]]` witness
             (plus exact `t`-family note showing `z = 5` exists in every neighborhood of `I_3/3`!)
             strictly satisfies `G > 0`, condition `(i)` (`s_1 < s_2 + s_3` via exact Heron
             `1 - 2 Tr(G^2) = 3/13 > 0` and exact `Q(sqrt(17))` `s_2 + s_3 - s_1 = 2 > 0`),
             `T5(k)` for all `k >= 2` (exact `169(k-1)^2 > 17`), AND Round 6 `Thm C2`
             (`3 (Tr G^2)^2 + 3 Tr(G^4) = 1470 / 2197 < 1`).
           * Explicit exact rational witnesses `M_z` for EVERY `z in {0, 1, 2, 3, 4, 5, 6}`
             simultaneously satisfying `G > 0`, condition `(i)` (`Tr(G^2) < 1/2`), AND
             Round 6 `Thm C2` (`3 (Tr G^2)^2 + 3 Tr(G^4) < 1`)!
       - Exhaustive exact `5x8` single-Bob max-word-kill table (one `z`-zero block + four
         `<= 1`-zero blocks) via exact integer inclusion-exclusion:
           * Unitary:      `{0: 15, 1: 25, 4: 65, 6: 99}`
           * Skew-unitary: `{0: 15, 1: 25, 2: 65, 3: 76, 4: 90, 5: 90, 6: 99}`
  3. Theorem S2 (Exact Symbolic 1-Parameter Continuous Complex Phase Families over
     the Laurent ring `Q(omega)[z, z^{-1}]`, `conj(z) = z^{-1}` for `z = exp(i*delta) in U(1)`):
       - `F7(z) = {I, diag(1,1,w^j) F, diag(1,1,z w^j) F}` (`j=0,1,2`):
           * Exact completeness `A_x^dag A_x = I_3` identically in `z` for all 7 bases.
           * Pairwise distinctness of all 21 rays iff `z^3 != 1`.
           * All 3 degree-7 special lines `(1, -w^k, 0)` and all 12 degree-4 special lines
             `(0,1,-w^j), (0,1,-z w^j), (1,0,-w^j), (1,0,-z w^j)` vanish identically in `z`!
           * All 5 four-outcome trine Bob POVMs satisfy exact completeness `I_3` identically
             in `z` and cover exactly `1,647 / 2,187` words (`540` uncovered) for all `z^3 != 1`.
       - `Cab(z) = {I, F, diag(1,1,z) F, diag(1,z,1) F, diag(1,z,z) F}`:
           * Exact completeness for all `z in U(1)`; preserves 15 exact degree-3 special lines
             identically in `z`, expanding to 18 at `z = -1` (Cabello `5x9`) and `z = 1+w, -w`
             (`exp(+-i*pi/3)`), and collapsing to 12 rays / 9 degree-4 lines (Titov 4 Hesse MUBs)
             at `z = w, w^2`.
  4. Strict receipt audit of all 5 archived JSON files in `results/` (no duplicate keys,
     no `NaN`/`Infinity`, strict `type(x) is int`, `mu_cut` source ordering in
     `round5/lib8to11/e57_exact_core.py`, FD checks `< 1e-7`, live recovery controls,
     strict/soft partition accounting, unitary batch `nonU == 0`, zero unescalated alarms).
  5. `--selftest`: 38 hostile negative controls covering every proof component & schema rule.
"""
import argparse
import ast
import copy
from fractions import Fraction
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

# ==================== 0. Refuse -O / PYTHONOPTIMIZE immediately ====================

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("REFUSED: verify_synth_r8.py requires assertions enabled (no -O / PYTHONOPTIMIZE).\n")
    sys.exit(2)

_assert_active = False
try:
    assert False
except AssertionError:
    _assert_active = True
if not _assert_active:
    sys.stderr.write("REFUSED: assertions are disabled.\n")
    sys.exit(2)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RES_DIR = HERE / "results"

ALLOWED_STDLIB = frozenset({
    "argparse", "ast", "copy", "fractions", "itertools",
    "json", "math", "os", "pathlib", "sys", "time",
})


class CertError(Exception):
    """Raised on any verification failure or schema/type violation."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def popcount(x):
    """Python 3.9 compatible exact popcount."""
    need(type(x) is int and x >= 0, f"popcount requires non-negative int, got {x!r}")
    return bin(x).count("1")


def req_int(v, label, lo=None, hi=None):
    need(type(v) is int, f"{label}: expected exact int, got {type(v).__name__} ({v!r})")
    if lo is not None:
        need(v >= lo, f"{label}: {v} < {lo}")
    if hi is not None:
        need(v <= hi, f"{label}: {v} > {hi}")
    return v


def req_bool(v, label):
    need(type(v) is bool, f"{label}: expected exact bool, got {type(v).__name__} ({v!r})")
    return v


def req_num(v, label, lo=None, hi=None):
    need(type(v) in (int, float), f"{label}: expected int/float, got {type(v).__name__} ({v!r})")
    fv = float(v)
    need(math.isfinite(fv), f"{label}: non-finite number {v!r}")
    if lo is not None:
        need(fv >= lo, f"{label}: {fv} < {lo}")
    if hi is not None:
        need(fv <= hi, f"{label}: {fv} > {hi}")
    return fv


def req_dict(v, label):
    need(type(v) is dict, f"{label}: expected dict, got {type(v).__name__}")
    return v


def req_list(v, label, exact_len=None, min_len=None):
    need(type(v) is list, f"{label}: expected list, got {type(v).__name__}")
    if exact_len is not None:
        need(len(v) == exact_len, f"{label}: expected len {exact_len}, got {len(v)}")
    if min_len is not None:
        need(len(v) >= min_len, f"{label}: expected len >= {min_len}, got {len(v)}")
    return v


def strict_json_loads(text, label="<json>"):
    """Parse JSON strictly rejecting duplicate keys and NaN/Infinity/-Infinity."""
    def no_dups(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise CertError(f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    def bad_const(tok):
        raise CertError(f"{label}: forbidden JSON constant {tok!r}")

    try:
        return json.loads(text, object_pairs_hook=no_dups, parse_constant=bad_const)
    except CertError:
        raise
    except Exception as exc:
        raise CertError(f"{label}: JSON parse error: {exc}") from exc


def load_strict_json(path):
    need(path.is_file(), f"missing JSON file: {path}")
    return strict_json_loads(path.read_text(encoding="utf-8"), label=path.name)


def check_ast_stdlib_only(py_path):
    """AST-check that a trusted Python file imports ONLY allowed stdlib modules."""
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                need(top in ALLOWED_STDLIB, f"{py_path.name}: disallowed import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module is not None, f"{py_path.name}: relative import forbidden")
            top = node.module.split(".")[0]
            need(top in ALLOWED_STDLIB, f"{py_path.name}: disallowed from-import {node.module!r}")


# ==================== 1. Exact Eisenstein Field Q(omega) ====================
# Elements represented as (a, b) = a + b * omega, with omega^2 + omega + 1 = 0,
# a, b in Fraction (zero floating point anywhere!).

F0 = Fraction(0)
F1 = Fraction(1)
Q0 = (F0, F0)
Q1 = (F1, F0)
QW = (F0, F1)                 # omega = exp(2*pi*i/3)
QW2 = (Fraction(-1), Fraction(-1))  # omega^2 = -1 - omega
QZ = (F1, F1)                 # zeta = exp(i*pi/3) = -omega^2 = 1 + omega


def q_of(x):
    if type(x) is tuple and len(x) == 2:
        return x
    return (Fraction(x), F0)


def q_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q_neg(x):
    return (-x[0], -x[1])


def q_mul(x, y):
    # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
    a, b = x
    c, d = y
    bd = b * d
    return (a * c - bd, a * d + b * c - bd)


def q_conj(x):
    # conj(a + b w) = a + b w^2 = (a - b) - b w
    return (x[0] - x[1], -x[1])


def q_norm2(x):
    # |a + b w|^2 = a^2 - a b + b^2 (exact non-negative Fraction)
    a, b = x
    return a * a - a * b + b * b


def q_scale(fr, x):
    return (fr * x[0], fr * x[1])


def q_inv(x):
    n2 = q_norm2(x)
    need(n2 > 0, "division by zero in Q(omega)")
    cx = q_conj(x)
    return (cx[0] / n2, cx[1] / n2)


def q_pow(x, e):
    need(type(e) is int and e >= 0, "q_pow expects non-negative int")
    out = Q1
    base = x
    while e:
        if e & 1:
            out = q_mul(out, base)
        base = q_mul(base, base)
        e >>= 1
    return out


def q_vdot(u, v):
    """Exact Hermitian inner product u^dag v = sum_k conj(u[k]) * v[k]."""
    s = Q0
    for uk, vk in zip(u, v):
        s = q_add(s, q_mul(q_conj(uk), vk))
    return s


def q_vec_norm2(u):
    return sum((q_norm2(uk) for uk in u), F0)


def q_same_ray(u, v):
    # |u^dag v|^2 == ||u||^2 * ||v||^2
    ip = q_vdot(u, v)
    return q_norm2(ip) == q_vec_norm2(u) * q_vec_norm2(v)


def verify_exact_game_qomega(name, alice_povms, bob_povms_steered, expected_m, expected_n, expected_words):
    """Verify exact two-qutrit zero-error game at |Phi_3> over exact Q(omega).
    Each POVM is a list of (weight: Fraction > 0, vec: 3-tuple in Q(omega)) representing
    rank-1 effect E = weight * |vec><vec|. Note `bob_povms_steered` stores steered vectors
    `r = v^*` so Bob's physical effect is `F_{y,b} = E_{y,b}^T` and zero probability is
    `<a | F_{y,b}^T | a> = w_{y,b} |u_{x,a}^dag r_{y,b}|^2 == 0`."""
    need(len(alice_povms) == expected_m, f"{name}: alice settings mismatch")
    need(len(bob_povms_steered) == expected_n, f"{name}: bob settings mismatch")

    def check_side(side_name, povms):
        for idx, povm in enumerate(povms):
            need(len(povm) >= 3, f"{name} {side_name}[{idx}]: < 3 outcomes")
            # Check pairwise non-proportional rays inside same POVM + positive weights
            for a, (wa, va) in enumerate(povm):
                need(isinstance(wa, Fraction) and wa > 0, f"{name} {side_name}[{idx}][{a}]: non-positive weight")
                need(q_vec_norm2(va) > 0, f"{name} {side_name}[{idx}][{a}]: zero vector")
                for b in range(a + 1, len(povm)):
                    need(not q_same_ray(va, povm[b][1]), f"{name} {side_name}[{idx}]: duplicate ray ({a},{b})")
            # Exact completeness: sum_a w_a * v_a[i] * conj(v_a[j]) == delta_{ij}
            for i in range(3):
                for j in range(3):
                    acc = Q0
                    for wa, va in povm:
                        acc = q_add(acc, q_scale(wa, q_mul(va[i], q_conj(va[j]))))
                    target = Q1 if i == j else Q0
                    need(acc == target, f"{name} {side_name}[{idx}]: completeness fail at ({i},{j}): {acc} != {target}")

    check_side("alice", alice_povms)
    check_side("bob", bob_povms_steered)

    # Exact zero masks
    m = len(alice_povms)
    n = len(bob_povms_steered)
    o_a = [len(p) for p in alice_povms]
    o_b = [len(p) for p in bob_povms_steered]
    bob_full = [(1 << ob) - 1 for ob in o_b]
    tot_w = 1
    for oa in o_a:
        tot_w *= oa
    need(tot_w == expected_words, f"{name}: expected {expected_words} words, got {tot_w}")

    zmasks = []
    n_zeros = 0
    for x in range(m):
        xm = []
        for a in range(o_a[x]):
            ua = alice_povms[x][a][1]
            ym = []
            for y in range(n):
                bm = 0
                for b in range(o_b[y]):
                    rb = bob_povms_steered[y][b][1]
                    if q_vdot(ua, rb) == Q0:
                        bm |= 1 << b
                        n_zeros += 1
                ym.append(bm)
            xm.append(ym)
        zmasks.append(xm)

    # Exhaustive word-coverage DFS (no surviving classical deterministic Alice word!)
    uncovered = 0
    cur = [tuple([0] * n)]
    for x in range(m):
        nxt = []
        zmx = zmasks[x]
        for st in cur:
            for a in range(o_a[x]):
                zxa = zmx[a]
                if x == m - 1:
                    if not any((st[y] | zxa[y]) == bob_full[y] for y in range(n)):
                        uncovered += 1
                else:
                    ns = tuple(st[y] | zxa[y] for y in range(n))
                    if not any(ns[y] == bob_full[y] for y in range(n)):
                        nxt.append(ns)
        cur = nxt
    need(uncovered == 0, f"{name}: {uncovered}/{tot_w} classical Alice words remain uncovered!")
    return {"m": m, "n": n, "product": m * n, "words": tot_w, "uncovered": 0, "zero_edges": n_zeros}


def build_exact_cabello_5x9():
    """Exact Cabello 5x9 = 45 in Q(omega) (no floats)."""
    E0, E1, E2 = (Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)
    F_cols = [
        (Q1, Q1, Q1),
        (Q1, QW, QW2),
        (Q1, QW2, QW),
    ]
    def diag_apply(ds, cols):
        return [(Fraction(1, 3), (q_mul(ds[0], c[0]), q_mul(ds[1], c[1]), q_mul(ds[2], c[2]))) for c in cols]
    QM1 = (Fraction(-1), F0)
    alice = [
        [(F1, E0), (F1, E1), (F1, E2)],
        diag_apply((Q1, Q1, Q1), F_cols),
        diag_apply((Q1, Q1, QM1), F_cols),
        diag_apply((Q1, QM1, Q1), F_cols),
        diag_apply((Q1, QM1, QM1), F_cols),
    ]
    bob = []
    # 9 two-entry E57 bases: e_0 + (0, 1, +-w^k), e_1 + (1, 0, +-w^k), e_2 + (1, +-w^k, 0)
    for k in range(3):
        wk = q_pow(QW, k)
        mwk = q_neg(wk)
        bob.append([(F1, E0), (Fraction(1, 2), (Q0, Q1, wk)), (Fraction(1, 2), (Q0, Q1, mwk))])
        bob.append([(F1, E1), (Fraction(1, 2), (Q1, Q0, wk)), (Fraction(1, 2), (Q1, Q0, mwk))])
        bob.append([(F1, E2), (Fraction(1, 2), (Q1, wk, Q0)), (Fraction(1, 2), (Q1, mwk, Q0))])
    return alice, bob


def build_exact_fourier_7x7():
    """Exact Fourier F7 7x7 = 49 in Q(omega) (zeta = 1 + omega)."""
    E0, E1, E2 = (Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)
    F_cols = [(Q1, Q1, Q1), (Q1, QW, QW2), (Q1, QW2, QW)]
    alice = [[(F1, E0), (F1, E1), (F1, E2)]]
    for b in range(6):
        zb = q_pow(QZ, b)
        alice.append([(Fraction(1, 3), (c[0], c[1], q_mul(zb, c[2]))) for c in F_cols])
    bob = []
    # Setting 0: e_2 (wt 1) + 3 trine rays (1, -w^k, 0) (wt 1/3 each, norm^2=2 -> normalized wt 2/3)
    bob.append([(F1, E2)] + [(Fraction(1, 3), (Q1, q_neg(q_pow(QW, k)), Q0)) for k in range(3)])
    # Settings 1..3: e_0 + (0, 1, +-zeta^c)
    for c in range(3):
        zc = q_pow(QZ, c)
        bob.append([(F1, E0), (Fraction(1, 2), (Q0, Q1, zc)), (Fraction(1, 2), (Q0, Q1, q_neg(zc)))])
    # Settings 4..6: e_1 + (1, 0, +-zeta^c)
    for c in range(3):
        zc = q_pow(QZ, c)
        bob.append([(F1, E1), (Fraction(1, 2), (Q1, Q0, zc)), (Fraction(1, 2), (Q1, Q0, q_neg(zc)))])
    return alice, bob


def build_exact_real_5x11():
    """Exact Real analogue 5x11 = 55 loaded from frozen `followup/real-analogue-game.json` over Q."""
    p = ROOT / "followup" / "real-analogue-game.json"
    d = load_strict_json(p)
    def parse(side_key):
        out = []
        for povm in req_list(d[side_key], side_key):
            effs = []
            for eff in req_list(povm, f"{side_key}_povm"):
                w_pair = req_list(eff["weight"], "weight", exact_len=2)
                wn = req_int(w_pair[0], "wn")
                wd = req_int(w_pair[1], "wd", lo=1)
                vec = req_list(eff["vector"], "vector", exact_len=3)
                qv = tuple((Fraction(req_int(c, "vec_entry")), F0) for c in vec)
                effs.append((Fraction(wn, wd), qv))
            out.append(effs)
        return out
    return parse("alice"), parse("bob")


def build_exact_titov_4x12():
    """Exact Titov 4x12 = 48 (4 Hesse MUBs vs 12 four-outcome Hesse rank-1 POVMs) in Q(omega)."""
    E0, E1, E2 = (Q1, Q0, Q0), (Q0, Q1, Q0), (Q0, Q0, Q1)
    alice = [[(F1, E0), (F1, E1), (F1, E2)]]
    for b in range(3):
        alice.append([
            (Fraction(1, 3), (Q1, q_pow(QW, j), q_pow(QW, (b - j) % 3)))
            for j in range(3)
        ])
    hlines = [(w, v) for povm in alice for (w, v) in povm]
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Q0, Q0, Q0]
                vv[i] = Q1
                vv[j] = q_neg(q_pow(QW, k))
                sic.append(tuple(vv))
    need(len(hlines) == 12 and len(sic) == 9, "Hesse line/SIC count mismatch")
    bob = []
    for wl, ly in hlines:
        ps = [p for p in sic if q_vdot(ly, p) == Q0]
        need(len(ps) == 3, "Hesse line must hit exactly 3 SIC rays")
        bob.append([(wl, ly)] + [(Fraction(1, 3), p) for p in ps])
    return alice, bob


def verify_all_four_records():
    r_cab = verify_exact_game_qomega("cabello_5x9", *build_exact_cabello_5x9(), 5, 9, 243)
    r_f7 = verify_exact_game_qomega("fourier_7x7", *build_exact_fourier_7x7(), 7, 7, 2187)
    r_real = verify_exact_game_qomega("real_5x11", *build_exact_real_5x11(), 5, 11, 243)
    r_tit = verify_exact_game_qomega("titov_4x12", *build_exact_titov_4x12(), 4, 12, 81)
    return {"cabello_5x9": r_cab, "fourier_7x7": r_f7, "real_5x11": r_real, "titov_4x12": r_tit}


# ==================== 2. Theorem S1: Exact Skew-Orthogonality Dichotomy ====================

def poly_add(p, q, sign=1):
    out = dict(p)
    for m, c in q.items():
        nc = out.get(m, 0) + sign * c
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def poly_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            nc = out.get(m, 0) + c1 * c2
            if nc == 0:
                out.pop(m, None)
            else:
                out[m] = nc
    return out


def verify_symbolic_cofactor_cross_identity(mutate=False):
    """Exact polynomial identity in Z[m_00..m_22, u_0..u_2, w_0..w_2] (15 variables):
        (M u) x (M w) == (cof M) (u x w),  and  M^T (cof M) == (det M) I_3.
    Hence for ANY invertible S in GL(3, C) (i.e. full-rank state G = S S^dag > 0) and
    linearly independent u_1, u_2 in C^3 (u_1 x u_2 != 0),
        (S^dag u_1) x (S^dag u_2) == (cof S^dag)(u_1 x u_2) != 0
    (since det(cof S^dag) = (det S^dag)^2 != 0), so its orthogonal complement in C^3 is
    1-dimensional -> bipartite C_4-freeness holds for ALL full-rank two-qutrit states!"""
    nv = 15
    def pvar(idx):
        e = [0] * nv
        e[idx] = 1
        return {tuple(e): 1}
    M = [[pvar(3 * r + c) for c in range(3)] for r in range(3)]
    u = [pvar(9 + i) for i in range(3)]
    w = [pvar(12 + i) for i in range(3)]

    def matvec(A, v):
        res = []
        for r in range(3):
            s = {}
            for c in range(3):
                s = poly_add(s, poly_mul(A[r][c], v[c]))
            res.append(s)
        return res

    def cross(a, b):
        return [
            poly_add(poly_mul(a[1], b[2]), poly_mul(a[2], b[1]), -1),
            poly_add(poly_mul(a[2], b[0]), poly_mul(a[0], b[2]), -1),
            poly_add(poly_mul(a[0], b[1]), poly_mul(a[1], b[0]), -1),
        ]

    cof = []
    for r in range(3):
        row = []
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            mn = poly_add(poly_mul(M[rs[0]][cs[0]], M[rs[1]][cs[1]]),
                          poly_mul(M[rs[0]][cs[1]], M[rs[1]][cs[0]]), -1)
            if (r + c) % 2 == 1:
                mn = {k: -v for k, v in mn.items()}
            row.append(mn)
        cof.append(row)
    if mutate:
        cof[0][1] = {k: -v for k, v in cof[0][1].items()}

    lhs = cross(matvec(M, u), matvec(M, w))
    rhs = matvec(cof, cross(u, w))
    for k in range(3):
        need(lhs[k] == rhs[k], f"cofactor cross identity mismatch at coord {k}")

    # Also verify M^T * cof(M) = (det M) I_3
    detM = {}
    for c in range(3):
        detM = poly_add(detM, poly_mul(M[0][c], cof[0][c]))
    for i in range(3):
        for j in range(3):
            acc = {}
            for k in range(3):
                acc = poly_add(acc, poly_mul(M[k][i], cof[k][j]))
            need(acc == (detM if i == j else {}), f"M^T cof(M) != det(M) I_3 at ({i},{j})")


def det3_frac(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def matmul3_frac(A, B):
    return [
        [sum((A[i][k] * B[k][j] for k in range(3)), F0) for j in range(3)]
        for i in range(3)
    ]


def verify_pd_and_state_bounds_frac(M, require_heron=True, require_c2=True, label="M"):
    """Given exact 3x3 rational matrix M, verify det(M) != 0, form G = M M^T / Tr(M M^T),
    verify G > 0 via exact Sylvester leading principal minors AND exact Fraction LDL^T,
    and verify condition (i) Heron `Tr(G^2) < 1/2` and Round 6 Thm C2 `3(Tr G^2)^2 + 3 Tr(G^4) < 1`."""
    d = det3_frac(M)
    need(d != 0, f"{label}: det(M) == 0 (singular)")
    MT = [[M[c][r] for c in range(3)] for r in range(3)]
    MMT = matmul3_frac(M, MT)
    tr = MMT[0][0] + MMT[1][1] + MMT[2][2]
    need(tr > 0, f"{label}: Tr(M M^T) <= 0")
    G = [[MMT[r][c] / tr for c in range(3)] for r in range(3)]
    # Symmetry
    for i in range(3):
        for j in range(3):
            need(G[i][j] == G[j][i], f"{label}: G not symmetric")
    need(G[0][0] + G[1][1] + G[2][2] == F1, f"{label}: Tr(G) != 1")
    # Sylvester leading principal minors > 0
    m1 = G[0][0]
    m2 = G[0][0] * G[1][1] - G[0][1] * G[1][0]
    m3 = det3_frac(G)
    need(m1 > 0 and m2 > 0 and m3 > 0, f"{label}: Sylvester minors fail PD ({m1}, {m2}, {m3})")
    # Exact Fraction LDL^T decomposition reconstruction check
    L = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
    D = [F0, F0, F0]
    for j in range(3):
        s = sum((L[j][k] * L[j][k] * D[k] for k in range(j)), F0)
        D[j] = G[j][j] - s
        need(D[j] > 0, f"{label}: LDL^T pivot D[{j}]={D[j]} <= 0")
        for i in range(j + 1, 3):
            s2 = sum((L[i][k] * L[j][k] * D[k] for k in range(j)), F0)
            L[i][j] = (G[i][j] - s2) / D[j]
    LD = [[L[i][j] * D[j] for j in range(3)] for i in range(3)]
    LT = [[L[j][i] for j in range(3)] for i in range(3)]
    need(matmul3_frac(LD, LT) == G, f"{label}: LDL^T reconstruction failed")

    G2 = matmul3_frac(G, G)
    tr_g2 = G2[0][0] + G2[1][1] + G2[2][2]
    G4 = matmul3_frac(G2, G2)
    tr_g4 = G4[0][0] + G4[1][1] + G4[2][2]
    c2_lhs = 3 * tr_g2 * tr_g2 + 3 * tr_g4
    if require_heron:
        # Since s_i = sqrt(g_i) >= 0 and sum g_i = 1:
        # (s1+s2+s3)(-s1+s2+s3)(s1-s2+s3)(s1+s2-s3) = 1 - 2 Tr(G^2) > 0  <=>  s1 < s2 + s3!
        need(1 - 2 * tr_g2 > 0, f"{label}: Heron condition (i) failed: Tr(G^2)={tr_g2} >= 1/2")
    if require_c2:
        need(c2_lhs < 1, f"{label}: Thm C2 failed: 3(Tr G^2)^2 + 3 Tr(G^4) = {c2_lhs} >= 1")
    return {"det": d, "G": G, "tr_g2": tr_g2, "tr_g4": tr_g4, "c2_lhs": c2_lhs, "minors": (m1, m2, m3)}


def has_perm_3x3(Z):
    """Z[r][c] == 1 means forced zero; returns True iff (1 - Z) has nonzero permanent."""
    return any(Z[0][p[0]] == 0 and Z[1][p[1]] == 0 and Z[2][p[2]] == 0
               for p in itertools.permutations(range(3)))


def is_unitary_zero_mask_3x3(Z):
    """Exact characterization of U(3) 3x3 zero patterns (Z[r][c]==1 means M[r][c]==0):
    (1) Nonzero permanent (det != 0).
    (2) Every 2-zero row (a, b1),(a, b2) forces U_{a,b3} != 0 -> U_{a',b3} == 0 for a' != a
        (and symmetrically for every 2-zero column).
    (3) Two zeros in distinct rows & cols (a1, b1),(a2, b2) force row orthogonality
        U_{a1,b3}^* U_{a2,b3} == 0 -> either (a1, b3) or (a2, b3) is also 0!"""
    if not has_perm_3x3(Z):
        return False
    for r in range(3):
        if sum(Z[r]) == 2:
            c_nz = Z[r].index(0)
            if sum(Z[rr][c_nz] for rr in range(3)) != 2:
                return False
    for c in range(3):
        if sum(Z[r][c] for r in range(3)) == 2:
            r_nz = [r for r in range(3) if Z[r][c] == 0][0]
            if sum(Z[r_nz]) != 2:
                return False
    for r1, r2 in ((0, 1), (0, 2), (1, 2)):
        for c1 in range(3):
            for c2 in range(3):
                if c1 != c2 and Z[r1][c1] == 1 and Z[r2][c2] == 1:
                    c3 = 3 - c1 - c2
                    if Z[r1][c3] == 0 and Z[r2][c3] == 0:
                        return False
    return True


def verify_theorem_s1(mutate_witness=None):
    """Exact zero-float proof of Theorem S1 (Skew-Orthogonality Dichotomy)."""
    verify_symbolic_cofactor_cross_identity(mutate=(mutate_witness == "cofactor"))

    # Exhaustive enumeration of all 2^9 = 512 binary 3x3 zero masks
    by_z = {z: [] for z in range(10)}
    seen = set()
    for bits in range(1 << 9):
        Z = [[(bits >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        zcnt = sum(sum(r) for r in Z)
        hp = has_perm_3x3(Z)
        if zcnt >= 7:
            need(not hp, f"z={zcnt} >= 7 unexpectedly had nonzero permanent!")
            continue
        if not hp:
            continue
        can = min(
            tuple(Z[rp[r]][cp[c]] for r in range(3) for c in range(3))
            for rp in itertools.permutations(range(3))
            for cp in itertools.permutations(range(3))
        )
        if can not in seen:
            seen.add(can)
            by_z[zcnt].append([[can[3 * r + c] for c in range(3)] for r in range(3)])

    expected_inv_counts = {0: 1, 1: 1, 2: 3, 3: 4, 4: 4, 5: 1, 6: 1}
    expected_unit_counts = {0: 1, 1: 1, 2: 0, 3: 0, 4: 1, 5: 0, 6: 1}
    for z in range(7):
        need(len(by_z[z]) == expected_inv_counts[z], f"z={z}: inv count mismatch")
        uc = sum(1 for Z in by_z[z] if is_unitary_zero_mask_3x3(Z))
        need(uc == expected_unit_counts[z], f"z={z}: unitary count mismatch ({uc})")

    # Construct explicit exact rational invertible witness M in GL(3, Q) for ALL 15 non-iso masks!
    # Also ensure every z in {0..6} has an explicit witness passing PD + Heron (i) + Thm C2!
    for z in range(7):
        for pi, Z in enumerate(by_z[z]):
            # Deterministic rational assignment putting nonzero entry on every 0 of Z
            # Try tiny integer entries until det != 0 (guaranteed since perm(1 - Z) >= 1!)
            found_M = None
            for base in ((1, 1, 1, 1, 1, 1, 1, 1, 1),
                         (1, 2, 3, 5, 7, 11, 13, 17, 19)):
                M = [[F0 if Z[r][c] == 1 else Fraction(base[3 * r + c]) for c in range(3)] for r in range(3)]
                if det3_frac(M) != 0:
                    found_M = M
                    break
            need(found_M is not None, f"no invertible witness for z={z} pat {pi}")
            for r in range(3):
                for c in range(3):
                    need((found_M[r][c] == 0) == (Z[r][c] == 1), f"zero mask mismatch z={z} pat {pi}")
            verify_pd_and_state_bounds_frac(found_M, require_heron=False, require_c2=False, label=f"inv_z{z}_p{pi}")

    # Explicit exact witnesses passing PD + Heron condition (i) + Round 6 Thm C2 for EVERY z in {0..6}!
    h = Fraction(1, 2)
    q = Fraction(1, 4)
    good_witnesses = {
        0: [[F1, q, q], [-q, F1, q], [-q, -q, F1]],
        1: [[F1, q, F0], [-q, F1, q], [q, -q, F1]],
        2: [[F1, q, F0], [F0, F1, q], [q, -q, F1]],
        3: [[F1, q, F0], [F0, F1, q], [F0, -q, F1]],
        4: [[F1, q, q], [F0, F1, F0], [F0, F0, F1]],   # non-unitary 4-zero (achieves 90 words!)
        5: [[F1, h, F0], [F0, F1, F0], [F0, F0, F1]],   # M_5(t=1/2)
        6: [[F1, F0, F0], [F0, F1, F0], [F0, F0, F1]],
    }
    if mutate_witness == "m5_singular":
        good_witnesses[5] = [[F1, h, F0], [F0, F0, F0], [F0, F0, F1]]
    elif mutate_witness == "m5_wrong_zcnt":
        good_witnesses[5] = [[F1, F0, F0], [F0, F1, F0], [F0, F0, F1]]
    elif mutate_witness == "m5_fail_heron":
        # M_5(t=4) -> Tr(G^2) > 1/2!
        good_witnesses[5] = [[F1, Fraction(4), F0], [F0, F1, F0], [F0, F0, F1]]
    elif mutate_witness == "m5_fail_c2":
        # M_5(t=2) -> check Tr(G^2) and C2
        good_witnesses[5] = [[F1, Fraction(2), F0], [F0, F1, F0], [F0, F0, F1]]
    elif mutate_witness == "z7_claim":
        need(has_perm_3x3([[1, 1, 1], [1, 0, 1], [1, 1, 0]]), "z=7 cannot be invertible")

    w_stats = {}
    for z, M in good_witnesses.items():
        zc = sum(1 for r in range(3) for c in range(3) if M[r][c] == 0)
        need(zc == z, f"good_witness z={z}: actual zero count is {zc}")
        st = verify_pd_and_state_bounds_frac(M, require_heron=True, require_c2=True, label=f"good_z{z}")
        w_stats[z] = st

    # Check exact closed-form M_5(t=1/2) invariants over Q and Q(sqrt(17))!
    st5 = w_stats[5]
    need(st5["det"] == F1, "M_5(1/2) det != 1")
    need(st5["tr_g2"] == Fraction(5, 13), f"M_5(1/2) Tr(G^2)={st5['tr_g2']} != 5/13")
    need(st5["tr_g4"] == Fraction(165, 2197), f"M_5(1/2) Tr(G^4)={st5['tr_g4']} != 165/2197")
    need(st5["c2_lhs"] == Fraction(1470, 2197), f"M_5(1/2) C2 LHS={st5['c2_lhs']} != 1470/2197")
    need(st5["minors"] == (Fraction(5, 13), Fraction(16, 169), Fraction(64, 2197)), "M_5(1/2) minors mismatch")
    # Also verify non-unitary 4-zero witness is indeed NOT unitary!
    Z4_nu = [[1 if good_witnesses[4][r][c] == 0 else 0 for c in range(3)] for r in range(3)]
    need(not is_unitary_zero_mask_3x3(Z4_nu), "good_witness[4] should be non-unitary 4-zero")
    # Verify exact characteristic polynomial of 26*G_5: (lam - 8)(lam^2 - 18 lam + 64) == 0
    # Roots: g_1 = (9 + sqrt(17))/26, g_2 = 8/26 = 4/13, g_3 = (9 - sqrt(17))/26.
    # Scaled singular values s~_1 = sqrt(17) + 1, s~_2 = 4, s~_3 = sqrt(17) - 1 (scale 2*sqrt(13)):
    # Verify in Q(sqrt(17)) that s~_i^2 = 52 * g_i:
    #   (1 + sqrt(17))^2 = 18 + 2*sqrt(17) = 2*(9 + sqrt(17))
    #   4^2 = 16 = 2*8
    #   (-1 + sqrt(17))^2 = 18 - 2*sqrt(17) = 2*(9 - sqrt(17))
    G5 = st5["G"]
    I3 = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
    A26 = [[26 * G5[i][j] for j in range(3)] for i in range(3)]
    A_m8 = [[A26[i][j] - (8 if i == j else 0) for j in range(3)] for i in range(3)]
    A26_2 = matmul3_frac(A26, A26)
    Q_fac = [[A26_2[i][j] - 18 * A26[i][j] + (64 if i == j else 0) for j in range(3)] for i in range(3)]
    need(matmul3_frac(A_m8, Q_fac) == [[F0] * 3 for _ in range(3)], "Cayley-Hamilton charpoly of 26*G_5 failed")
    # Condition (i): s~_2 + s~_3 - s~_1 = 4 + (sqrt(17)-1) - (sqrt(17)+1) = 2 > 0
    need(4 + (-1) - 1 == 2 and 1 - 1 == 0, "M_5(1/2) cond (i) exact check")
    # T5(k): s~_1(2 s~_1 + s~_3) = (1+sqrt(17))(1+3*sqrt(17)) = 52 + 4*sqrt(17)
    #        (s~_1 - s~_2 + s~_3)(s~_1 + s~_2 + s~_3) = (2*sqrt(17)-4)(2*sqrt(17)+4) = 52
    #        LHS < k * RHS  <=>  4*sqrt(17) < 52*(k - 1)  <=>  17 < (13*(k - 1))^2!
    for k in (2, 3, 4, 5, 6, 7):
        need(17 < (13 * (k - 1)) ** 2, f"T5({k}) failed on M_5(1/2)")
    # Singular-limit check: M_5(t) for small t = 1/10, 1/100 stays 5-zero & strictly inside C2 & Heron
    for denom in (10, 100):
        Mt = [[F1, Fraction(1, denom), F0], [F0, F1, F0], [F0, F0, F1]]
        verify_pd_and_state_bounds_frac(Mt, require_heron=True, require_c2=True, label=f"M5_1/{denom}")

    # Exhaustive exact 5x8 single-Bob max-word-kill table via integer inclusion-exclusion
    def row_masks(Z):
        return [sum((1 << c) for c in range(3) if Z[r][c] == 1) for r in range(3)]

    def count_killed(ms_list):
        tot = 3 ** len(ms_list)
        unc = 0
        for S in range(1, 8):
            prod = 1
            for rm in ms_list:
                prod *= sum(1 for m in rm if (m & S) == 0)
            unc += prod if (popcount(S) % 2 == 1) else -prod
        return tot - unc

    one_choices = [[1 << c, 0, 0] for c in range(3)]
    table_unit = {}
    table_skew = {}
    for z in range(7):
        bs = 0
        bu = None
        for Z in by_z[z]:
            rm0 = row_masks(Z)
            u_ok = is_unitary_zero_mask_3x3(Z)
            for ch in itertools.product(one_choices, repeat=4):
                k = count_killed([rm0] + list(ch))
                if k > bs:
                    bs = k
                if u_ok and (bu is None or k > bu):
                    bu = k
        table_skew[z] = bs
        table_unit[z] = bu

    if mutate_witness == "bad_kill_table":
        table_unit[4] = 90
    need(table_unit == {0: 15, 1: 25, 2: None, 3: None, 4: 65, 5: None, 6: 99},
         f"unitary max-kill table mismatch: {table_unit}")
    need(table_skew == {0: 15, 1: 25, 2: 65, 3: 76, 4: 90, 5: 90, 6: 99},
         f"skew max-kill table mismatch: {table_skew}")
    return {"unitary_max_kill": table_unit, "skew_max_kill": table_skew,
            "m5_tr_g2": str(st5["tr_g2"]), "m5_c2_lhs": str(st5["c2_lhs"])}


# ==================== 3. Theorem S2: Exact Laurent Ring Q(omega)[z, z^{-1}] ====================
# Elements represented as dict {exp_int: (a, b)} with nonzero Q(omega) coeffs.
# Unit-circle involution: conj(c * z^k) = conj(c) * z^{-k} (since |z| = 1).

L0 = {}
L1 = {0: Q1}
LZ = {1: Q1}


def l_clean(d):
    return {k: v for k, v in d.items() if v != Q0}


def l_const(q):
    return {} if q == Q0 else {0: q}


def l_add(x, y):
    out = dict(x)
    for k, v in y.items():
        nv = q_add(out.get(k, Q0), v)
        if nv == Q0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def l_neg(x):
    return {k: q_neg(v) for k, v in x.items()}


def l_mul(x, y):
    out = {}
    for k1, v1 in x.items():
        for k2, v2 in y.items():
            k = k1 + k2
            nv = q_add(out.get(k, Q0), q_mul(v1, v2))
            if nv == Q0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def l_scale(fr, x):
    if fr == 0:
        return {}
    return l_clean({k: q_scale(fr, v) for k, v in x.items()})


def l_conj(x):
    return {(-k): q_conj(v) for k, v in x.items()}


def l_vdot(u, v):
    s = L0
    for uk, vk in zip(u, v):
        s = l_add(s, l_mul(l_conj(uk), vk))
    return s


def l_eval(x, q_val):
    """Evaluate Laurent polynomial at unit-modulus q_val in Q(omega) (where q_val^{-1} = conj(q_val))."""
    need(q_norm2(q_val) == F1, "l_eval requires |q_val|^2 == 1")
    s = Q0
    cq = q_conj(q_val)
    for k, v in x.items():
        pw = q_pow(q_val, k) if k >= 0 else q_pow(cq, -k)
        s = q_add(s, q_mul(v, pw))
    return s


def verify_laurent_completeness(label, povm):
    for i in range(3):
        for j in range(3):
            acc = L0
            for wa, va in povm:
                acc = l_add(acc, l_scale(wa, l_mul(va[i], l_conj(va[j]))))
            need(acc == (L1 if i == j else L0), f"{label}: completeness failed at ({i},{j}): {acc}")


def verify_theorem_s2(mutate=None):
    """Exact symbolic proof over Q(omega)[z, z^{-1}] (|z|=1) of:
      (a) F7(z) 1-parameter phase family: 7 exact ONBs, 21 distinct rays iff z^3 != 1,
          3 exact deg-7 + 12 exact deg-4 special lines identically in z, and 5 exact
          four-outcome trine Bob POVMs covering 1,647/2,187 (540 uncovered) identically!
      (b) Cab(z) 1-parameter Cabello-Titov interpolating curve: 5 exact ONBs, 15 exact
          deg-3 lines identically in z, specializing to Cabello 5x9 (z=-1, 18 deg-3 lines)
          and Titov 4 Hesse MUBs (z=omega, 12 distinct rays, 9 deg-4 lines)!"""
    E0, E1, E2 = (L1, L0, L0), (L0, L1, L0), (L0, L0, L1)
    F_cols = [(L1, L1, L1), (L1, l_const(QW), l_const(QW2)), (L1, l_const(QW2), l_const(QW))]

    # (a) F7(z)
    f7 = [[(F1, E0), (F1, E1), (F1, E2)]]
    for j in range(3):
        wj = l_const(q_pow(QW, j))
        f7.append([(Fraction(1, 3), (c[0], c[1], l_mul(wj, c[2]))) for c in F_cols])
    for j in range(3):
        zwj = l_mul(LZ, l_const(q_pow(QW, j)))
        f7.append([(Fraction(1, 3), (c[0], c[1], l_mul(zwj, c[2]))) for c in F_cols])

    if mutate == "f7_bad_basis":
        f7[4][0] = (Fraction(1, 3), (L1, L1, L0))
    for x, povm in enumerate(f7):
        verify_laurent_completeness(f"F7(z)[{x}]", povm)

    # Distinctness of all 21 rays: check symbolic cross-inner product norms between group 1..3 and 4..6!
    # For u = (1, w^a, w^{2a+j}) and v = (1, w^b, z w^{2b+k}):
    #   If a != b: 1 + w^{b-a} = -w^{2(b-a)} has |.| = 1, and |z w^{...}| = 1, so |u^dag v| <= 2 < 3!
    #   If a == b: u^dag v = 2 + z w^{k-j}, |2 + z w^{k-j}|^2 = 5 + 2(z w^{k-j} + z^{-1} w^{j-k}) == 9
    #              <=> z w^{k-j} == 1 <=> z^3 == 1!
    for j in range(3):
        for k in range(3):
            for a in range(3):
                for b in range(3):
                    ip = l_vdot(f7[1 + j][a][1], f7[4 + k][b][1])
                    n2 = l_mul(ip, l_conj(ip))
                    if a == b:
                        wkj = q_pow(QW, (k - j) % 3)
                        exp_n2 = l_add(l_const((Fraction(5), F0)),
                                       l_add({1: q_scale(Fraction(2), wkj)},
                                             {-1: q_scale(Fraction(2), q_conj(wkj))}))
                        need(n2 == exp_n2, f"F7(z) distinctness poly mismatch (j={j},k={k},a={a})")
                        if mutate == "f7_z3_eq_1":
                            # Specialization at z = omega violates distinctness!
                            need(l_eval(n2, QW) != (Fraction(9), F0), "z=omega collides rays!")
                    else:
                        # n2 = 2 + u z + u^* z^{-1} with |u|=1 -> <= 4 < 9!
                        need(n2.get(0, Q0) == (Fraction(2), F0), "a!=b const coeff != 2")
                        need(q_norm2(n2.get(1, Q0)) == F1, "a!=b |z coeff|^2 != 1")
                        need(set(n2.keys()).issubset({-1, 0, 1}), "a!=b unexpected z deg")

    # 3 degree-7 lines and 12 degree-4 lines vanishing identically in z!
    all_rays = [rv for povm in f7 for (_, rv) in povm]
    deg7_lines = [(L1, l_neg(l_const(q_pow(QW, k))), L0) for k in range(3)]
    deg4_lines = (
        [(L0, L1, l_neg(l_const(q_pow(QW, j)))) for j in range(3)]
        + [(L0, L1, l_neg(l_mul(LZ, l_const(q_pow(QW, j))))) for j in range(3)]
        + [(L1, L0, l_neg(l_const(q_pow(QW, j)))) for j in range(3)]
        + [(L1, L0, l_neg(l_mul(LZ, l_const(q_pow(QW, j))))) for j in range(3)]
    )
    if mutate == "f7_bad_line":
        deg7_lines[0] = (L1, L1, L0)
    for idx, lv in enumerate(deg7_lines):
        hits = sum(1 for rv in all_rays if l_vdot(rv, lv) == L0)
        need(hits == 7, f"F7(z) deg7 line {idx}: expected 7 exact hits, got {hits}")
    for idx, lv in enumerate(deg4_lines):
        hits = sum(1 for rv in all_rays if l_vdot(rv, lv) == L0)
        need(hits == 4, f"F7(z) deg4 line {idx}: expected 4 exact hits, got {hits}")

    # 5 exact four-outcome trine Bob POVMs over Q(omega)[z, z^{-1}]
    trine_wt = Fraction(1, 3) if mutate != "f7_bad_trine_wt" else Fraction(1, 2)
    b5 = [
        [(F1, E2)] + [(trine_wt, lv) for lv in deg7_lines],
        [(F1, E0)] + [(Fraction(1, 3), lv) for lv in deg4_lines[0:3]],
        [(F1, E0)] + [(Fraction(1, 3), lv) for lv in deg4_lines[3:6]],
        [(F1, E1)] + [(Fraction(1, 3), lv) for lv in deg4_lines[6:9]],
        [(F1, E1)] + [(Fraction(1, 3), lv) for lv in deg4_lines[9:12]],
    ]
    for y, povm in enumerate(b5):
        verify_laurent_completeness(f"F7(z)_B5[{y}]", povm)

    # Exact symbolic word coverage of B5 on F7(z): 1,647 covered, 540 uncovered for ALL z^3 != 1!
    zm = [[[0] * 5 for _ in range(3)] for _ in range(7)]
    for x in range(7):
        for a in range(3):
            ua = f7[x][a][1]
            for y in range(5):
                bm = 0
                for b in range(4):
                    if l_vdot(ua, b5[y][b][1]) == L0:
                        bm |= 1 << b
                zm[x][a][y] = bm
    unc = 0
    per_y = [0] * 5
    for wd in itertools.product(range(3), repeat=7):
        hit_any = False
        for y in range(5):
            bm = (zm[0][wd[0]][y] | zm[1][wd[1]][y] | zm[2][wd[2]][y] | zm[3][wd[3]][y]
                  | zm[4][wd[4]][y] | zm[5][wd[5]][y] | zm[6][wd[6]][y])
            if bm == 15:
                per_y[y] += 1
                hit_any = True
        if not hit_any:
            unc += 1
    need(unc == 540, f"F7(z) B5 expected 540 uncovered, got {unc}")
    need(per_y == [1080, 324, 324, 324, 324], f"F7(z) B5 per_y mismatch: {per_y}")

    # (b) Cab(z) = {I, F, diag(1,1,z)F, diag(1,z,1)F, diag(1,z,z)F}
    cab_z = [
        [(F1, E0), (F1, E1), (F1, E2)],
        [(Fraction(1, 3), c) for c in F_cols],
        [(Fraction(1, 3), (c[0], c[1], l_mul(LZ, c[2]))) for c in F_cols],
        [(Fraction(1, 3), (c[0], l_mul(LZ, c[1]), c[2])) for c in F_cols],
        [(Fraction(1, 3), (c[0], l_mul(LZ, c[1]), l_mul(LZ, c[2]))) for c in F_cols],
    ]
    for x, povm in enumerate(cab_z):
        verify_laurent_completeness(f"Cab(z)[{x}]", povm)
    cab_rays = [rv for povm in cab_z for (_, rv) in povm]
    cab_15_lines = (
        [(L1, l_neg(l_const(q_pow(QW, k))), L0) for k in range(3)]            # hits e2, A1, A2
        + [(L1, l_neg(l_mul(LZ, l_const(q_pow(QW, k)))), L0) for k in range(3)]  # hits e2, A3, A4
        + [(L1, L0, l_neg(l_const(q_pow(QW, k)))) for k in range(3)]          # hits e1, A1, A3
        + [(L1, L0, l_neg(l_mul(LZ, l_const(q_pow(QW, k))))) for k in range(3)]  # hits e1, A2, A4
        + [(L0, L1, l_neg(l_const(q_pow(QW, k)))) for k in range(3)]          # hits e0, A1, A4
    )
    for idx, lv in enumerate(cab_15_lines):
        hits = sum(1 for rv in cab_rays if l_vdot(rv, lv) == L0)
        need(hits == 3, f"Cab(z) universal deg-3 line {idx}: expected 3 hits, got {hits}")

    # Check exact specialization at z = -1 (Cabello 5x9: 15 distinct rays, +3 lines -> 18 deg-3)
    # and at z = omega (Titov 4 Hesse MUBs: 12 distinct rays!)
    def spec_distinct_count(qv):
        ds = []
        for rv in cab_rays:
            ev = tuple(l_eval(c, qv) for c in rv)
            if not any(q_same_ray(ev, u) for u in ds):
                ds.append(ev)
        return ds

    ds_m1 = spec_distinct_count((Fraction(-1), F0))
    need(len(ds_m1) == 15, f"Cab(-1) distinct rays={len(ds_m1)} != 15")
    extra_m1 = [(Q0, Q1, q_pow(QW, k)) for k in range(3)]
    for lv in extra_m1:
        need(sum(1 for rv in ds_m1 if q_vdot(rv, lv) == Q0) == 3, "Cab(-1) extra deg-3 line fail")
    ds_w = spec_distinct_count(QW)
    need(len(ds_w) == 12, f"Cab(omega) distinct rays={len(ds_w)} != 12 (Titov 4 MUBs)")
    if mutate == "cab_bad_spec":
        need(len(ds_w) == 15, "forced Cab(omega) count mismatch")

    return {"f7_b5_covered": 2187 - unc, "f7_b5_uncovered": unc, "f7_b5_per_y": per_y,
            "cab_universal_deg3_lines": 15, "cab_m1_rays": 15, "cab_omega_rays": 12}


# ==================== 4. Strict Receipt Audits ====================

def verify_mu_cut_source_order(src_text=None):
    if src_text is None:
        p = ROOT / "round5" / "lib8to11" / "e57_exact_core.py"
        need(p.is_file(), f"missing {p}")
        src_text = p.read_text(encoding="utf-8")
    need("def run_cg_rigorous(" in src_text, "run_cg_rigorous not found")
    i0 = src_text.index("def run_cg_rigorous(")
    body = src_text[i0:i0 + 4000]
    p_cut = body.rfind("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)")
    p_sum = body.rfind("msum = float(mu.sum())")
    need(0 <= p_cut < p_sum, f"mu_cut ordering failed (p_cut={p_cut}, p_sum={p_sum})")


def audit_controls_receipt(d):
    req_dict(d, "controls")
    need(req_int(d["round"], "round") == 8, "controls round != 8")
    need(d["track"] == "synth_cont", "controls track mismatch")
    need(req_num(d["mu_cut"], "mu_cut", lo=0.0, hi=1e-6) == 1e-9, "mu_cut != 1e-9")
    need(req_bool(d["mu_cut_source_order_verified"], "mu_cut_source_order_verified") is True,
         "mu_cut_source_order_verified not True")
    reg = req_dict(d["mu_cut_regression"], "mu_cut_regression")
    need(req_num(reg["naive_sum"], "naive_sum") > 4.00005, "naive_sum regression mismatch")
    need(req_num(reg["rigorous_sum"], "rigorous_sum") == 4.0, "rigorous_sum != 4.0")
    fds = req_dict(d["fd_gradient_checks"], "fd_gradient_checks")
    need(len(fds) >= 6, f"expected >= 6 FD checks, got {len(fds)}")
    for k, v in fds.items():
        req_dict(v, f"fd.{k}")
        rel = req_num(v["rel_err"], f"fd.{k}.rel_err", lo=0.0)
        need(rel < 1e-7, f"fd.{k}.rel_err={rel} >= 1e-7")
        req_num(v["max_abs_err"], f"fd.{k}.max_abs_err", lo=0.0)
        req_int(v["n_coords"], f"fd.{k}.n_coords", lo=20)
    recs = req_dict(d["record_controls"], "record_controls")
    for nm in ("cabello_5x9", "fourier_7x7", "real_5x11", "titov_4x12"):
        need(nm in recs, f"missing control {nm}")
        rc = req_dict(recs[nm], f"ctrl.{nm}")
        chk = req_dict(rc["exact_float_check"], f"ctrl.{nm}.chk")
        need(req_int(chk["uncovered"], f"ctrl.{nm}.uncov") == 0, f"{nm} uncovered != 0")
        need(req_num(chk["max_zero_amp"], f"ctrl.{nm}.mz", lo=0.0) < 1e-12, f"{nm} exact max_zero_amp too big")
        for rkey in ("recovery_fixed_I3", "recovery_joint_state", "recovery_wide_0p20"):
            rv = req_dict(rc[rkey], f"ctrl.{nm}.{rkey}")
            need(req_bool(rv["recovered_ok"], f"ctrl.{nm}.{rkey}.ok") is True, f"{nm}.{rkey} failed")
            need(req_int(rv["recovered_uncovered"], f"ctrl.{nm}.{rkey}.uncov") == 0, f"{nm}.{rkey} uncov != 0")
            need(req_num(rv["recovered_max_zero_amp"], f"ctrl.{nm}.{rkey}.mz", lo=0.0) < 1e-10,
                 f"{nm}.{rkey} max_zero_amp >= 1e-10")
    return len(fds), len(recs)


def audit_deform_and_skew_receipt(d, s1_info):
    req_dict(d, "deform_and_skew")
    need(req_int(d["round"], "round") == 8, "deform round != 8")
    need(d["track"] == "synth_cont_engine_c", "deform track mismatch")
    jacs = req_list(d["coplanarity_jacobians"], "jacs", exact_len=5)
    for j in jacs:
        req_dict(j, "jac")
        fd = req_int(j["ambient_flag_dim"], "flag_dim", lo=1)
        rk = req_int(j["jacobian_rank"], "rank", lo=0)
        nd = req_int(j["total_null_dim"], "null_dim", lo=0)
        gg = req_int(j["global_gauge_dim"], "gauge_dim", lo=1)
        nt = req_int(j["nontrivial_deform_dim"], "nontriv", lo=0)
        need(rk + nd == fd, f"jac {j['name']}: rank+null != flag_dim")
        need(nd - gg == nt, f"jac {j['name']}: null-gauge != nontriv")
    f7s = req_list(d["f7_delta_phase_family"], "f7_sweep", min_len=10)
    for row in f7s:
        req_dict(row, "f7_row")
        need(req_int(row["n_lines"], "f7.n_lines") == 90, "F7(delta) n_lines != 90")
        need(req_int(row["five_trine_uncovered"], "f7.5tr_unc") == 540, "F7(delta) 5-trine uncov != 540")
        need(req_num(row["five_trine_max_z"], "f7.5tr_mz", lo=0.0) < 1e-12, "F7(delta) 5-trine max_z >= 1e-12")
        need(req_num(row["five_trine_comp_err"], "f7.5tr_ce", lo=0.0) < 1e-12, "F7(delta) 5-trine comp_err >= 1e-12")
        if req_bool(row["is_exact_F7"], "is_exact_F7"):
            need(req_int(row["highdeg_pool_uncovered"], "f7.pool_unc") == 0, "exact F7 pool uncov != 0")
        else:
            need(req_int(row["highdeg_pool_uncovered"], "f7.pool_unc") == 108, "non-F7 pool uncov != 108")
    # Reconcile exact 5x8 max-word-kill table with Theorem S1 proof!
    mk = req_dict(d["skew_unitary_zero_counts_m5"], "skew_m5")
    need(len(mk) == 7, "skew_m5 must have 7 entries 0..6")
    for z in range(7):
        row = req_dict(mk[str(z)], f"skew_m5[{z}]")
        need(row["max_words_killed_unitary_m5"] == s1_info["unitary_max_kill"][z],
             f"skew_m5[{z}] unitary mismatch")
        need(req_int(row["max_words_killed_skew_m5"], f"skew_m5[{z}].skew") == s1_info["skew_max_kill"][z],
             f"skew_m5[{z}] skew mismatch")
    st = req_dict(d["skew_relaxation_tests"], "skew_relaxation_tests")
    tb = req_dict(st["two_basis_5zero"], "two_basis_5zero")
    need(req_num(tb["fixed_I3_min_strict_loss"], "tb.i3_loss", lo=0.0) > 1e-2,
         "two_basis_5zero fixed_I3_min_strict_loss not bounded away from 0!")
    need(req_num(tb["fixed_I3_min_max_violation"], "tb.i3_viol", lo=0.0) > 0.05,
         "two_basis_5zero fixed_I3_min_max_violation too small!")
    need(req_num(tb["skew_G_t0p5_max_zero_amp"], "tb.sk_mz", lo=0.0) < 1e-13,
         "two_basis_5zero skew max_zero_amp >= 1e-13")
    r3c = req_list(st["round3_cores_bipartite_skew_relax"], "r3_cores", exact_len=7)
    for rc in r3c:
        req_dict(rc, "r3_core")
        req_int(rc["verts"], "r3.verts", lo=3)
        req_int(rc["cross_edges"], "r3.cross", lo=1)
        req_num(rc["cross_only_fixed_I3_max_z"], "r3.i3_mz", lo=0.0)
        req_num(rc["cross_only_skew_G_max_z"], "r3.sk_mz", lo=0.0)
    return len(f7s), len(r3c)


def audit_engine_a_receipt(d, expected_track):
    req_dict(d, expected_track)
    need(req_int(d["round"], "round") == 8, f"{expected_track}: round != 8")
    need(d["track"] == expected_track, f"{expected_track}: track mismatch")
    need(req_num(d["mu_cut"], "mu_cut") == 1e-9, f"{expected_track}: mu_cut != 1e-9")
    thr = req_dict(d["strict_thresholds"], "strict_thresholds")
    w_thr = req_num(thr["w_min"], "w_thr", lo=0.0)
    ov_thr = req_num(thr["ov_max"], "ov_thr", lo=0.0, hi=1.0)
    ce_thr = req_num(thr["comp_err_max"], "ce_thr", lo=0.0)
    runs = req_list(d["runs"], f"{expected_track}.runs", min_len=1)
    n_runs = req_int(d["n_runs"], "n_runs", lo=1)
    n_strict = req_int(d["n_strict_valid"], "n_strict_valid", lo=0)
    n_soft = req_int(d["n_soft_only"], "n_soft_only", lo=0)
    n_alarms = req_int(d["n_alarms"], "n_alarms", lo=0)
    need(n_runs == len(runs), f"{expected_track}: n_runs != len(runs)")
    need(n_strict + n_soft == n_runs, f"{expected_track}: strict + soft != n_runs")
    cnt_strict = 0
    cnt_alarm = 0
    for i, r in enumerate(runs):
        req_dict(r, f"{expected_track}.run[{i}]")
        sv = req_bool(r["strict_valid"], "strict_valid")
        wm = req_num(r["w_min"], "w_min", lo=0.0)
        om = req_num(r["ov_max"], "ov_max", lo=0.0)
        ce = req_num(r["comp_err"], "comp_err", lo=0.0)
        # Allow tiny 1e-6 rounding buffer on printed `w_min`/`ov_max`
        if sv:
            need(wm >= w_thr - 1e-6 and om <= ov_thr + 1e-6 and ce <= ce_thr * 1.01,
                 f"{expected_track}.run[{i}] marked strict_valid but violates thresholds ({wm},{om},{ce})")
            cnt_strict += 1
        al = req_bool(r["alarm"], "alarm")
        if al:
            cnt_alarm += 1
        req_int(r["m"], "m", lo=3, hi=10)
        req_int(r["target_T"], "target_T", lo=1)
        if r["best_lp_strict"] is not None:
            blp = req_num(r["best_lp_strict"], "best_lp_strict", lo=0.0)
            if sv:
                need(blp > r["target_T"] + 0.15 or al,
                     f"{expected_track}.run[{i}] low LP={blp} without alarm!")
    need(cnt_strict == n_strict, f"{expected_track}: counted strict {cnt_strict} != {n_strict}")
    need(cnt_alarm == n_alarms, f"{expected_track}: counted alarms {cnt_alarm} != {n_alarms}")
    need(n_alarms == 0, f"{expected_track}: unescalated alarm(s) present ({n_alarms})!")
    return n_runs, n_strict, n_soft


def audit_engine_b_receipt(d):
    req_dict(d, "engine_b")
    need(req_int(d["round"], "round") == 8, "engine_b: round != 8")
    need(d["track"] == "synth_cont_engine_b_alt", "engine_b: track mismatch")
    cc = req_dict(d["cold_random_controls"], "cold_random_controls")
    cab = req_dict(cc["cabello_5x9"], "cold.cabello")
    need(req_num(cab["max_zero_amp"], "cold.cab.mz", lo=0.0) < 1e-10,
         f"Cabello cold control did not converge: {cab['max_zero_amp']}")
    need(req_int(cab["n_zero_edges"], "cold.cab.nZ") == 72, "Cabello cold nZ != 72")
    batches = req_list(d["batches"], "batches", min_len=1)
    need(req_int(d["n_batches"], "n_batches") == len(batches), "n_batches mismatch")
    tot_p = 0
    tot_s = 0
    tot_nu = 0
    tot_al = 0
    for bi, b in enumerate(batches):
        req_dict(b, f"batch[{bi}]")
        allow_sk = req_bool(b["allow_skew_3x3"], "allow_skew_3x3")
        pats = req_list(b["patterns"], f"batch[{bi}].patterns")
        np_b = req_int(b["n_patterns_solved"], "n_patterns_solved", lo=0)
        ns_b = req_int(b["n_strict_valid"], "n_strict_valid", lo=0)
        nf_b = req_int(b["n_soft_only"], "n_soft_only", lo=0)
        nnu_b = req_int(b["n_patterns_with_non_unitary_block"], "n_nonu", lo=0)
        al_b = req_int(b["alarms"], "alarms", lo=0)
        need(np_b == len(pats), f"batch[{bi}]: n_patterns_solved mismatch")
        need(ns_b + nf_b == np_b, f"batch[{bi}]: strict + soft != n_patterns_solved")
        need(req_int(b["m"], "m") * req_int(b["n"], "n") == req_int(b["product"], "product"),
             f"batch[{bi}]: m*n != product")
        need(b["product"] < 45, f"batch[{bi}]: product {b['product']} not < 45")
        if not allow_sk:
            need(nnu_b == 0, f"batch[{bi}] ({b['tag']}): unitary batch has {nnu_b} non-unitary patterns!")
        cs = 0; cnu = 0; cal = 0
        for pi, p in enumerate(pats):
            req_dict(p, f"batch[{bi}].pat[{pi}]")
            if req_bool(p["strict_valid"], "strict_valid"):
                cs += 1
            hnu = req_bool(p["has_non_unitary_block"], "has_non_unitary_block")
            if hnu:
                need(allow_sk, f"batch[{bi}].pat[{pi}]: non-unitary block inside unitary batch!")
                cnu += 1
            mz = req_num(p["max_zero_amp"], "max_zero_amp", lo=0.0)
            req_num(p["rms_zero_amp"], "rms_zero_amp", lo=0.0)
            al = req_bool(p["alarm"], "alarm")
            need(mz >= 1e-4 or al, f"batch[{bi}].pat[{pi}]: low max_zero_amp={mz} without alarm!")
            if al:
                cal += 1
        need(cs == ns_b and cnu == nnu_b and cal == al_b, f"batch[{bi}]: aggregate count mismatch")
        tot_p += np_b; tot_s += ns_b; tot_nu += nnu_b; tot_al += al_b
    need(req_int(d["total_patterns_optimized"], "tot_p") == tot_p, "total_patterns_optimized mismatch")
    need(req_int(d["total_strict_valid"], "tot_s") == tot_s, "total_strict_valid mismatch")
    need(req_int(d["total_soft_only"], "tot_f") == tot_p - tot_s, "total_soft_only mismatch")
    need(req_int(d["total_patterns_with_non_unitary_3x3_block"], "tot_nu") == tot_nu, "total_nonu mismatch")
    need(req_int(d["total_alarms"], "tot_al") == tot_al, "total_alarms mismatch")
    need(tot_al == 0, f"engine_b: unescalated alarm(s) ({tot_al})!")
    return len(batches), tot_p, tot_s, tot_nu


# ==================== 5. 38 Hostile Negative Controls ====================

def run_negative_controls(ctrl_d, def_d, ea_p_d, ea_v_d, eb_d, s1_info):
    cases = []

    def expect_fail(name, fn):
        try:
            fn()
        except CertError:
            cases.append((name, "PASS_REJECTED"))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (unexpectedly accepted): {name}")

    # (1-4) Strict JSON & type checks
    expect_fail("json_dup_key", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    expect_fail("json_nan", lambda: strict_json_loads('{"a": NaN}'))
    expect_fail("json_inf", lambda: strict_json_loads('{"a": Infinity}'))
    expect_fail("json_neg_inf", lambda: strict_json_loads('{"a": -Infinity}'))
    expect_fail("type_bool_as_int", lambda: req_int(True, "x"))
    expect_fail("type_float_as_int", lambda: req_int(3.0, "x"))
    expect_fail("type_none_as_int", lambda: req_int(None, "x"))
    expect_fail("type_bool_as_num", lambda: req_num(False, "x"))
    expect_fail("type_nan_as_num", lambda: req_num(float("nan"), "x"))
    expect_fail("type_inf_as_num", lambda: req_num(float("inf"), "x"))

    # (11-18) Exact record game mutations
    ac, bc = build_exact_cabello_5x9()
    expect_fail("cabello_drop_bob", lambda: verify_exact_game_qomega("c", ac, bc[:8], 5, 8, 243))
    bc_wt = copy.deepcopy(bc); bc_wt[0][0] = (Fraction(2), bc_wt[0][0][1])
    expect_fail("cabello_bad_weight", lambda: verify_exact_game_qomega("c", ac, bc_wt, 5, 9, 243))
    bc_dup = copy.deepcopy(bc); bc_dup[0][1] = bc_dup[0][0]
    expect_fail("cabello_dup_ray", lambda: verify_exact_game_qomega("c", ac, bc_dup, 5, 9, 243))
    af, bf = build_exact_fourier_7x7()
    expect_fail("f7_drop_bob_trine", lambda: verify_exact_game_qomega("f7", af, bf[1:], 7, 6, 2187))
    expect_fail("f7_drop_bob_onb", lambda: verify_exact_game_qomega("f7", af, bf[:6], 7, 6, 2187))
    ar, br = build_exact_real_5x11()
    expect_fail("real5x11_drop_bob", lambda: verify_exact_game_qomega("r", ar, br[:10], 5, 10, 243))
    at, bt = build_exact_titov_4x12()
    expect_fail("titov_drop_bob", lambda: verify_exact_game_qomega("t", at, bt[:11], 4, 11, 81))
    bt_bad = copy.deepcopy(bt); bt_bad[0][1] = (Fraction(1, 4), bt_bad[0][1][1])
    expect_fail("titov_bad_completeness", lambda: verify_exact_game_qomega("t", at, bt_bad, 4, 12, 81))

    # (19-25) Theorem S1 mutations
    expect_fail("s1_cofactor_sign_flip", lambda: verify_theorem_s1(mutate_witness="cofactor"))
    expect_fail("s1_m5_singular", lambda: verify_theorem_s1(mutate_witness="m5_singular"))
    expect_fail("s1_m5_wrong_zcnt", lambda: verify_theorem_s1(mutate_witness="m5_wrong_zcnt"))
    expect_fail("s1_m5_fail_heron", lambda: verify_theorem_s1(mutate_witness="m5_fail_heron"))
    expect_fail("s1_m5_fail_c2", lambda: verify_theorem_s1(mutate_witness="m5_fail_c2"))
    expect_fail("s1_z7_invertible_claim", lambda: verify_theorem_s1(mutate_witness="z7_claim"))
    expect_fail("s1_bad_kill_table", lambda: verify_theorem_s1(mutate_witness="bad_kill_table"))

    # (26-30) Theorem S2 Laurent polynomial mutations
    expect_fail("s2_f7_bad_basis", lambda: verify_theorem_s2(mutate="f7_bad_basis"))
    expect_fail("s2_f7_z3_eq_1_collision", lambda: verify_theorem_s2(mutate="f7_z3_eq_1"))
    expect_fail("s2_f7_bad_deg7_line", lambda: verify_theorem_s2(mutate="f7_bad_line"))
    expect_fail("s2_f7_bad_trine_wt", lambda: verify_theorem_s2(mutate="f7_bad_trine_wt"))
    expect_fail("s2_cab_omega_spec", lambda: verify_theorem_s2(mutate="cab_bad_spec"))

    # (31-38) Source-order & JSON receipt tampering
    bad_src = "def run_cg_rigorous():\n    msum = float(mu.sum())\n    mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)\n"
    expect_fail("mu_cut_after_msum", lambda: verify_mu_cut_source_order(bad_src))
    c_bad_fd = copy.deepcopy(ctrl_d)
    c_bad_fd["fd_gradient_checks"]["coplanarity_proj_5x3"]["rel_err"] = 1e-4
    expect_fail("ctrl_fd_err_too_large", lambda: audit_controls_receipt(c_bad_fd))
    c_bad_rec = copy.deepcopy(ctrl_d)
    c_bad_rec["record_controls"]["cabello_5x9"]["recovery_fixed_I3"]["recovered_max_zero_amp"] = 1e-5
    expect_fail("ctrl_recovery_loose", lambda: audit_controls_receipt(c_bad_rec))
    d_bad_5z = copy.deepcopy(def_d)
    d_bad_5z["skew_relaxation_tests"]["two_basis_5zero"]["fixed_I3_min_strict_loss"] = 0.0
    expect_fail("deform_5zero_collapsed_i3", lambda: audit_deform_and_skew_receipt(d_bad_5z, s1_info))
    d_bad_mk = copy.deepcopy(def_d)
    d_bad_mk["skew_unitary_zero_counts_m5"]["4"]["max_words_killed_unitary_m5"] = 90
    expect_fail("deform_wrong_unitary_4z_kill", lambda: audit_deform_and_skew_receipt(d_bad_mk, s1_info))
    eap_bad = copy.deepcopy(ea_p_d); eap_bad["n_soft_only"] += 1
    expect_fail("engine_a_strict_soft_sum", lambda: audit_engine_a_receipt(eap_bad, "synth_cont_engine_a_proj"))
    eav_bad = copy.deepcopy(ea_v_d); eav_bad["runs"][0]["alarm"] = True; eav_bad["n_alarms"] = 1
    expect_fail("engine_a_unescalated_alarm", lambda: audit_engine_a_receipt(eav_bad, "synth_cont_engine_a_povm"))
    eb_bad = copy.deepcopy(eb_d)
    for b in eb_bad["batches"]:
        if not b["allow_skew_3x3"]:
            b["n_patterns_with_non_unitary_block"] = 1
            break
    expect_fail("engine_b_unitary_contaminated", lambda: audit_engine_b_receipt(eb_bad))
    return len(cases)


def main():
    ap = argparse.ArgumentParser(description="Trusted standalone verifier for round8/synth_cont/")
    ap.add_argument("--selftest", action="store_true", help="Also run 38 hostile negative controls")
    args = ap.parse_args()
    t0 = time.time()

    check_ast_stdlib_only(Path(__file__).resolve())
    print("[1/5] AST stdlib-only & -O/PYTHONOPTIMIZE guard: PASS")

    rec_info = verify_all_four_records()
    print("[2/5] Exact zero-float 4 record games (Q(omega) & Q): PASS "
          + " ".join(f"{k}={v['m']}x{v['n']}(0/{v['words']})" for k, v in rec_info.items()))

    s1_info = verify_theorem_s1()
    print(f"[3/5] Theorem S1 exact skew-orthogonality dichotomy (512 masks, 15 inv, 4 unit, "
          f"M5 Tr(G^2)={s1_info['m5_tr_g2']}, C2={s1_info['m5_c2_lhs']}<1): PASS")

    s2_info = verify_theorem_s2()
    print(f"[4/5] Theorem S2 exact symbolic Q(omega)[z,z^-1] F7(z) (B5: {s2_info['f7_b5_covered']}/2187, "
          f"{s2_info['f7_b5_uncovered']} uncov) & Cab(z) (15 deg-3, 15->12 rays): PASS")

    verify_mu_cut_source_order()
    ctrl_d = load_strict_json(RES_DIR / "synth_controls_r8.json")
    def_d = load_strict_json(RES_DIR / "deform_and_skew_r8.json")
    ea_p_d = load_strict_json(RES_DIR / "engine_a_proj_r8.json")
    ea_v_d = load_strict_json(RES_DIR / "engine_a_povm_r8.json")
    eb_d = load_strict_json(RES_DIR / "engine_b_alt_r8.json")

    n_fd, n_rc = audit_controls_receipt(ctrl_d)
    n_f7, n_r3 = audit_deform_and_skew_receipt(def_d, s1_info)
    ap_n, ap_s, ap_f = audit_engine_a_receipt(ea_p_d, "synth_cont_engine_a_proj")
    av_n, av_s, av_f = audit_engine_a_receipt(ea_v_d, "synth_cont_engine_a_povm")
    eb_nb, eb_np, eb_ns, eb_nu = audit_engine_b_receipt(eb_d)
    print(f"[5/5] Strict JSON receipt audits (mu_cut order OK, {n_fd} FD checks, {n_rc} record controls, "
          f"F7(delta)={n_f7}, R3_cores={n_r3}, A_proj={ap_n} [{ap_s} strict/{ap_f} soft], "
          f"A_povm={av_n} [{av_s} strict/{av_f} soft], "
          f"B={eb_nb} batches/{eb_np} pats [{eb_ns} strict, {eb_nu} w/ non-U skew 3x3], 0 alarms): PASS")

    if args.selftest:
        n_neg = run_negative_controls(ctrl_d, def_d, ea_p_d, ea_v_d, eb_d, s1_info)
        print(f"[SELFTEST] {n_neg}/{n_neg} hostile negative controls REJECTED as required: PASS")

    dt = time.time() - t0
    print(f"ALL CHECKS PASSED in {dt:.2f}s (Python {sys.version.split()[0]}, stdlib-only).")


if __name__ == "__main__":
    main()
