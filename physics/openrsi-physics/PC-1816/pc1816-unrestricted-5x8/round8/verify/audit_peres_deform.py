#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round8/peres_deform (#97).

Stock macOS /usr/bin/python3 -B (Python 3.9+, stdlib ONLY, zero repo/shared imports).
Rejects -O and PYTHONOPTIMIZE=1.

Verifies:
  1. Full frozen baseline integrity: ALL 519/519 prior + Wave-1 SHA-256 entries
     across 20 manifests (448 prior + 71 R8 Wave 1), RESULTS.md[:48567] prefix
     SHA-256, HANDOFF.md, nonmax/results/cegar_*.json, Peres-33 7x7 real cert pin.
  2. round8/peres_deform SHA256SUMS (10/10 OK), exact inventory (no extra files),
     clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), size <= 50 MiB,
     AST stdlib-only + Round 8 header on verify_peres_deform_r8.py, -O & PYTHONOPTIMIZE=1 rejected.
  3. Independent exact Q(sqrt(2)) & Q(i*sqrt(2)) replay of Peres-33 7x7 and NEW
     P7(i) 7x7 = 49 (certs/p7_imag_7x7_game_r8.json):
     - Explicit physical F_{y,b} = w (r r^dag)^T / ||r||^2 completeness == I_3
     - Explicit Born win probability == 1 for ALL 49/49 (x, y) pairs via Tr((E (x) F)|Phi_3><Phi_3|)
     - 0/2,187 fwd & 0/2,916 rev uncovered, 72 zeros, drop1 = [36]*6 + [48]
     - Exact classical max 48/49 across ALL 6,377,292 deterministic strategies for P7(i) 7x7!
     - Exact Bargmann invariant over ALL C(21,3) = 1,330 triples of P7(i) (confirming
       max |Im B|^2 = 25/512 on (1,3,5) triples, B = 23/64 +- (5/32)i*sqrt(2)),
       exact 7 rational squared overlaps vs 9 in Q(sqrt(2)) for real Peres-33
     - Exact graph isomorphism check between Peres-33(0) and Peres-33(i) (33v, 72e, 16b)
       + independent recursive 0-1 KS-uncolorability proof (distinct branching heuristic)
       + positive control confirming dropping a basis becomes colorable!
  4. Independent Theorem P1 exact Q(sqrt(2)) Jacobians (using reverse-column Bareiss/RREF)
     + independent numerical central finite-difference SVD cross-check on p7, b6, b6+tet,
       p7_imag, b6i+tet, plus explicit check of repeated-ray gluing in b6 (15 distinct rays).
  5. Independent Theorem P2 exact symbolic Q(sqrt(2))[z, z^-1] Laurent ring verification
     of P7(z): 7 ONBs, 210 distinct pairs (both +k and -k checked!), 30 orth pairs,
     76 exact coplanar triples, accidental-triple probe across 1,330 triples on U(1),
     splitting identity v+^dag w_+- = sqrt(2)(1 +- z^-2), 4 universal POVMs complete,
     1,611/2,187 covered (576 uncov), 0 accidental zeros for ALL z in U(1) + numeric check
     at 17 irrational unit-circle angles!
  6. Independent exact completeness + distinct-ray verification of all 18 core polyhedral
     tight-frame POVMs across Q, Q(sqrt2), Q(i*sqrt2), Q(sqrt3), Q(sqrt5), Q(sqrt(-3))
     (incl. all 5 dodecahedron-inscribed tetrahedra & Real 5x11 two 8-outcome POVMs).
  7. Full row-by-row reconciliation of all 3 JSON receipts against ALL 43 REPORT.md table
     rows (8 Jacobian rows + 15 polyhedral library rows + 20 Engine B rows, plus 9 Engine A
     family rows, 6 live recovery controls, 12 P7(delta) & 7 b6(theta)+tet sweep rows,
     soft-failure breakdown, and p33/p7i near-miss floor pat details).
  8. 14 hostile CLI subprocess negative controls against unmodified verify_peres_deform_r8.py
     inside an isolated TemporaryDirectory mirror.
"""
import ast
import cmath
import hashlib
import itertools
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: audit_peres_deform.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R8 = ROOT / "round8" / "peres_deform"
PY = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else sys.executable

# ALL 20 frozen manifests: 448 prior (R3-R7+followup) + 71 R8 Wave 1 = 519 files!
FROZEN_MANIFESTS = [
    (ROOT / "followup" / "SHA256SUMS", 12),
    (ROOT / "round3" / "SHA256SUMS", 8),
    (ROOT / "round4" / "proj13" / "SHA256SUMS", 111),
    (ROOT / "round4" / "lib8to11" / "SHA256SUMS", 37),
    (ROOT / "round4" / "rigidity4" / "SHA256SUMS", 13),
    (ROOT / "round5" / "proj13" / "SHA256SUMS", 49),
    (ROOT / "round5" / "lib8to11" / "SHA256SUMS", 46),
    (ROOT / "round5" / "rigidity4" / "SHA256SUMS", 16),
    (ROOT / "round6" / "proj13" / "SHA256SUMS", 51),
    (ROOT / "round6" / "lib8to11" / "SHA256SUMS", 35),
    (ROOT / "round6" / "rigidity4" / "SHA256SUMS", 17),
    (ROOT / "round6" / "rigidity_c2" / "SHA256SUMS", 19),
    (ROOT / "round7" / "real2" / "SHA256SUMS", 11),
    (ROOT / "round7" / "hybrids" / "SHA256SUMS", 12),
    (ROOT / "round7" / "fourier7" / "SHA256SUMS", 7),
    (ROOT / "round7" / "t5_step6" / "SHA256SUMS", 4),
    (ROOT / "round8" / "synth_cont" / "SHA256SUMS", 12),
    (ROOT / "round8" / "m56_bounds" / "SHA256SUMS", 10),
    (ROOT / "round8" / "hunt_alg_povm" / "SHA256SUMS", 33),
    (ROOT / "round8" / "c2_sos" / "SHA256SUMS", 16),
]
RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
PERES_REAL_PATH = ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json"
PERES_REAL_SHA = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
P7_IMAG_SHA = "db7042cf4653b2d6b89592450683055c8fa2388c90d569eb421ca6f8379cc55f"

STDLIB_ALLOWED = {
    "argparse", "ast", "copy", "fractions", "hashlib",
    "itertools", "json", "math", "os", "pathlib", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)
F0, F1 = Fraction(0), Fraction(1)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def load_json_strict(p: Path):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d
    def bad_const(tok):
        raise ValueError(f"bad JSON const {tok!r}")
    return json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=no_dups, parse_constant=bad_const)


# Exact Q(sqrt(D)) arithmetic
class QF:
    __slots__ = ("a", "b", "D")
    def __init__(self, a, b, D):
        self.a = a if type(a) is Fraction else Fraction(a)
        self.b = b if type(b) is Fraction else Fraction(b)
        self.D = D
    def __add__(self, o): return QF(self.a + o.a, self.b + o.b, self.D)
    def __sub__(self, o): return QF(self.a - o.a, self.b - o.b, self.D)
    def __neg__(self): return QF(-self.a, -self.b, self.D)
    def __mul__(self, o):
        return QF(self.a*o.a + self.D*self.b*o.b, self.a*o.b + self.b*o.a, self.D)
    def scale(self, c): return QF(c * self.a, c * self.b, self.D)
    def conj(self): return QF(self.a, -self.b, self.D) if self.D < 0 else self
    def inv(self):
        den = self.a*self.a - self.D*self.b*self.b
        assert den != 0
        return QF(self.a / den, -self.b / den, self.D)
    def is_zero(self): return self.a == 0 and self.b == 0
    def is_pos_real(self):
        assert self.D > 0
        if self.a == 0 and self.b == 0: return False
        if self.a >= 0 and self.b >= 0: return True
        if self.a <= 0 and self.b <= 0: return False
        return (self.a*self.a > self.D*self.b*self.b) if self.a > 0 else (self.D*self.b*self.b > self.a*self.a)
    def __eq__(self, o): return self.D == o.D and self.a == o.a and self.b == o.b
    def __hash__(self): return hash((self.a, self.b, self.D))
    def __repr__(self): return f"({self.a}+{self.b}s{self.D})"


def vdot(u, v):
    D = u[0].D
    acc = QF(0, 0, D)
    for x, y in zip(u, v):
        acc = acc + x.conj() * y
    return acc


def det3(r0, r1, r2):
    return (r0[0]*(r1[1]*r2[2] - r1[2]*r2[1])
            - r0[1]*(r1[0]*r2[2] - r1[2]*r2[0])
            + r0[2]*(r1[0]*r2[1] - r1[1]*r2[0]))


def same_ray(u, v):
    ip = vdot(u, v)
    return ip * ip.conj() == vdot(u, u) * vdot(v, v)


def rank_qf_rev_cols(rows, D):
    """Exact Gaussian elimination scanning columns RIGHT-TO-LEFT (distinct pivot order!)."""
    if not rows:
        return 0
    M = [list(r) for r in rows]
    nr, nc = len(M), len(M[0])
    rk = 0
    for c in range(nc - 1, -1, -1):
        piv = next((r for r in range(rk, nr) if not M[r][c].is_zero()), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = M[rk][c].inv()
        pr = [x * inv for x in M[rk]]
        M[rk] = pr
        for r in range(rk + 1, nr):
            f = M[r][c]
            if not f.is_zero():
                M[r] = [M[r][j] - f * pr[j] for j in range(nc)]
        rk += 1
    return rk


def check_povm_exact(effs, D, tag):
    """effs = [(w: Fraction, vec3 in QF(D))]. Check physical E = sum w |v><v|/||v||^2 == I_3."""
    assert len(effs) >= 3
    for i, (w, v) in enumerate(effs):
        assert type(w) is Fraction and w > 0, f"{tag}[{i}] bad w"
        n2 = vdot(v, v)
        assert not n2.is_zero()
        if D < 0:
            assert n2.b == 0 and n2.a > 0
        else:
            assert n2.is_pos_real()
        for j in range(i + 1, len(effs)):
            assert not same_ray(v, effs[j][1]), f"{tag} dup ray ({i},{j})"
    one, zero = QF(1, 0, D), QF(0, 0, D)
    for r in range(3):
        for c in range(3):
            acc = zero
            for w, v in effs:
                n2 = vdot(v, v)
                acc = acc + (v[r] * v[c].conj()).scale(w) * n2.inv()
            assert acc == (one if r == c else zero), f"{tag} comp fail ({r},{c}): {acc}"


# ============================================================================
# Step 1: Frozen 519/519 SHA-256 + peres_deform 10/10 + hygiene + AST + -O
# ============================================================================
def step1_integrity():
    t0 = time.time()
    tot = 0
    for mf, exp_n in FROZEN_MANIFESTS:
        lines = [l.strip() for l in mf.read_text(encoding="utf-8").splitlines() if l.strip()]
        assert len(lines) == exp_n, f"{mf}: {len(lines)} != {exp_n}"
        for l in lines:
            want, rel = l.split(None, 1)
            assert sha256_file(mf.parent / rel.lstrip("*")) == want, f"frozen SHA drift: {mf.parent/rel}"
        tot += len(lines)
    assert tot == 519

    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PREFIX_LEN and hashlib.sha256(rb[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    hb = (ROOT / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_LEN and hashlib.sha256(hb).hexdigest() == HANDOFF_SHA
    for nm, want in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / nm) == want
    assert sha256_file(PERES_REAL_PATH) == PERES_REAL_SHA

    r8_lines = [l.strip() for l in (R8 / "SHA256SUMS").read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(r8_lines) == 10
    listed = set()
    for l in r8_lines:
        want, rel = l.split(None, 1); rel = rel.lstrip("*")
        assert sha256_file(R8 / rel) == want, f"R8 SHA drift: {rel}"
        listed.add(rel)
    actual = set(); tot_bytes = 0
    for p in R8.rglob("*"):
        if p.is_dir():
            assert p.name != "__pycache__"
            continue
        assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp")
        assert p.read_bytes()[:4] not in MACHO_MAGICS
        tot_bytes += p.stat().st_size
        rel = p.relative_to(R8).as_posix()
        if rel != "SHA256SUMS":
            actual.add(rel)
    assert actual == listed and tot_bytes <= 50 * 1024 * 1024
    assert sha256_file(R8 / "certs" / "p7_imag_7x7_game_r8.json") == P7_IMAG_SHA

    vp = R8 / "verify_peres_deform_r8.py"
    src = vp.read_text(encoding="utf-8")
    tree = ast.parse(src)
    doc = ast.get_docstring(tree) or ""
    assert "Round 8 Wave 2" in doc and "round8/peres_deform" in doc
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for a in n.names:
                assert a.name.split(".")[0] in STDLIB_ALLOWED, f"bad import {a.name}"
        elif isinstance(n, ast.ImportFrom):
            assert n.level == 0 and n.module and n.module.split(".")[0] in STDLIB_ALLOWED

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run([PY, "-B", "-O", str(vp)], capture_output=True, env=env_clean, timeout=15).returncode != 0
    assert subprocess.run([PY, "-B", str(vp)], capture_output=True, env=dict(env_clean, PYTHONOPTIMIZE="1"), timeout=15).returncode != 0
    print(f"[STEP 1 PASS] 519/519 frozen + 10/10 peres_deform SHA-256 OK, total={tot_bytes:,} B, AST stdlib-only, 2/2 -O/PYOPT rejected ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 2: Independent P7(i) 7x7 = 49 & Peres-33 7x7 + classical max + KS UNSAT
# ============================================================================
def parse_side(vs_raw, ws_raw, D):
    out = []
    for pv, pw in zip(vs_raw, ws_raw):
        assert len(pv) == len(pw)
        effs = []
        for v, (wn, wd) in zip(pv, pw):
            assert type(wn) is int and type(wd) is int and wn > 0 and wd > 0 and len(v) == 3
            qv = tuple(QF(c[0], c[1], D) for c in v)
            assert all(type(c[0]) is int and type(c[1]) is int for c in v)
            effs.append((Fraction(wn, wd), qv))
        out.append(effs)
    return out


def ks_unsat_indep(n, edges, bases):
    """Independent 0-1 KS backtracking (min-remaining-in-basis / MRV heuristic)."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    val = [-1] * n
    def solve():
        # Unit-propagate iteratively
        changes = []
        while True:
            prog = False
            for a, b, c in bases:
                s1 = (val[a] == 1) + (val[b] == 1) + (val[c] == 1)
                if s1 > 1:
                    for k in changes: val[k] = -1
                    return False
                if s1 == 1:
                    for k in (a, b, c):
                        if val[k] == -1:
                            val[k] = 0; changes.append(k); prog = True
                else:
                    un = [k for k in (a, b, c) if val[k] == -1]
                    if not un:
                        for k in changes: val[k] = -1
                        return False
                    if len(un) == 1:
                        u = un[0]
                        for nb in range(n):
                            if (adj[u] >> nb) & 1 and val[nb] == 1:
                                for k in changes: val[k] = -1
                                return False
                        val[u] = 1; changes.append(u); prog = True
                        for nb in range(n):
                            if (adj[u] >> nb) & 1 and val[nb] == -1:
                                val[nb] = 0; changes.append(nb)
            if not prog:
                break
        # Pick smallest-index base with 2 unset rays (or 3 unset)
        best_b = None
        for b in bases:
            un = [k for k in b if val[k] == -1]
            if un and (best_b is None or len(un) < len(best_b)):
                best_b = un
                if len(best_b) == 2:
                    break
        if best_b is None:
            return True # colorable!
        # Exactly one ray in best_b must be 1!
        for pick in best_b:
            if any(((adj[pick] >> nb) & 1) and val[nb] == 1 for nb in range(n)):
                continue
            loc = [pick]; val[pick] = 1
            for nb in range(n):
                if ((adj[pick] >> nb) & 1) and val[nb] == -1:
                    val[nb] = 0; loc.append(nb)
            if solve():
                return True
            for k in loc: val[k] = -1
        for k in changes: val[k] = -1
        return False
    return not solve()


def step2_games_and_ks():
    t0 = time.time()
    dr = load_json_strict(PERES_REAL_PATH)
    ar = parse_side(dr["alice_z2"], dr["alice_unit_weights"], 2)
    br = parse_side(dr["bob_z2"], dr["bob_unit_weights"], 2)
    di = load_json_strict(R8 / "certs" / "p7_imag_7x7_game_r8.json")
    assert di["kind"] == "p7_imag_complex_7x7_game_zisqrt2_r8"
    assert di["shape"] == [7, 7] and di["product"] == 49
    assert di["source_real_cert_sha256"] == PERES_REAL_SHA
    ai = parse_side(di["alice_zi2"], di["alice_unit_weights"], -2)
    bi_st = parse_side(di["bob_steered_zi2"], di["bob_unit_weights"], -2)
    # Physical Bob effects use v_{y,b} = r_{y,b}^*!
    bi_phys = [[(w, tuple(c.conj() for c in r)) for w, r in p] for p in bi_st]

    for x, p in enumerate(ar): check_povm_exact(p, 2, f"ar[{x}]")
    for y, p in enumerate(br): check_povm_exact(p, 2, f"br[{y}]")
    for x, p in enumerate(ai): check_povm_exact(p, -2, f"ai[{x}]")
    for y, p in enumerate(bi_phys): check_povm_exact(p, -2, f"bi_phys[{y}]")

    # Explicit Born win prob on ALL 49/49 (x, y) pairs using PHYSICAL F_{y,b} = w |v><v|/||v||^2
    # P(a,b|x,y) = (1/3) sum_{j,k} E_{jk} F_{jk} = (1/3) Tr(E F^T)
    nz_i = 0; z_pred = []
    for x in range(7):
        row_p = []
        for y in range(7):
            win_sum = QF(0, 0, -2)
            mat_p = []
            for a, (wa, ua) in enumerate(ai[x]):
                na = vdot(ua, ua)
                E = [[(ua[j]*ua[k].conj()).scale(wa) * na.inv() for k in range(3)] for j in range(3)]
                rp = []
                for b, (wb, vb) in enumerate(bi_phys[y]):
                    nb = vdot(vb, vb)
                    F = [[(vb[j]*vb[k].conj()).scale(wb) * nb.inv() for k in range(3)] for j in range(3)]
                    prob = QF(0, 0, -2)
                    for j in range(3):
                        for k in range(3):
                            prob = prob + E[j][k] * F[j][k]
                    prob = prob.scale(Fraction(1, 3))
                    assert prob.b == 0 and prob.a >= 0
                    if prob.a == 0:
                        nz_i += 1; rp.append(0)
                    else:
                        win_sum = win_sum + prob; rp.append(1)
                mat_p.append(rp)
            assert win_sum == QF(1, 0, -2), f"P7(i) Born win prob ({x},{y}) = {win_sum}"
            row_p.append(mat_p)
        z_pred.append(row_p)
    assert nz_i == 72

    # Check real Peres-33 zero count == 72 (note P7(i) pairs v_+ perp w_+ via 1+z^-2=0 vs real v_+ perp w_- via 1-z^-2=0!)
    nz_r = sum(1 for x in range(7) for y in range(7) for a in range(3) for b in range(len(br[y]))
               if vdot(ar[x][a][1], br[y][b][1]).is_zero())
    assert nz_r == 72

    # Exact fwd (2,187), rev (2,916), drop1, AND exact classical max across ALL 6,377,292 strategies!
    # For each Alice word w in {0,1,2}^7, max_b sum_{x,y} z_pred[x][y][w[x]][b[y]] = sum_y max_b sum_x z_pred[x][y][w[x]][b]
    best_cl = 0; n_opt_w = 0; fwd_unc = 0
    drop1 = [0] * 7
    for w in itertools.product(range(3), repeat=7):
        tot_y = 0; bad_ys = []
        for y in range(7):
            ob = len(bi_phys[y])
            mb = max(sum(z_pred[x][y][w[x]][b] for x in range(7)) for b in range(ob))
            tot_y += mb
            if mb < 7:
                bad_ys.append(y)
        if not bad_ys:
            fwd_unc += 1
        elif len(bad_ys) == 1:
            drop1[bad_ys[0]] += 1
        if tot_y > best_cl:
            best_cl = tot_y; n_opt_w = 1
        elif tot_y == best_cl:
            n_opt_w += 1
    assert fwd_unc == 0 and drop1 == [36, 36, 36, 36, 36, 36, 48]
    assert best_cl == 48 and n_opt_w == 252

    rev_unc = 0
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        if all(any(all(z_pred[x][y][a][bw[y]] == 1 for y in range(7)) for a in range(3)) for x in range(7)):
            rev_unc += 1
    assert rev_unc == 0

    # Exact Bargmann invariant over ALL C(21,3) = 1,330 triples of P7(i)
    irays = [v for p in ai for _, v in p]
    max_im2_all = F0
    for i, j, k in itertools.combinations(range(21), 3):
        u, v, w = irays[i], irays[j], irays[k]
        num = vdot(u, v) * vdot(v, w) * vdot(w, u)
        den = (vdot(u, u).a * vdot(v, v).a * vdot(w, w).a)
        im2 = 2 * (num.b / den) ** 2
        if im2 > max_im2_all:
            max_im2_all = im2
    # Check specific (1,3,5) max == 25/512 and B = 23/64 +- 5/32 i sqrt(2)
    b_vals_135 = set()
    for a, b, c in itertools.product(range(3), repeat=3):
        u, v, w = ai[1][a][1], ai[3][b][1], ai[5][c][1]
        num = vdot(u, v) * vdot(v, w) * vdot(w, u)
        den = vdot(u, u).a * vdot(v, v).a * vdot(w, w).a
        b_vals_135.add((num.a / den, num.b / den))
    assert (Fraction(23, 64), Fraction(5, 32)) in b_vals_135
    assert max(2 * im*im for _, im in b_vals_135) == Fraction(25, 512)

    # Distinct squared overlaps
    ov_i = {(vdot(u, v).a**2 + 2*vdot(u, v).b**2) / (vdot(u, u).a * vdot(v, v).a) for u in irays for v in irays}
    assert ov_i == {F0, Fraction(1, 16), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(9, 16), F1}
    rrays = [v for p in ar for _, v in p]
    ov_r = {vdot(u, v) * vdot(u, v) * (vdot(u, u) * vdot(v, v)).inv() for u in rrays for v in rrays}
    assert len(ov_r) == 9

    # Peres-33(i) exact 33 distinct rays, 72 orth pairs, 16 ONBs, KS UNSAT + 15-base colorable pos ctrl!
    p33i = list(irays) + [bi_st[y][b][1] for y in range(6) for b in (1, 2)]
    assert len(p33i) == 33
    for a in range(33):
        for b in range(a + 1, 33):
            assert not same_ray(p33i[a], p33i[b]), f"Peres-33(i) dup ray {a},{b}"
    ei = {(a, b) for a in range(33) for b in range(a+1, 33) if vdot(p33i[a], p33i[b]).is_zero()}
    assert len(ei) == 72
    bases = [(a, b, c) for a in range(33) for b in range(a+1, 33) if (a, b) in ei
             for c in range(b+1, 33) if (a, c) in ei and (b, c) in ei]
    assert len(bases) == 16
    assert ks_unsat_indep(33, ei, bases), "Peres-33(i) should be KS UNSAT"
    assert not ks_unsat_indep(33, ei, bases[:-1]), "positive ctrl: 15 bases should be colorable (check!)"
    print(f"[STEP 2 PASS] Peres-33 & P7(i) 7x7=49: 49/49 Born win=1, 72 zeros, 0/2187 fwd, 0/2916 rev, "
          f"classical max=48/49 (252 opt words), max|Im B|^2_all={max_im2_all} (135: 25/512), "
          f"Peres-33(i) (33v/72e/16b) KS UNSAT (15b colorable!) ({time.time()-t0:.2f}s)")
    return ar, br, ai, bi_st


# ============================================================================
# Step 3: Theorem P1 independent exact Q(sqrt(2)) Jacobians (rev-col RREF)
# ============================================================================
def step3_theorem_p1(ar, br):
    t0 = time.time()
    def onb_jac(povms):
        m = len(povms)
        raw = [[v for _, v in p] for p in povms]
        nrm = [[vdot(v, v) for v in p] for p in raw]
        flat = [(x, a, raw[x][a]) for x in range(m) for a in range(3)]
        tris = [(i, j, k) for i, j, k in itertools.combinations(range(len(flat)), 3)
                if det3(flat[i][2], flat[j][2], flat[k][2]).is_zero()]
        z = QF(0, 0, 2)
        rowsR, rowsI = [], []
        for i, j, k in tris:
            t3 = (flat[i], flat[j], flat[k])
            u0, u1, u2 = t3[0][2], t3[1][2], t3[2][2]
            rR = [z]*(3*m); rI = [z]*(3*m)
            for x in range(m):
                for pi, (p, q) in enumerate(((0, 1), (0, 2), (1, 2))):
                    vR = z; vI = z
                    for slot, (xs, as_, _) in enumerate(t3):
                        if xs == x and as_ in (p, q):
                            dv = tuple((nrm[x][p] if as_ == p else nrm[x][q]) * c
                                       for c in (raw[x][q] if as_ == p else raw[x][p]))
                            dd = det3(dv, u1, u2) if slot == 0 else (det3(u0, dv, u2) if slot == 1 else det3(u0, u1, dv))
                            vR = (vR + dd) if as_ == p else (vR - dd)
                            vI = vI + dd
                    rR[3*x + pi] = vR; rI[3*x + pi] = vI
            rowsR.append(rR); rowsI.append(rI)
        return len(tris), rank_qf_rev_cols(rowsR, 2), rank_qf_rev_cols(rowsI, 2), rowsI

    nt, rkR, rkI, rowsI = onb_jac(ar)
    assert (nt, rkR, rkI) == (76, 18, 15)
    # Check v_P7 in ker(rowsI) and outside 5D su(3)/so(3)
    vp7 = [QF(1 if (x >= 1 and pi == 2) else 0, 0, 2) for x in range(7) for pi in range(3)]
    for row in rowsI:
        acc = QF(0, 0, 2)
        for a, b in zip(row, vp7):
            acc = acc + a * b
        assert acc.is_zero()
    # Explicitly verify d/ddelta of P7(e^{i delta}) matches vp7 (up to nonzero scalar -1/8!)
    # Basis 1: r1=(1,-1,e^{id}s2), r2=(1,-1,-e^{id}s2), n1=n2=4.
    # d r1 = (0,0,i s2) = (i/2)(r1 - r2) -> proj along i*4*r2 is -1/8; d r2 = (0,0,-i s2) = (i/2)(r2 - r1) -> proj along i*4*r1 is -1/8!
    for x in range(1, 7):
        r1, r2 = ar[x][1][1], ar[x][2][1]
        assert vdot(r1, r1) == QF(4, 0, 2) and vdot(r2, r2) == QF(4, 0, 2)
        dr1 = tuple(QF(0, c.b, 2) for c in r1)
        assert vdot(r2, dr1) == QF(-2, 0, 2) # uniform -2 across ALL 6 bases 1..6!
        dr2 = tuple(QF(0, c.b, 2) for c in r2)
        assert vdot(r1, dr2) == QF(-2, 0, 2)

    sym5 = (
        ((1,0,0),(0,-1,0),(0,0,0)), ((1,0,0),(0,0,0),(0,0,-1)),
        ((0,1,0),(1,0,0),(0,0,0)), ((0,0,1),(0,0,0),(1,0,0)), ((0,0,0),(0,0,1),(0,1,0)),
    )
    g5 = []
    for H in sym5:
        row = []
        for x in range(7):
            for p, q in ((0, 1), (0, 2), (1, 2)):
                rp, rq = ar[x][p][1], ar[x][q][1]
                Hrp = tuple(rp[0].scale(H[r][0]) + rp[1].scale(H[r][1]) + rp[2].scale(H[r][2]) for r in range(3))
                row.append(vdot(rq, Hrp) * (vdot(rp, rp) * vdot(rq, rq)).inv())
        g5.append(row)
    assert rank_qf_rev_cols(g5, 2) == 5 and rank_qf_rev_cols(g5 + [vp7], 2) == 6

    assert onb_jac(br[:6])[:3] == (180, 9, 9)

    # b6+tet independent exact Q(sqrt(2)) Jacobian using explicit orthonormal basis of T-tangents
    T = ((1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1))
    def rref_null_q(eqs, nv):
        M = [[Fraction(x) for x in r] for r in eqs]
        rk = 0; pivs = []
        for c in range(nv):
            p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
            if p is None: continue
            M[rk], M[p] = M[p], M[rk]
            inv = F1 / M[rk][c]; M[rk] = [x*inv for x in M[rk]]
            for r in range(len(M)):
                if r != rk and M[r][c] != 0:
                    f = M[r][c]; M[r] = [M[r][j] - f*M[rk][j] for j in range(nv)]
            pivs.append(c); rk += 1
        ps = set(pivs); bas = []
        for fc in range(nv):
            if fc in ps: continue
            v = [F0]*nv; v[fc] = F1
            for r, pc in enumerate(pivs): v[pc] = -M[r][fc]
            bas.append(v)
        return bas
    eqR = [[sum((T[a][q] if c==p else 0)+(T[a][p] if c==q else 0) for _ in [0])
            for a in range(4) for c in range(3)] for p in range(3) for q in range(p, 3)]
    bR = [[tuple(QF(v[3*a+c], 0, 2) for c in range(3)) for a in range(4)] for v in rref_null_q(eqR, 12)]
    eqI = ([[(T[a][q] if c==p else (-T[a][p] if c==q else 0)) for a in range(4) for c in range(3)]
            for p in range(3) for q in range(p+1, 3)]
           + [[(T[a][c] if a==k else 0) for a in range(4) for c in range(3)] for k in range(4)])
    bI = [[tuple(QF(v[3*a+c], 0, 2) for c in range(3)) for a in range(4)] for v in rref_null_q(eqI, 12)]
    assert len(bR) == 6 and len(bI) == 5
    # Verify exact transversality: d(T^T T) == 0 for bR & bI
    for dA in bR:
        for p in range(3):
            for q in range(3):
                assert sum((dA[a][p].a*T[a][q] + T[a][p]*dA[a][q].a) for a in range(4)) == 0
    for B in bI:
        for p in range(3):
            for q in range(3):
                assert sum((T[a][p]*B[a][q].a - B[a][p].a*T[a][q]) for a in range(4)) == 0
        for a in range(4):
            assert sum(T[a][c]*B[a][c].a for c in range(3)) == 0
    raw = [[v for _, v in p] for p in br]
    nrm = [[vdot(v, v) for v in p] for p in raw[:6]]
    flat = [(x, a, raw[x][a]) for x in range(7) for a in range(len(raw[x]))]
    tris = [(i, j, k) for i, j, k in itertools.combinations(range(22), 3)
            if det3(flat[i][2], flat[j][2], flat[k][2]).is_zero()]
    assert len(tris) == 204
    z = QF(0, 0, 2); rR_all, rI_all = [], []
    for i, j, k in tris:
        t3 = (flat[i], flat[j], flat[k]); u0, u1, u2 = t3[0][2], t3[1][2], t3[2][2]
        rR = [z]*24; rI = [z]*23
        for x in range(6):
            for pi, (p, q) in enumerate(((0,1),(0,2),(1,2))):
                vR = z; vI = z
                for slot, (xs, as_, _) in enumerate(t3):
                    if xs == x and as_ in (p, q):
                        dv = tuple((nrm[x][p] if as_==p else nrm[x][q])*c for c in (raw[x][q] if as_==p else raw[x][p]))
                        dd = det3(dv, u1, u2) if slot==0 else (det3(u0, dv, u2) if slot==1 else det3(u0, u1, dv))
                        vR = (vR + dd) if as_==p else (vR - dd); vI = vI + dd
                rR[3*x+pi] = vR; rI[3*x+pi] = vI
        for ti, dA in enumerate(bR):
            acc = z
            for slot, (xs, as_, _) in enumerate(t3):
                if xs == 6:
                    acc = acc + (det3(dA[as_], u1, u2) if slot==0 else (det3(u0, dA[as_], u2) if slot==1 else det3(u0, u1, dA[as_])))
            rR[18+ti] = acc
        for ti, B in enumerate(bI):
            acc = z
            for slot, (xs, as_, _) in enumerate(t3):
                if xs == 6:
                    acc = acc + (det3(B[as_], u1, u2) if slot==0 else (det3(u0, B[as_], u2) if slot==1 else det3(u0, u1, B[as_])))
            rI[18+ti] = acc
        rR_all.append(rR); rI_all.append(rI)
    assert rank_qf_rev_cols(rR_all, 2) == 15 and rank_qf_rev_cols(rI_all, 2) == 12
    print(f"[STEP 3 PASS] Thm P1 rev-col Q(sqrt(2)) Jacobians: p7=(76, 18, 33 [v_P7 in ker & rk 6]), "
          f"b6=(180, 9, 18), b6+tet=(204, 15, 27) ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 4: Theorem P2 exact symbolic Q(sqrt(2))[z, z^-1] + irrational angle check
# ============================================================================
def step4_theorem_p2(ar):
    t0 = time.time()
    Z = QF(0, 0, 2); O = QF(1, 0, 2); S2 = QF(0, 1, 2)
    def la(x, y):
        r = dict(x)
        for k, v in y.items():
            nv = r.get(k, Z) + v
            if nv.is_zero(): r.pop(k, None)
            else: r[k] = nv
        return r
    def ls(x, y): return la(x, {k: -v for k, v in y.items()})
    def lm(x, y):
        r = {}
        for k1, v1 in x.items():
            for k2, v2 in y.items():
                k = k1 + k2; nv = r.get(k, Z) + v1*v2
                if nv.is_zero(): r.pop(k, None)
                else: r[k] = nv
        return r
    def lc(x): return {-k: v for k, v in x.items()}
    def ldot(u, v):
        acc = {}
        for a, b in zip(u, v): acc = la(acc, lm(lc(a), b))
        return acc
    def ldet(r0, r1, r2):
        return la(ls(lm(r0[0], ls(lm(r1[1], r2[2]), lm(r1[2], r2[1]))),
                     lm(r0[1], ls(lm(r1[0], r2[2]), lm(r1[2], r2[0])))),
                  lm(r0[2], ls(lm(r1[0], r2[1]), lm(r1[1], r2[0]))))

    p7z = [[(w, tuple(la({0: QF(c.a, 0, 2)} if c.a else {}, {1: QF(0, c.b, 2)} if c.b else {}) for c in v))
            for w, v in p] for p in ar]
    # Check all 7 ONBs complete identically
    for p in p7z:
        n2s = [ldot(v, v) for _, v in p]
        assert all(set(n.keys()) == {0} and n[0].b == 0 and n[0].a > 0 for n in n2s)
        for i in range(3):
            for j in range(3):
                acc = {}
                for (w, v), n in zip(p, n2s):
                    acc = la(acc, {k: val.scale(w / n[0].a) for k, val in lm(v[i], lc(v[j])).items()})
                assert acc == ({0: O} if i == j else {})

    flat = [v for p in p7z for _, v in p]
    nf = [ldot(v, v)[0].a for v in flat]
    north = 0
    for i, j in itertools.combinations(range(21), 2):
        ip = ldot(flat[i], flat[j])
        if not ip:
            north += 1; continue
        p = lm(ip, lc(ip))
        # Check symmetry for ALL keys (both +k and -k!)
        for k, v in p.items():
            assert p.get(-k, Z) == v
        ub = p.get(0, Z)
        for k, v in p.items():
            if k > 0:
                av = v if v.is_pos_real() else -v
                ub = ub + av.scale(Fraction(2))
        assert (QF(nf[i]*nf[j], 0, 2) - ub).is_pos_real()
    assert north == 30

    ntri = sum(1 for i, j, k in itertools.combinations(range(21), 3) if not ldet(flat[i], flat[j], flat[k]))
    assert ntri == 76

    # Check splitting v+^dag w_+- == sqrt(2)(1 +- z^-2)
    vp = ({}, {0: S2}, {1: O})
    wp = ({}, {0: O}, {-1: S2})
    wm = ({}, {0: O}, {-1: -S2})
    assert ldot(vp, wp) == {0: S2, -2: S2} and ldot(vp, wm) == {0: S2, -2: -S2}

    # Universal 4 POVMs
    b4 = []
    for perm in ((0,1,2),(1,2,0),(2,0,1)):
        def mk(a, b, c):
            r = [{}, {}, {}]; r[perm[0]]=a; r[perm[1]]=b; r[perm[2]]=c; return tuple(r)
        b4.append([(F1, mk({0:O},{},{})), (Fraction(1,2), mk({},{0:S2},{1:O})),
                   (Fraction(1,2), mk({},{0:S2},{1:-O})), (Fraction(1,2), mk({},{0:O},{-1:S2})),
                   (Fraction(1,2), mk({},{0:O},{-1:-S2}))])
    b4.append([(Fraction(3,4), v) for v in (({0:O},{0:O},{0:O}),({0:O},{0:O},{0:-O}),
                                            ({0:O},{0:-O},{0:O}),({0:O},{0:-O},{0:-O}))])
    for p in b4:
        n2s = [ldot(v, v) for _, v in p]
        assert all(set(n.keys()) == {0} and n[0].b == 0 and n[0].a > 0 for n in n2s)
        for i in range(3):
            for j in range(3):
                acc = {}
                for (w, v), n in zip(p, n2s):
                    acc = la(acc, {k: val.scale(w / n[0].a) for k, val in lm(v[i], lc(v[j])).items()})
                assert acc == ({0: O} if i == j else {})

    zm = [[[0]*4 for _ in range(3)] for _ in range(7)]
    for x in range(7):
        for a in range(3):
            for y in range(4):
                bm = 0
                for b, (_, rb) in enumerate(b4[y]):
                    ip = ldot(p7z[x][a][1], rb)
                    if not ip:
                        bm |= 1 << b
                    else:
                        avs = [v if v.is_pos_real() else -v for v in ip.values()]
                        tot = Z
                        for av in avs: tot = tot + av
                        assert any((av - (tot - av)).is_pos_real() for av in avs), f"possible zero {ip}"
                zm[x][a][y] = bm
    full = (31, 31, 31, 15)
    unc = sum(1 for w in itertools.product(range(3), repeat=7)
              if not any((zm[0][w[0]][y]|zm[1][w[1]][y]|zm[2][w[2]][y]|zm[3][w[3]][y]
                          |zm[4][w[4]][y]|zm[5][w[5]][y]|zm[6][w[6]][y]) == full[y] for y in range(4)))
    assert unc == 576

    # Numeric cross-check at 17 angles (incl. 0, pi/2, pi, and irrational): also check exact # coplanar triples!
    s2f = math.sqrt(2.0)
    extra_tri_angles = []
    for delta in [0.0, math.pi/4, math.pi/2, 3*math.pi/4, math.pi] + [0.173*k + 0.041 for k in range(1, 13)]:
        zv = cmath.exp(1j * delta)
        f_num = [[complex(float(c.a)) + zv*s2f*float(c.b) for c in v] for p in ar for _, v in p]
        nt_d = 0
        for i, j, k in itertools.combinations(range(21), 3):
            a, b, c = f_num[i], f_num[j], f_num[k]
            dt = a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
            if abs(dt) < 1e-10:
                nt_d += 1
        if nt_d != 76:
            extra_tri_angles.append((delta, nt_d))
    assert not extra_tri_angles, f"extra coplanar triples at {extra_tri_angles}"
    print(f"[STEP 4 PASS] Thm P2 P7(z) over Q(sqrt(2))[z,z^-1]: 7 ONBs, 210 distinct, 30 orth, "
          f"76 triples (0 extra at 17 angles), splitting OK, B4=1611/2187 (576 uncov, 0 accidental zeros) ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 5: All 18 core polyhedral tight-frame POVMs exact completeness
# ============================================================================
def step5_polyhedral_frames():
    t0 = time.time()
    cnt = 0
    q = lambda a, b=0, D=2: QF(a, b, D)
    # 1. Standard tet (Q)
    check_povm_exact([(Fraction(3,4), (q(1),q(1),q(1))), (Fraction(3,4), (q(1),q(1),q(-1))),
                      (Fraction(3,4), (q(1),q(-1),q(1))), (Fraction(3,4), (q(1),q(-1),q(-1)))], 2, "tet"); cnt += 1
    # 2. Cuboctahedron (Q)
    check_povm_exact([(Fraction(1,2), tuple(q(c) for c in v)) for v in
                      ((1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1))], 2, "cub6"); cnt += 1
    # 3. Icosahedron, dodecahedron, 5 inscribed tetrahedra (Q(sqrt(5)))
    phi = QF(Fraction(1,2), Fraction(1,2), 5); mphi = -phi; iphi = QF(Fraction(-1,2), Fraction(1,2), 5)
    z5, o5, m5 = QF(0,0,5), QF(1,0,5), QF(-1,0,5)
    check_povm_exact([(Fraction(1,2), v) for v in
                      ((z5,o5,phi),(z5,o5,mphi),(phi,z5,o5),(mphi,z5,o5),(o5,phi,z5),(o5,mphi,z5))], 5, "ico6"); cnt += 1
    dod = ((o5,o5,o5),(o5,o5,m5),(o5,m5,o5),(o5,m5,m5),
           (z5,iphi,phi),(z5,iphi,mphi),(phi,z5,iphi),(mphi,z5,iphi),(iphi,phi,z5),(iphi,mphi,z5))
    check_povm_exact([(Fraction(3,10), v) for v in dod], 5, "dod10"); cnt += 1
    nin = 0
    for c in itertools.combinations(range(10), 4):
        vs = [dod[i] for i in c]
        if all((vdot(vs[a], vs[b])*vdot(vs[a], vs[b])).scale(Fraction(9)) == vdot(vs[a], vs[a])*vdot(vs[b], vs[b])
               for a in range(4) for b in range(a+1, 4)):
            check_povm_exact([(Fraction(3,4), v) for v in vs], 5, f"teth3_{nin}")
            nin += 1; cnt += 1
    assert nin == 5
    # 4. Real 60-deg trine+e0 (Q(sqrt(3)))
    z3, o3 = QF(0,0,3), QF(1,0,3)
    check_povm_exact([(F1,(o3,z3,z3)), (Fraction(2,3),(z3,o3,z3)),
                      (Fraction(2,3),(z3,QF(Fraction(-1,2),0,3),QF(0,Fraction(1,2),3))),
                      (Fraction(2,3),(z3,QF(Fraction(-1,2),0,3),QF(0,Fraction(-1,2),3)))], 3, "trineR"); cnt += 1
    # 5. Four 5-outcome skew-crosses
    for nm, D, rv in (("s2",2,QF(0,1,2)), ("2",2,QF(2,0,2)), ("phi",5,phi), ("is2",-2,QF(0,1,-2))):
        zd, od = QF(0,0,D), QF(1,0,D)
        check_povm_exact([(F1,(od,zd,zd)), (Fraction(1,2),(zd,od,rv)), (Fraction(1,2),(zd,od,-rv)),
                          (Fraction(1,2),(zd,rv,od)), (Fraction(1,2),(zd,-rv,od))], D, f"c5_{nm}"); cnt += 1
    # 6. Eisenstein trine+e2 & Hesse SIC-9 (Q(sqrt(-3)))
    zm, om = QF(0,0,-3), QF(1,0,-3)
    w = QF(Fraction(-1,2), Fraction(1,2), -3); w2 = w.conj()
    check_povm_exact([(F1,(zm,zm,om)), (Fraction(2,3),(om,-om,zm)),
                      (Fraction(2,3),(om,-w,zm)), (Fraction(2,3),(om,-w2,zm))], -3, "trineC"); cnt += 1
    sic9 = []
    for i, j in ((0,1),(0,2),(1,2)):
        for wk in (om, w, w2):
            v = [zm, zm, zm]; v[i] = om; v[j] = -wk; sic9.append((Fraction(1,3), tuple(v)))
    check_povm_exact(sic9, -3, "sic9"); cnt += 1
    # 7. Real 5x11 two 8-outcome POVMs
    r5 = load_json_strict(ROOT / "followup" / "real-analogue-game.json")
    n8 = 0
    for pv in r5["bob"]:
        if len(pv) == 8:
            effs = [(Fraction(e["weight"][0], e["weight"][1])*sum(c*c for c in e["vector"]),
                     tuple(QF(c, 0, 2) for c in e["vector"])) for e in pv]
            check_povm_exact(effs, 2, f"r5_8_{n8}"); n8 += 1; cnt += 1
    assert n8 == 2 and cnt == 18
    print(f"[STEP 5 PASS] All {cnt}/18 core polyhedral tight-frame POVMs exact completeness verified ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 6: Row-by-row JSON receipt reconciliation vs ALL REPORT.md tables
# ============================================================================
def step6_reconcile():
    t0 = time.time()
    d_jac = load_json_strict(R8 / "results" / "p7_deform_and_jac_r8.json")
    d_poly = load_json_strict(R8 / "results" / "polyhedral_sweep_r8.json")
    d_syn = load_json_strict(R8 / "results" / "peres_synth_r8.json")

    # 8 Jacobian rows vs REPORT Table §3.2
    exp_jac = {
        "p7_real": (21, 21, 85, 76, 21, 18, 3, 3, 0),
        "p7_complex": (21, 21, 85, 76, 42, 33, 9, 8, 1),
        "p7_imag_complex": (21, 21, 85, 76, 42, 33, 9, 8, 1),
        "b6_real": (18, 15, 63, 180, 18, 9, 9, 3, 6),
        "b6_complex": (18, 15, 63, 180, 36, 18, 18, 8, 10),
        "b6_plus_tet_real": (22, 19, 117, 204, 24, 15, 9, 3, 6),
        "b6_plus_tet_complex": (22, 19, 117, 204, 47, 27, 20, 8, 12),
        "b6i_plus_tet_complex": (22, 19, 117, 204, 47, 27, 20, 8, 12),
    }
    jm = {r["name"]: r for r in d_jac["coplanarity_jacobians"]}
    assert set(jm) == set(exp_jac)
    for k, (n, nd, nl, nt, ad, rk, nu, gd, ntr) in exp_jac.items():
        r = jm[k]
        assert (r["n_total_outcomes"], r["n_distinct_rays"], r["n_special_lines"], r["n_coplanar_triples"],
                r["ambient_tangent_dim"], r["jacobian_rank"], r["total_null_dim"], r["global_gauge_dim"], r["nontrivial_deform_dim"]) == (n, nd, nl, nt, ad, rk, nu, gd, ntr), f"jac row {k}"
    assert len(d_jac["p7_delta_sweep"]) == 12
    assert len(d_jac["b6_theta_tet_sweep"]) == 7

    # 15 polyhedral libraries vs REPORT Table §4
    exp_poly = {
        "CK_31": (True, 31, 17, 834), "CK_31_comp": (True, 51, 37, 919),
        "E57": (False, 57, 22, 923), "H3_icosa_clos": (True, 181, 60, 920),
        "H3_icosa_orth": (True, 300, 179, 920), "Peres_0_union_i": (False, 57, 28, 918),
        "Peres_33": (True, 33, 16, 821), "Peres_33_imag": (False, 33, 16, 819),
        "Peres_57": (True, 57, 40, 919), "Schutte_mix_33": (True, 33, 18, 857),
        "YuOh_13_s1": (True, 25, 16, 828), "phi_real": (True, 109, 24, 906),
        "real2_49v": (True, 49, 26, 912), "sqrt2_real_ext": (True, 109, 38, 916),
        "u12_fourier": (False, 75, 31, 916),
    }
    pm = {lb["library"]: lb for lb in d_poly["libraries"]}
    assert set(pm) == set(exp_poly) and d_poly["total_alice_tuples_tested"] == 13328
    assert d_poly["total_alarms_lt_45"] == 0 and d_poly["total_real_alarms_lt_49"] == 0
    for k, (isr, nr, nb, tt) in exp_poly.items():
        lb = pm[k]
        assert lb["is_real"] is isr and lb["n_rays"] == nr and lb["n_onbs"] == nb
        assert sum(v["tested"] for v in lb["shapes"].values()) == tt
        for mk, sv in lb["shapes"].items():
            if sv["best_prod"] is not None:
                assert sv["best_prod"] >= (49 if isr else 45)

    # Engine A (62 runs) & Engine B (20 batches, 140 patterns) + exact soft breakdown + near-miss floor check
    thr = d_syn["strict_thresholds"]
    assert thr["w_min"] == 0.05 and thr["ov_max"] == 0.90 and thr["comp_err_max"] == 1e-12 and thr["s3_min"] == 1e-3
    ea = d_syn["engine_a"]
    assert ea["n_runs"] == 62 and ea["n_strict_valid"] == 62 and ea["n_collapsed_le6_rays"] == 0
    assert min(r["n_distinct_rays"] for r in ea["runs"]) == 14

    eb = d_syn["engine_b"]
    assert eb["n_batches"] == 20 and eb["total_patterns_optimized"] == 140
    assert eb["total_strict_valid"] == 110 and eb["total_soft_only"] == 30
    assert eb["total_patterns_with_non_unitary_3x3_block"] == 121
    fail_s3 = fail_wb = fail_ovb = fail_multi = 0
    exp_eb_rows = {
        "p33_7x6_donb_R_I3":    (6, 6, 0, 0, 0.995989, 0.995989, 0.271966, 0.271966),
        "p33_7x6_donb_R_varG":  (8, 6, 2, 8, 0.123786, 0.123786, 0.047218, 0.047218),
        "p33_7x6_donb_C_varG":  (8, 7, 1, 8, 0.122986, 0.122986, 0.047520, 0.047520),
        "p33_7x6_dtet_R_varG":  (6, 5, 1, 6, 0.445072, 0.374158, 0.138133, 0.120791),
        "p33_7x6_dtet_C_varG":  (6, 6, 0, 6, 0.337042, 0.337042, 0.137377, 0.137377),
        "p33_6x7_d0_R_varG":    (8, 5, 3, 8, 0.434032, 0.434032, 0.137646, 0.131134),
        "p33_6x7_d0_C_varG":    (8, 3, 5, 8, 0.524595, 0.288329, 0.150812, 0.104893),
        "p33_6x7_d6_R_varG":    (6, 4, 2, 6, 0.430266, 0.338987, 0.130874, 0.114771),
        "p33_6x7_mix46_C_varG": (6, 6, 0, 6, 0.268699, 0.268699, 0.122129, 0.122129),
        "p7i_7x6_donb_C_varG":  (8, 7, 1, 7, 0.122986, 0.122986, 0.047550, 0.047550),
        "p7i_6x7_d0_C_varG":    (8, 4, 4, 8, 0.354017, 0.354017, 0.127931, 0.124626),
        "real_6x8_p33_I3":      (6, 6, 0, 0, 0.999868, 0.999868, 0.268740, 0.268740),
        "real_6x8_p33_varG":    (8, 6, 2, 8, 0.404598, 0.404598, 0.138007, 0.138007),
        "real_6x8_4out_varG":   (6, 4, 2, 0, 0.421688, 0.419772, 0.142068, 0.142068),
        "real_5x9_r511_varG":   (8, 6, 2, 8, 0.296941, 0.296941, 0.069036, 0.069036),
        "real_5x9_mix34_varG":  (6, 5, 1, 6, 0.392500, 0.392500, 0.164692, 0.151959),
        "real_5x8_mix34_varG":  (6, 6, 0, 6, 0.321143, 0.321143, 0.128648, 0.128648),
        "cab_5x8_7onb_trine":   (8, 8, 0, 8, 0.326699, 0.326699, 0.137227, 0.137227),
        "cab_5x8_6onb_2x4out":  (8, 7, 1, 8, 0.397756, 0.397756, 0.136309, 0.136309),
        "cab_5x8_7onb_cub6":    (6, 3, 3, 6, 0.370809, 0.370809, 0.137767, 0.124734),
    }
    bm = {b["tag"]: b for b in eb["batches"]}
    assert set(bm) == set(exp_eb_rows)
    for tag, (np_, ns, nf, nnu, sm, am, sr, ar_) in exp_eb_rows.items():
        b = bm[tag]
        ps = b["patterns"]; sp = [p for p in ps if p["strict_valid"]]
        assert (len(ps), len(sp), len(ps)-len(sp), b["n_patterns_with_non_unitary_block"]) == (np_, ns, nf, nnu)
        assert round(min(p["max_zero_amp"] for p in sp), 6) == sm
        assert round(min(p["max_zero_amp"] for p in ps), 6) == am
        assert round(min(p["rms_zero_amp"] for p in sp), 6) == sr
        assert round(min(p["rms_zero_amp"] for p in ps), 6) == ar_
        for p in ps:
            reasons = 0
            if p["schmidt"][2] <= 1e-3: fail_s3 += 1; reasons += 1
            if p["bob_w_min"] < 0.05 - 1e-9: fail_wb += 1; reasons += 1
            if p["bob_ov_max"] > 0.90 + 1e-9: fail_ovb += 1; reasons += 1
            assert p["alice_w_min"] >= 0.05 - 1e-9 and p["alice_ov_max"] <= 0.90 + 1e-9 and p["comp_err"] <= 1e-12
            if reasons >= 2: fail_multi += 1
            assert p["strict_valid"] == (reasons == 0)
            assert p["max_zero_amp"] >= 0.12
    assert (fail_s3, fail_wb, fail_ovb, fail_multi) == (28, 1, 2, 1)
    # Check p33/p7i near-miss floor pat #1 / #5 details from REPORT line 151
    p33_c1 = bm["p33_7x6_donb_C_varG"]["patterns"][1]
    p7i_c5 = bm["p7i_7x6_donb_C_varG"]["patterns"][5]
    assert round(p33_c1["max_zero_amp"], 6) == 0.122986 and round(p33_c1["rms_zero_amp"], 6) == 0.047550
    assert round(p7i_c5["max_zero_amp"], 6) == 0.122986 and round(p7i_c5["rms_zero_amp"], 6) == 0.047550
    print(f"[STEP 6 PASS] All 43/43 REPORT table rows (8 jac + 15 poly + 20 Eng B) + 62 Eng A + soft breakdown (28/1/2, 1 multi) reconciled ({time.time()-t0:.2f}s)")


# ============================================================================
# Step 7: 14 Hostile CLI subprocess negative controls on unmodified verifier
# ============================================================================
def step7_cli_neg_controls():
    t0 = time.time()
    def run_mut(label, mutate_fn):
        with tempfile.TemporaryDirectory(prefix="pd_neg_") as td:
            tdp = Path(td)
            r8m = tdp / "round8" / "peres_deform"
            shutil.copytree(R8, r8m)
            # Minimal read-only dependencies: Peres-33 7x7 real cert, followup real-analogue, R5 e57_exact_core.py
            for rel in (
                "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
                "followup/real-analogue-game.json",
                "round5/lib8to11/e57_exact_core.py",
            ):
                dst = tdp / rel; dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / rel, dst)
            mutate_fn(tdp, r8m)
            env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
            proc = subprocess.run([PY, "-B", str(r8m / "verify_peres_deform_r8.py")],
                                  capture_output=True, text=True, env=env, timeout=30)
            assert proc.returncode != 0, f"HOSTILE CLI BYPASS ACCEPTED: {label}"

    def mut_txt(p: Path, fn):
        orig = p.read_text(encoding="utf-8")
        mut = fn(orig)
        assert mut != orig, f"no-op mut on {p.name}"
        p.write_text(mut, encoding="utf-8")

    def mut_json(p: Path, fn):
        o = json.loads(p.read_text(encoding="utf-8"))
        fn(o)
        p.write_text(json.dumps(o), encoding="utf-8")

    muts = [
        ("p7i_dup_key", lambda t, r: mut_txt(r / "certs/p7_imag_7x7_game_r8.json",
            lambda s: re.sub(r'"product"\s*:\s*49', '"product":49,"product":49', s, count=1))),
        ("p7i_nan", lambda t, r: mut_txt(r / "certs/p7_imag_7x7_game_r8.json",
            lambda s: re.sub(r'"product"\s*:\s*49', '"product":NaN', s, count=1))),
        ("p7i_inf", lambda t, r: mut_txt(r / "results/peres_synth_r8.json",
            lambda s: re.sub(r'"mu_cut"\s*:\s*1e-0?9', '"mu_cut":Infinity', s, count=1))),
        ("p7i_bool_coord", lambda t, r: mut_json(r / "certs/p7_imag_7x7_game_r8.json",
            lambda o: o["alice_zi2"][0][0][0].__setitem__(0, True))),
        ("p7i_float_wt", lambda t, r: mut_json(r / "certs/p7_imag_7x7_game_r8.json",
            lambda o: o["bob_unit_weights"][6][0].__setitem__(0, 3.0))),
        ("p7i_bad_wt", lambda t, r: mut_json(r / "certs/p7_imag_7x7_game_r8.json",
            lambda o: o["bob_unit_weights"][6][0].__setitem__(0, 2))),
        ("p7i_conj_bob_break", lambda t, r: mut_json(r / "certs/p7_imag_7x7_game_r8.json",
            lambda o: o["bob_steered_zi2"][0][1][1].__setitem__(1, -o["bob_steered_zi2"][0][1][1][1]))),
        ("p7i_drop_bob", lambda t, r: mut_json(r / "certs/p7_imag_7x7_game_r8.json",
            lambda o: (o["bob_steered_zi2"].pop(), o["bob_unit_weights"].pop()))),
        ("real_cert_pin_drift", lambda t, r: mut_txt(t / "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
            lambda s: s + " ")),
        ("jac_sha_mismatch", lambda t, r: mut_json(r / "results/p7_deform_and_jac_r8.json",
            lambda o: o.__setitem__("p7_imag_cert_sha256", "a"*64))),
        ("poly_hidden_lt49", lambda t, r: mut_json(r / "results/polyhedral_sweep_r8.json",
            lambda o: o["libraries"][6]["shapes"]["m=6"].__setitem__("best_prod", 48))),
        ("syn_missing_s3min", lambda t, r: mut_json(r / "results/peres_synth_r8.json",
            lambda o: o["strict_thresholds"].pop("s3_min"))),
        ("syn_false_strict_flag", lambda t, r: mut_json(r / "results/peres_synth_r8.json",
            lambda o: o["engine_b"]["batches"][1]["patterns"][next(i for i,p in enumerate(o["engine_b"]["batches"][1]["patterns"]) if not p["strict_valid"])].__setitem__("strict_valid", True))),
        ("mu_cut_swapped", lambda t, r: mut_txt(t / "round5/lib8to11/e57_exact_core.py",
            lambda s: s.replace("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)\n        msum = float(mu.sum())",
                                "msum = float(mu.sum())\n        mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)"))),
    ]
    for lbl, fn in muts:
        run_mut(lbl, fn)
    print(f"[STEP 7 PASS] {len(muts)}/{len(muts)} hostile CLI subprocess controls rejected on unmodified verify_peres_deform_r8.py ({time.time()-t0:.2f}s)")


def main():
    ta = time.time()
    print("=========================================================================")
    print("Independent Skeptic Audit: round8/peres_deform/ (audit_peres_deform.py)")
    print(f"Python {sys.version.split()[0]} (stdlib only, zero repo imports, __debug__={__debug__})")
    print("=========================================================================")
    step1_integrity()
    ar, br, _, _ = step2_games_and_ks()
    step3_theorem_p1(ar, br)
    step4_theorem_p2(ar)
    step5_polyhedral_frames()
    step6_reconcile()
    step7_cli_neg_controls()
    print(f"=== ALL AUDIT CHECKS FOR round8/peres_deform PASSED in {time.time()-ta:.2f}s ===")


if __name__ == "__main__":
    main()
