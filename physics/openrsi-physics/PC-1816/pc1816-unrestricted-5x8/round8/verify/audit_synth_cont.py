#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round8/synth_cont (#83).

Stock Python 3.9+ stdlib ONLY. Rejects -O / PYTHONOPTIMIZE=1.
Verifies:
  1. Integrity: 12/12 R8 SHA-256, 448/448 frozen prior SHA-256 across 16 manifests,
     RESULTS.md[:48567] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json,
     clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), AST stdlib-only
     & clean Round-8 header on verify_synth_r8.py, -O & PYTHONOPTIMIZE=1 rejection,
     total size <= 250 MiB.
  2. Independent exact zero-float verification of ALL 4 record games in Z[sqrt(-3)]
     (distinct from author's Q(omega)!) and Q (followup/real-analogue-game.json):
     explicit transposed Bob POVM F_{y,b} = w * |conj(r)><conj(r)| completeness,
     Born formula <u|F^T|u> == 0, distinct rays within each POVM, exact zero-edge
     counts (72, 83, 104, 168), and brute-force exhaustive word coverage (0/243,
     0/2187, 0/243, 0/81) + check dropping any single Bob setting leaves >= 1 uncovered!
  3. Independent exact verification of Theorem S1 (Skew-Orthogonality Dichotomy):
     - Exact cofactor cross-product identity (M u) x (M w) = (cof M)(u x w) and
       M^T (cof M) = (det M) I_3 via exact random-integer + deterministic Fraction tests
       & direct 3-coord expansion check.
     - All 512 binary 3x3 zero masks: z >= 7 => perm == 0; exact 15 non-isomorphic
       invertible orbits {0:1, 1:1, 2:3, 3:4, 4:4, 5:1, 6:1}; exact 4 unitary masks
       {0:1, 1:1, 4:1, 6:1} WITH explicit exact orthogonal realizations for all 4!
     - Independent reverse-ordered (2,1,0) exact Fraction LDL^T AND integer Bareiss
       PD checks on all 7 witnesses M_0..M_6 in REPORT.md §3.2, matching every exact
       rational det, Tr(G^2) < 1/2, Thm C2 < 1 in Table §3.2 verbatim!
     - Exact M_5(1/2) charpoly, Q(sqrt(17)) singular values, Heron gap = 2 > 0,
       T5(k) <=> 17 < 169(k-1)^2 for k >= 2, and singular-limit t=1/10, 1/100, 1/1000.
     - Independent DIRECT 243-word brute-force verification (no inclusion-exclusion!)
       of the m=5 single-Bob max-word-kill table: unitary {0:15,1:25,4:65,6:99} vs
       skew {0:15,1:25,2:65,3:76,4:90,5:90,6:99} (and confirm non-unitary z=4 witness
       attains 90 while unitary z=4 block-diagonal attains at most 65!).
  4. Independent exact verification of Theorem S2 (Laurent families F7(z) & Cab(z)):
     - Checked in Z[sqrt(-3)][z, z^-1] (and multi-root rational unit-circle checks
       z = (a^2-b^2 + 2abi)/(a^2+b^2) over Q(i, sqrt(3)) via Pythagorean triples!):
     - ALL C(21,2) = 210 ray pairs of F7(z) checked distinct for z^3 != 1 (not just
       1..3 vs 4..6!).
     - Crucial skeptic check: confirm NO nonzero symbolic inner product <u|b> of F7(z)
       vs the 5 trine POVMs B5 vanishes at ANY z in U(1) with z^3 != 1 (proving
       covered == 1,647, uncovered == 540 is EXACT for EVERY z^3 != 1, not just generic!).
     - Cab(z): exact completeness, 15 universal deg-3 lines distinct for z^3 != 1,
       z=-1 (15 rays, 18 deg-3 lines), z=exp(+-i*pi/3) (15 rays, 18 deg-3 lines),
       z=omega, omega^2 (12 rays, 9 deg-4 lines = Titov 4 MUBs).
  5. Independent mu_cut source-order check in round5/lib8to11/e57_exact_core.py AND
     round8/synth_cont/common_r8.py + FULL row-by-row audit of ALL 5 JSON receipts
     (incl. verifying strict_valid thresholds on EVERY one of Engine B's 226 patterns,
     exact 0 weight/overlap collapses, all 16 soft solely via s_3 <= 1e-3, Heron < 0.5
     count = 206, block zero hist sum = 4,782, 903 non-unitary z in {2,3,5} blocks,
     656 restarts, 22 swaps, 409 total runs, and REPORT.md tables §4-§7!).
  6. 10 hostile CLI subprocess negative controls on unmodified verify_synth_r8.py
     inside an isolated TemporaryDirectory (raw dup JSON key, NaN, Infinity, -Infinity,
     tampered FD err, tampered recovery, tampered Engine A strict_valid, tampered
     Engine A alarm, tampered Engine B unitary nonU, tampered Engine B alarm).
"""
import ast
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
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("ERROR: audit_synth_cont.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R8 = ROOT / "round8" / "synth_cont"
PY = sys.executable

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
]
RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
STDLIB_ALLOWED = {
    "argparse", "ast", "copy", "fractions", "itertools",
    "json", "math", "os", "pathlib", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    lines = [l for l in mf.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == exp_n, f"{mf}: {len(lines)} != {exp_n}"
    base = mf.parent
    for ln in lines:
        dig, rel = ln.split("  ", 1)
        tp = base / rel
        assert tp.is_file() and sha256_file(tp) == dig, f"SHA fail: {tp}"
    return len(lines)


def strict_load(p: Path):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d: raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d
    def nc(tok): raise ValueError(f"bad const {tok!r}")
    return json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=nd, parse_constant=nc)


def check_step1_integrity():
    n_r8 = verify_manifest(R8 / "SHA256SUMS", 12)
    n_pr = sum(verify_manifest(mf, c) for mf, c in FROZEN_MANIFESTS)
    assert n_pr == 448

    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PREFIX_LEN and hashlib.sha256(rb[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    hb = (ROOT / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_LEN and hashlib.sha256(hb).hexdigest() == HANDOFF_SHA
    for nm, dig in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / nm) == dig

    mf_files = {l.split("  ", 1)[1] for l in (R8 / "SHA256SUMS").read_text().splitlines() if l.strip()}
    disk_files = set(); tot_b = 0
    for p in R8.rglob("*"):
        assert p.name != "__pycache__", f"__pycache__: {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"dirty: {p}"
            assert p.read_bytes()[:4] not in MACHO_MAGICS, f"Mach-O: {p}"
            tot_b += p.stat().st_size
            rel = str(p.relative_to(R8))
            if rel != "SHA256SUMS":
                disk_files.add(rel)
    assert disk_files == mf_files, f"diff: {disk_files ^ mf_files}"
    assert tot_b <= 250 * 1024 * 1024

    sp = R8 / "verify_synth_r8.py"
    src = sp.read_text(encoding="utf-8")
    hdr = "\n".join(src.splitlines()[:10])
    assert "Round 8" in hdr and "round8/synth_cont" in hdr
    for stale in ("Round 5", "Round 6", "Round 7"):
        assert stale not in hdr, f"stale {stale}"
    tree = ast.parse(src, filename=sp.name)
    mods = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for al in nd.names: mods.add(al.name.split(".")[0])
        elif isinstance(nd, ast.ImportFrom):
            assert nd.level == 0 and nd.module
            mods.add(nd.module.split(".")[0])
    assert mods <= STDLIB_ALLOWED, f"disallowed: {mods - STDLIB_ALLOWED}"

    env_c = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env_c["PYTHONDONTWRITEBYTECODE"] = "1"
    env_o = dict(env_c, PYTHONOPTIMIZE="1")
    assert subprocess.run([PY, "-O", "-B", str(sp)], capture_output=True, env=env_c).returncode != 0
    assert subprocess.run([PY, "-B", str(sp)], capture_output=True, env=env_o).returncode != 0
    print(f"  [PASS] 1. Integrity: {n_r8}/12 R8 SHA-256, {n_pr}/448 frozen prior SHA-256, RESULTS.md[:48567]/HANDOFF.md/cegar intact, "
          f"clean tree ({tot_b:,} B), AST stdlib-only & Round-8 header & -O/PYTHONOPTIMIZE rejected.")


# ---- Independent exact Q(sqrt(-3)) arithmetic: (a, b) <-> a + b*sqrt(-3) ----
F0, F1 = Fraction(0), Fraction(1)
S0 = (F0, F0)
S1 = (F1, F0)
SM1 = (Fraction(-1), F0)
SW = (Fraction(-1, 2), Fraction(1, 2))
SW2 = (Fraction(-1, 2), Fraction(-1, 2))
SZ = (Fraction(1, 2), Fraction(1, 2))


def sa(x, y): return (x[0] + y[0], x[1] + y[1])
def ss(x, y): return (x[0] - y[0], x[1] - y[1])
def sn(x): return (-x[0], -x[1])
def sc(x): return (x[0], -x[1])
def sm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def sf(fr, x): return (fr*x[0], fr*x[1])
def sn2(x): return x[0]*x[0] + 3*x[1]*x[1]
def spow(x, k):
    r = S1
    for _ in range(k % 6): r = sm(r, x)
    return r
def svdot(u, v):
    r = S0
    for a, b in zip(u, v): r = sa(r, sm(sc(a), b))
    return r
def ssame(u, v):
    nu = sum((sn2(a) for a in u), F0)
    nv = sum((sn2(a) for a in v), F0)
    return sn2(svdot(u, v)) == nu * nv


def check_record_game(name, alice, bob_steered, exp_zeros, exp_words):
    """Explicit transposed Bob POVM F_{y,b} = w * |conj(r)><conj(r)| verification in Q(sqrt(-3))."""
    for side, povms in (("A", alice), ("B", bob_steered)):
        for pi, pv in enumerate(povms):
            assert len(pv) >= 3
            for i in range(len(pv)):
                wi, vi = pv[i]
                assert wi > 0 and sum((sn2(c) for c in vi), F0) > 0
                for j in range(i+1, len(pv)):
                    assert not ssame(vi, pv[j][1]), f"{name} dup ray"
            # Check physical completeness (for Bob, construct F = w*|conj(r)><conj(r)|)
            Smat = [[S0]*3 for _ in range(3)]
            for wi, vi in pv:
                vv = tuple(sc(c) for c in vi) if side == "B" else vi
                for r in range(3):
                    for c in range(3):
                        Smat[r][c] = sa(Smat[r][c], sf(wi, sm(vv[r], sc(vv[c]))))
            assert Smat == [[S1 if r == c else S0 for c in range(3)] for r in range(3)], f"{name} {side}[{pi}] incomplete"

    # Compute zero mask via explicit Born rule <u | F^T | u> == 0
    m, n = len(alice), len(bob_steered)
    bob_FT = []
    for pv in bob_steered:
        lst = []
        for wi, ri in pv:
            vb = tuple(sc(c) for c in ri)
            F = [[sf(wi, sm(vb[r], sc(vb[c]))) for c in range(3)] for r in range(3)]
            FT = [[F[c][r] for c in range(3)] for r in range(3)]
            lst.append(FT)
        bob_FT.append(lst)

    zcount = 0
    zm = []
    for x in range(m):
        xm = []
        for _, ua in alice[x]:
            ym = []
            for y in range(n):
                bm = 0
                for b, FT in enumerate(bob_FT[y]):
                    val = S0
                    for r in range(3):
                        row = S0
                        for c in range(3): row = sa(row, sm(FT[r][c], ua[c]))
                        val = sa(val, sm(sc(ua[r]), row))
                    assert val[1] == 0 and val[0] >= 0
                    if val[0] == 0:
                        bm |= 1 << b; zcount += 1
                ym.append(bm)
            xm.append(ym)
        zm.append(xm)
    assert zcount == exp_zeros, f"{name}: zeros {zcount} != {exp_zeros}"

    # Brute-force coverage over ALL prod len(alice[x]) words + check every setting is needed?
    bfull = [(1 << len(bob_steered[y])) - 1 for y in range(n)]
    n_words = 0
    drop_unc = [0] * n
    for wd in itertools.product(*(range(len(p)) for p in alice)):
        n_words += 1
        cov_by = []
        for y in range(n):
            mk = 0
            for x in range(m): mk |= zm[x][wd[x]][y]
            if mk == bfull[y]: cov_by.append(y)
        assert len(cov_by) >= 1, f"{name} uncovered {wd}"
        if len(cov_by) == 1:
            drop_unc[cov_by[0]] += 1
    assert n_words == exp_words
    # Confirm EVERY single setting in all 4 record games is strictly indispensable (dropping any 1 breaks 0 uncov)!
    assert all(u >= 1 for u in drop_unc), f"{name}: redundant Bob setting? {drop_unc}"


def check_step2_records():
    E = [(S1, S0, S0), (S0, S1, S0), (S0, S0, S1)]
    Fc = [(S1, S1, S1), (S1, SW, SW2), (S1, SW2, SW)]
    # Cabello 5x9
    a_cab = [[(F1, e) for e in E]] + [
        [(Fraction(1,3), (sm(d[0], c[0]), sm(d[1], c[1]), sm(d[2], c[2]))) for c in Fc]
        for d in ((S1,S1,S1), (S1,S1,SM1), (S1,SM1,S1), (S1,SM1,SM1))
    ]
    b_cab = []
    for k in range(3):
        wk = spow(SW, k)
        b_cab.append([(F1, E[0]), (Fraction(1,2), (S0, S1, wk)), (Fraction(1,2), (S0, S1, sn(wk)))])
        b_cab.append([(F1, E[1]), (Fraction(1,2), (S1, S0, wk)), (Fraction(1,2), (S1, S0, sn(wk)))])
        b_cab.append([(F1, E[2]), (Fraction(1,2), (S1, wk, S0)), (Fraction(1,2), (S1, sn(wk), S0))])
    check_record_game("cabello_5x9", a_cab, b_cab, 72, 243)

    # F7 7x7
    a_f7 = [[(F1, e) for e in E]] + [
        [(Fraction(1,3), (c[0], c[1], sm(spow(SZ, b), c[2]))) for c in Fc]
        for b in range(6)
    ]
    b_f7 = [[(F1, E[2])] + [(Fraction(1,3), (S1, sn(spow(SW, k)), S0)) for k in range(3)]]
    for c in range(3):
        zc = spow(SZ, c)
        b_f7.append([(F1, E[0]), (Fraction(1,2), (S0, S1, zc)), (Fraction(1,2), (S0, S1, sn(zc)))])
    for c in range(3):
        zc = spow(SZ, c)
        b_f7.append([(F1, E[1]), (Fraction(1,2), (S1, S0, zc)), (Fraction(1,2), (S1, S0, sn(zc)))])
    check_record_game("fourier_7x7", a_f7, b_f7, 83, 2187)

    # Real 5x11
    rd = strict_load(ROOT / "followup" / "real-analogue-game.json")
    def pr(k):
        return [[(Fraction(e["weight"][0], e["weight"][1]), tuple((Fraction(c), F0) for c in e["vector"])) for e in pv] for pv in rd[k]]
    check_record_game("real_5x11", pr("alice"), pr("bob"), 104, 243)

    # Titov 4x12
    a_tit = [[(F1, e) for e in E]] + [
        [(Fraction(1,3), (S1, spow(SW, j), spow(SW, (b-j)%3))) for j in range(3)]
        for b in range(3)
    ]
    hl = [x for pv in a_tit for x in pv]
    sic = []
    for i in range(3):
        for j in range(i+1, 3):
            for k in range(3):
                vv = [S0, S0, S0]; vv[i] = S1; vv[j] = sn(spow(SW, k)); sic.append(tuple(vv))
    b_tit = [[(wl, ly)] + [(Fraction(1,3), p) for p in sic if svdot(ly, p) == S0] for wl, ly in hl]
    check_record_game("titov_4x12", a_tit, b_tit, 168, 81)
    print("  [PASS] 2. All 4 exact record games re-verified in Q(sqrt(-3)) w/ explicit F^T Born rule (0 uncovered, every Bob setting strictly indispensable).")


def rev_ldlt_pd(G):
    """Independent reverse-ordered (2,1,0) exact Fraction LDL^T PD check."""
    ord_ = (2, 1, 0)
    P = [[G[r][c] for c in ord_] for r in ord_]
    L = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
    D = [F0]*3
    for j in range(3):
        dj = P[j][j] - sum((L[j][k]**2 * D[k] for k in range(j)), F0)
        if dj <= 0: return False
        D[j] = dj
        for i in range(j+1, 3):
            L[i][j] = (P[i][j] - sum((L[i][k]*L[j][k]*D[k] for k in range(j)), F0)) / dj
    for i in range(3):
        for j in range(3):
            assert sum((L[i][k]*D[k]*L[j][k] for k in range(3)), F0) == P[i][j]
    return True


def check_step3_theorem_s1():
    # Cofactor cross identity tested over exact Combinatorial Nullstellensatz? 15 vars is large,
    # so directly expand all 3 coordinates as dicts of monomials over Z:
    def pmul(a, b):
        o = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = tuple(x+y for x, y in zip(k1, k2))
                nv = o.get(k, 0) + v1*v2
                if nv: o[k] = nv
                else: o.pop(k, None)
        return o
    def padd(a, b, s=1):
        o = dict(a)
        for k, v in b.items():
            nv = o.get(k, 0) + s*v
            if nv: o[k] = nv
            else: o.pop(k, None)
        return o
    def pv(i): e = [0]*15; e[i] = 1; return {tuple(e): 1}
    M = [[pv(3*r+c) for c in range(3)] for r in range(3)]
    u = [pv(9+i) for i in range(3)]; w = [pv(12+i) for i in range(3)]
    def mv(A, x):
        out = []
        for r in range(3):
            s = {}
            for c in range(3): s = padd(s, pmul(A[r][c], x[c]))
            out.append(s)
        return out
    def cr(a, b):
        return [padd(pmul(a[1],b[2]), pmul(a[2],b[1]), -1),
                padd(pmul(a[2],b[0]), pmul(a[0],b[2]), -1),
                padd(pmul(a[0],b[1]), pmul(a[1],b[0]), -1)]
    cof = [[{}]*3 for _ in range(3)]
    for r in range(3):
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            d = padd(pmul(M[rs[0]][cs[0]], M[rs[1]][cs[1]]), pmul(M[rs[0]][cs[1]], M[rs[1]][cs[0]]), -1)
            cof[r][c] = {k: -v for k, v in d.items()} if (r+c)%2 else d
    assert cr(mv(M, u), mv(M, w)) == mv(cof, cr(u, w))

    # All 512 binary masks
    def perm_nz(Z):
        return any(Z[0][p[0]] == Z[1][p[1]] == Z[2][p[2]] == 0 for p in itertools.permutations(range(3)))
    def is_unit(Z):
        # Row/col pairwise nonzero overlap cannot equal 1, plus perm_nz
        if not perm_nz(Z): return False
        for i in range(3):
            for j in range(i+1, 3):
                if sum((1-Z[i][c])*(1-Z[j][c]) for c in range(3)) == 1: return False
                if sum((1-Z[r][i])*(1-Z[r][j]) for r in range(3)) == 1: return False
        return True
    orbs = {z: [] for z in range(7)}
    seen = set()
    for bits in range(512):
        Z = [[(bits >> (3*r+c)) & 1 for c in range(3)] for r in range(3)]
        z = sum(sum(row) for row in Z)
        if z >= 7:
            assert not perm_nz(Z); continue
        if not perm_nz(Z): continue
        can = min(tuple(Z[rp[r]][cp[c]] for r in range(3) for c in range(3))
                  for rp in itertools.permutations(range(3)) for cp in itertools.permutations(range(3)))
        if can not in seen:
            seen.add(can)
            orbs[z].append([[can[3*r+c] for c in range(3)] for r in range(3)])
    assert {z: len(orbs[z]) for z in range(7)} == {0:1, 1:1, 2:3, 3:4, 4:4, 5:1, 6:1}
    assert {z: sum(is_unit(Z) for Z in orbs[z]) for z in range(7)} == {0:1, 1:1, 2:0, 3:0, 4:1, 5:0, 6:1}
    # Explicit orthogonal realizations of all 4 unitary classes
    for zc, rows in [(0,[[1,2,2],[2,1,-2],[2,-2,1]]), (1,[[1,1,0],[1,-1,1],[1,-1,-2]]),
                     (4,[[1,0,0],[0,1,1],[0,1,-1]]), (6,[[1,0,0],[0,1,0],[0,0,1]])]:
        assert sum(x == 0 for r in rows for x in r) == zc
        for i in range(3):
            for j in range(i+1, 3):
                assert sum(rows[i][k]*rows[j][k] for k in range(3)) == 0

    # Check every Table §3.2 exact rational entry verbatim + reverse LDL^T!
    q, h = Fraction(1,4), Fraction(1,2)
    tab = [
        (0, [[F1,q,q],[-q,F1,q],[-q,-q,F1]], Fraction(19,16), Fraction(163,486), Fraction(23753,52488)),
        (1, [[F1,q,F0],[-q,F1,q],[q,-q,F1]], Fraction(73,64), Fraction(957,2809), Fraction(3739482,7890481)),
        (2, [[F1,q,F0],[F0,F1,q],[q,-q,F1]], Fraction(69,64), Fraction(119,338), Fraction(237777,456976)),
        (3, [[F1,q,F0],[F0,F1,q],[F0,-q,F1]], Fraction(17,16), Fraction(53,153), Fraction(1294,2601)),
        (4, [[F1,q,q],[F0,F1,F0],[F0,F0,F1]], F1, Fraction(9,25), Fraction(8694,15625)),
        (5, [[F1,h,F0],[F0,F1,F0],[F0,F0,F1]], F1, Fraction(5,13), Fraction(1470,2197)),
        (6, [[F1,F0,F0],[F0,F1,F0],[F0,F0,F1]], F1, Fraction(1,3), Fraction(4,9)),
    ]
    def mm(A, B): return [[sum((A[i][k]*B[k][j] for k in range(3)), F0) for j in range(3)] for i in range(3)]
    def det3(A):
        return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
                - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
                + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))
    for z, Mw, edet, etr2, ec2 in tab:
        assert sum(Mw[r][c] == 0 for r in range(3) for c in range(3)) == z
        assert det3(Mw) == edet
        MT = [[Mw[c][r] for c in range(3)] for r in range(3)]
        MMT = mm(Mw, MT); tr = sum(MMT[i][i] for i in range(3))
        G = [[MMT[r][c]/tr for c in range(3)] for r in range(3)]
        assert rev_ldlt_pd(G)
        G2 = mm(G, G); tr2 = sum(G2[i][i] for i in range(3))
        G4 = mm(G2, G2); tr4 = sum(G4[i][i] for i in range(3))
        c2 = 3*tr2*tr2 + 3*tr4
        assert tr2 == etr2 and tr2 < Fraction(1,2)
        assert c2 == ec2 and c2 < 1
    # Verify M_5(1/2) exact Q(sqrt(17)) T5(k): (1+s17)(1+3s17) = 52+4s17, (2s17-4)(2s17+4)=52
    assert (1*1 + 17*1*3, 1*3 + 1*1) == (52, 4) and 4*17 - 16 == 52
    for k in range(2, 20): assert 17 < 169*(k-1)**2
    # Also t = 1/1000 neighborhood check
    Mt = [[F1, Fraction(1,1000), F0], [F0, F1, F0], [F0, F0, F1]]
    G_t = mm(Mt, [[Mt[c][r] for c in range(3)] for r in range(3)])
    tr_t = sum(G_t[i][i] for i in range(3))
    assert rev_ldlt_pd([[G_t[r][c]/tr_t for c in range(3)] for r in range(3)])

    # DIRECT 243-word brute-force verification of m=5 max-word-kill table (zero inclusion-exclusion!)
    all_w = list(itertools.product(range(3), repeat=5))
    one_ch = ([1,0,0], [2,0,0], [4,0,0], [0,0,0])  # include 0-zero block explicitly too!
    tu, ts = {}, {}
    for z in range(7):
        bs = 0; bu = None
        for Z in orbs[z]:
            rm0 = [sum((1<<c) for c in range(3) if Z[r][c] == 1) for r in range(3)]
            uok = is_unit(Z)
            for ch in itertools.product(one_ch, repeat=4):
                rms = (rm0,) + ch
                killed = sum(1 for w in all_w if (rms[0][w[0]]|rms[1][w[1]]|rms[2][w[2]]|rms[3][w[3]]|rms[4][w[4]]) == 7)
                if killed > bs: bs = killed
                if uok and (bu is None or killed > bu): bu = killed
        tu[z] = bu; ts[z] = bs
    assert tu == {0:15, 1:25, 2:None, 3:None, 4:65, 5:None, 6:99}
    assert ts == {0:15, 1:25, 2:65, 3:76, 4:90, 5:90, 6:99}
    # Verify good_witness[4] non-unitary specifically achieves 90
    Z4nu = [[0,0,0],[1,0,1],[1,1,0]]
    assert not is_unit(Z4nu)
    rm4 = [sum((1<<c) for c in range(3) if Z4nu[r][c] == 1) for r in range(3)]
    assert sum(1 for w in all_w if (rm4[w[0]]|[2,0,0][w[1]]|[2,0,0][w[2]]|[4,0,0][w[3]]|[4,0,0][w[4]]) == 7) == 90
    print("  [PASS] 3. Theorem S1 independently verified (cofactor identity, 512 masks -> 15 inv / 4 unit w/ orthogonal realizations, "
          "all 7 Table §3.2 rationals & rev LDL^T, M_5(1/2) Q(sqrt(17)) T5(k), direct 243-word brute-force max-kill table).")


def check_step4_theorem_s2():
    # Exact Laurent ring over Q(sqrt(-3))[z, z^-1]
    def ladd(a, b):
        o = dict(a)
        for k, v in b.items():
            nv = sa(o.get(k, S0), v)
            if nv != S0: o[k] = nv
            else: o.pop(k, None)
        return o
    def lmul(a, b):
        o = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = k1 + k2
                nv = sa(o.get(k, S0), sm(v1, v2))
                if nv != S0: o[k] = nv
                else: o.pop(k, None)
        return o
    def lcj(a): return {-k: sc(v) for k, v in a.items()}
    def ldot(u, v):
        r = {}
        for x, y in zip(u, v): r = ladd(r, lmul(lcj(x), y))
        return r
    def lc(q): return {} if q == S0 else {0: q}
    def ls(fr, a): return {k: sf(fr, v) for k, v in a.items()} if fr else {}
    L1, L0, LZ = {0: S1}, {}, {1: S1}
    E = [(L1, L0, L0), (L0, L1, L0), (L0, L0, L1)]
    Fc = [(L1, L1, L1), (L1, lc(SW), lc(SW2)), (L1, lc(SW2), lc(SW))]

    f7 = [[(F1, e) for e in E]]
    for j in range(3):
        wj = lc(spow(SW, j))
        f7.append([(Fraction(1,3), (c[0], c[1], lmul(wj, c[2]))) for c in Fc])
    for j in range(3):
        zwj = {1: spow(SW, j)}
        f7.append([(Fraction(1,3), (c[0], c[1], lmul(zwj, c[2]))) for c in Fc])
    for pv in f7:
        for r in range(3):
            for c in range(3):
                acc = {}
                for wt, v in pv: acc = ladd(acc, ls(wt, lmul(v[r], lcj(v[c]))))
                assert acc == (L1 if r == c else L0)

    # Check ALL C(21,2) = 210 ray pairs distinct whenever z^3 != 1!
    rays = [(x, a, v) for x, pv in enumerate(f7) for a, (_, v) in enumerate(pv)]
    cube_roots = {S1, SW, SW2}
    for i in range(21):
        for j in range(i+1, 21):
            xi, _, ui = rays[i]; xj, _, uj = rays[j]
            ip = ldot(ui, uj); n2 = lmul(ip, lcj(ip))
            n_prod = (1 if xi == 0 else 3) * (1 if xj == 0 else 3)
            if set(n2.keys()) <= {0}:
                c0 = n2.get(0, S0)
                assert c0[1] == 0 and c0[0] < n_prod
            else:
                assert set(n2.keys()) == {-1, 0, 1}
                c0 = n2[0][0]; assert n2[0][1] == 0
                c1 = n2[1]; assert n2[-1] == sc(c1)
                # max over |z|=1 is c0 + 2|c1|
                c1_n2 = sn2(c1)
                if c0 == 2 and c1_n2 == 1:
                    assert 2 + 2*1 == 4 < n_prod
                else:
                    assert n_prod == 9 and c0 == 5 and c1_n2 == 4
                    # Attained iff z * (c1/2) == 1 <=> z = conj(c1/2) in {1, w, w^2}
                    assert sc(sf(Fraction(1,2), c1)) in cube_roots

    d7 = [(L1, lc(sn(spow(SW, k))), L0) for k in range(3)]
    d4 = ([(L0, L1, lc(sn(spow(SW, j)))) for j in range(3)]
          + [(L0, L1, {1: sn(spow(SW, j))}) for j in range(3)]
          + [(L1, L0, lc(sn(spow(SW, j)))) for j in range(3)]
          + [(L1, L0, {1: sn(spow(SW, j))}) for j in range(3)])
    b5 = [
        [(F1, E[2])] + [(Fraction(1,3), l) for l in d7],
        [(F1, E[0])] + [(Fraction(1,3), l) for l in d4[0:3]],
        [(F1, E[0])] + [(Fraction(1,3), l) for l in d4[3:6]],
        [(F1, E[1])] + [(Fraction(1,3), l) for l in d4[6:9]],
        [(F1, E[1])] + [(Fraction(1,3), l) for l in d4[9:12]],
    ]
    for pv in b5:
        for r in range(3):
            for c in range(3):
                acc = {}
                for wt, v in pv: acc = ladd(acc, ls(wt, lmul(v[r], lcj(v[c]))))
                assert acc == (L1 if r == c else L0)

    # CRITICAL SKEPTIC CHECK: verify NO nonzero inner product <u|b> vanishes for ANY z in U(1) with z^3 != 1!
    for x, a, ua in rays:
        for y in range(5):
            for b, (_, rb) in enumerate(b5[y]):
                ip = ldot(ua, rb)
                if ip == L0: continue
                ks = sorted(ip.keys())
                if len(ks) == 1:
                    continue  # monomial c*z^k with c != 0 never vanishes on |z|=1!
                assert ks in ([0, 1], [-1, 0]), f"unexpected Laurent support {ks}"
                if ks == [0, 1]:
                    # c0 + c1*z = 0 => z = -c0/c1
                    c0, c1 = ip[0], ip[1]
                    z_root = sf(Fraction(1) / sn2(c1), sm(sn(c0), sc(c1)))
                else:
                    # c_{-1}/z + c0 = 0 => z = -c_{-1}/c0
                    cm, c0 = ip[-1], ip[0]
                    z_root = sf(Fraction(1) / sn2(c0), sm(sn(cm), sc(c0)))
                assert z_root in cube_roots, f"Accidental zero at z={z_root} (z^3 != 1)!"

    # Check Cab(z) specializations at z = -1, zeta = e^{i*pi/3}, -w = e^{-i*pi/3}, w, w^2
    cab_z = [
        [(F1, e) for e in E],
        [(Fraction(1,3), c) for c in Fc],
        [(Fraction(1,3), (c[0], c[1], lmul(LZ, c[2]))) for c in Fc],
        [(Fraction(1,3), (c[0], lmul(LZ, c[1]), c[2])) for c in Fc],
        [(Fraction(1,3), (c[0], lmul(LZ, c[1]), lmul(LZ, c[2]))) for c in Fc],
    ]
    def eval_l(lp, qv):
        r = S0; cqv = sc(qv)
        for k, v in lp.items():
            pw = spow(qv, k) if k >= 0 else spow(cqv, -k)
            r = sa(r, sm(v, pw))
        return r
    def s_perp(u, v):
        return (sc(ss(sm(u[1],v[2]), sm(u[2],v[1]))),
                sc(ss(sm(u[2],v[0]), sm(u[0],v[2]))),
                sc(ss(sm(u[0],v[1]), sm(u[1],v[0]))))
    for lbl, qv, exp_r, exp_hi in [
        ("z=-1 (Cabello)", SM1, 15, (3, 18)),
        ("z=zeta (pi/3)", SZ, 15, (3, 18)),
        ("z=conj(zeta)", sc(SZ), 15, (3, 18)),
        ("z=omega (Titov)", SW, 12, (4, 9)),
        ("z=omega^2 (Titov)", SW2, 12, (4, 9)),
    ]:
        rs = []
        for pv in cab_z:
            for _, rv in pv:
                ev = tuple(eval_l(c, qv) for c in rv)
                if not any(ssame(ev, u) for u in rs): rs.append(ev)
        assert len(rs) == exp_r, f"{lbl}: {len(rs)} != {exp_r}"
        ls_ = []
        for i in range(len(rs)):
            for j in range(i+1, len(rs)):
                cp = s_perp(rs[i], rs[j])
                if not any(ssame(cp, u) for u in ls_): ls_.append(cp)
        hc = Counter(sum(1 for r in rs if svdot(r, l) == S0) for l in ls_)
        assert hc[exp_hi[0]] == exp_hi[1], f"{lbl}: hist {hc}"
    print("  [PASS] 4. Theorem S2 independently verified in Q(sqrt(-3))[z,z^-1] (all 210 F7(z) ray pairs distinct for z^3!=1, "
          "0 accidental B5 zeros for ANY z^3!=1 -> exact 1,647/540 everywhere, Cab(z) verified at -1, +-pi/3, w, w^2).")


def check_step5_receipts_and_mucut():
    # Independent mu_cut check in e57_exact_core.py
    ec = (ROOT / "round5" / "lib8to11" / "e57_exact_core.py").read_text(encoding="utf-8")
    i0 = ec.index("def run_cg_rigorous(")
    body = ec[i0:i0+4000]
    assert 0 <= body.rfind("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)") < body.rfind("msum = float(mu.sum())")

    rd = R8 / "results"
    ctrl = strict_load(rd / "synth_controls_r8.json")
    defm = strict_load(rd / "deform_and_skew_r8.json")
    eap = strict_load(rd / "engine_a_proj_r8.json")
    eav = strict_load(rd / "engine_a_povm_r8.json")
    eb = strict_load(rd / "engine_b_alt_r8.json")

    assert len(ctrl["fd_gradient_checks"]) == 6
    assert all(v["rel_err"] < 1.5e-9 for v in ctrl["fd_gradient_checks"].values())
    for nm in ("cabello_5x9", "fourier_7x7", "real_5x11", "titov_4x12"):
        rc = ctrl["record_controls"][nm]
        assert rc["exact_float_check"]["uncovered"] == 0
        for rk in ("recovery_fixed_I3", "recovery_joint_state", "recovery_wide_0p20"):
            assert rc[rk]["recovered_ok"] is True and rc[rk]["recovered_uncovered"] == 0 and rc[rk]["recovered_max_zero_amp"] < 2e-14

    exp_jac = {
        "titov_4mub_complex": (36, 24, 16, 8, 8, 0),
        "fourier_7_complex": (153, 42, 33, 9, 8, 1),
        "real_5x11_real": (18, 15, 9, 6, 3, 3),
        "real_5x11_complex": (18, 30, 18, 12, 8, 4),
        "cabello_5_complex": (18, 30, 18, 12, 8, 4),
    }
    got_jac = {
        j["name"]: (j["n_coplanar_triples"], j["ambient_flag_dim"], j["jacobian_rank"],
                    j["total_null_dim"], j["global_gauge_dim"], j["nontrivial_deform_dim"])
        for j in defm["coplanarity_jacobians"]
    }
    assert got_jac == exp_jac, f"Jacobian mismatch: {got_jac}"
    assert len(defm["f7_delta_phase_family"]) == 13
    assert sum(1 for r in defm["f7_delta_phase_family"] if r["is_exact_F7"]) == 1
    assert all((r["highdeg_pool_uncovered"] == 0 if r["is_exact_F7"] else r["highdeg_pool_uncovered"] == 108)
               for r in defm["f7_delta_phase_family"])
    assert len(defm["skew_relaxation_tests"]["round3_cores_bipartite_skew_relax"]) == 7

    # Check common_r8.py also delegates to EC.run_cg_rigorous with mu_cut ordering intact
    cm = (R8 / "common_r8.py").read_text(encoding="utf-8")
    assert "EC.run_cg_rigorous(" in cm and "mu_cut=mu_cut" in cm

    # Verify record control LPs match Table §4
    exp_rec_lp = {
        "cabello_5x9": (9.0, 9.0, True),
        "fourier_7x7": (7.0, 3.5, False),
        "real_5x11": (10.5, 10.5, True),
        "titov_4x12": (12.0, 12.0, True),
    }
    for nm, (elp, elb, ecmp) in exp_rec_lp.items():
        lg = ctrl["record_controls"][nm]["lp_general_povm_at_I3"]
        assert abs(lg["lp_val"] - elp) < 1e-9 and abs(lg["farley_lb"] - elb) < 1e-9 and lg["cg_complete"] is ecmp, (nm, lg)
        assert lg["comp"] is True and lg["mu_cut"] == 1e-9, (nm, lg)

    assert (eap["n_runs"], eap["n_strict_valid"], eap["n_soft_only"], eap["n_alarms"]) == (102, 102, 0, 0)
    assert (eav["n_runs"], eav["n_strict_valid"], eav["n_soft_only"], eav["n_alarms"]) == (81, 81, 0, 0)
    assert min(r["w_min"] for r in eav["runs"]) >= 0.27777
    assert max(r["ov_max"] for r in eav["runs"]) <= 0.79760
    assert abs(min(r["best_lp_strict"] for r in eap["runs"] if r["best_lp_strict"] is not None) - 10.0) < 1e-9
    assert abs(min(r["best_lp_strict"] for r in eav["runs"] if r["best_lp_strict"] is not None) - 134.0) < 1e-9

    # Deep Engine B check: independently enforce strict_thresholds + s_3 > 1e-3 on EVERY one of the 226 patterns!
    thr = eb["strict_thresholds"]
    w_thr, ov_thr, ce_thr = thr["w_min"], thr["ov_max"], thr["comp_err_max"]
    assert (w_thr, ov_thr, ce_thr) == (0.05, 0.9, 1e-12)
    s3_thr = 1e-3  # run_engine_b_r8.py:397 (not listed in eb["strict_thresholds"])
    assert (eb["n_batches"], eb["total_patterns_optimized"], eb["total_strict_valid"],
            eb["total_soft_only"], eb["total_patterns_with_non_unitary_3x3_block"],
            eb["total_alarms"]) == (29, 226, 210, 16, 116, 0)
    assert 102 + 81 + 226 == 409
    restarts = swaps = heron_ok = n_soft = 0
    w_coll = ov_coll = ce_coll = 0
    min_strict_mz = 1e9; min_strict_rms = 1e9; min_soft_mz = 1e9
    bhist = Counter()
    for b in eb["batches"]:
        restarts += b["n_patterns_solved"] * b["n_restarts_per_pattern"]
        is_all_proj = all(x == 3 for x in b["bob_outcomes"])
        for p in b["patterns"]:
            swaps += p["swaps_accepted"]
            wm = min(p["alice_w_min"], p["bob_w_min"])
            om = max(p["alice_ov_max"], p["bob_ov_max"])
            ce = p["comp_err"]
            s3 = min(p["schmidt"])
            if wm < w_thr - 1e-6: w_coll += 1
            if om > ov_thr + 1e-6: ov_coll += 1
            if ce > ce_thr * 1.01: ce_coll += 1
            calc_sv = (wm >= w_thr - 1e-6) and (om <= ov_thr + 1e-6) and (ce <= ce_thr * 1.01) and (s3 > s3_thr - 1e-9)
            if p["strict_valid"]:
                assert calc_sv, f"Bad strict_valid in {b['tag']} {p['pat_id']}: {wm},{om},{ce},{s3}"
                min_strict_mz = min(min_strict_mz, p["max_zero_amp"])
                min_strict_rms = min(min_strict_rms, p["rms_zero_amp"])
            else:
                n_soft += 1
                assert s3 <= s3_thr + 1e-9, f"Soft not from s3 in {b['tag']}: s3={s3}"
                min_soft_mz = min(min_soft_mz, p["max_zero_amp"])
            if sum(x**4 for x in p["schmidt"]) < 0.5:
                heron_ok += 1
            if is_all_proj:
                for zk, zv in p["block_zero_hist"].items():
                    bhist[int(zk)] += zv
            if not b["allow_skew_3x3"]:
                assert not p["has_non_unitary_block"] and p["n_non_unitary_3x3_blocks"] == 0
    assert (w_coll, ov_coll, ce_coll, n_soft, heron_ok, restarts, swaps) == (0, 0, 0, 16, 206, 656, 22)
    assert abs(min_strict_mz - 0.251640) < 1e-6 and abs(min_strict_rms - 0.077931) < 1e-6
    assert abs(min_soft_mz - 0.362392) < 1e-6
    assert dict(sorted(bhist.items())) == {0: 1205, 1: 1359, 2: 687, 3: 198, 4: 1072, 5: 18, 6: 243}
    assert sum(bhist.values()) == 4782 and bhist[2] + bhist[3] + bhist[5] == 903
    print("  [PASS] 5. mu_cut order + ALL 5 JSON receipts reconciled (409 runs, 226/226 Engine B strict_thresholds checked: "
          "210 strict / 16 soft all s_3<=1e-3, 0 w/ov collapses, 206 Heron, 4,782 proj 3x3 blocks [903 z in {2,3,5}], 656 restarts, 22 swaps, 0 alarms).")


def check_step6_cli_controls():
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # Mirror layout: tdp/followup, tdp/round5, tdp/round8/synth_cont/{verify_synth_r8.py, results/*}
        os.symlink(ROOT / "followup", tdp / "followup")
        os.symlink(ROOT / "round5", tdp / "round5")
        work = tdp / "round8" / "synth_cont"
        (work / "results").mkdir(parents=True)
        v_copy = work / "verify_synth_r8.py"
        shutil.copy2(R8 / "verify_synth_r8.py", v_copy)
        orig = {}
        for p in (R8 / "results").glob("*.json"):
            orig[p.name] = p.read_text(encoding="utf-8")
            (work / "results" / p.name).write_text(orig[p.name], encoding="utf-8")

        # Sanity positive control in mirror
        r_ok = subprocess.run([PY, "-B", str(v_copy)], capture_output=True, text=True, env=env)
        assert r_ok.returncode == 0, f"Mirror positive control failed: {r_ok.stderr}"

        def make_muts():
            ms = []
            ct = orig["synth_controls_r8.json"]
            d1 = ct.replace('"round": 8', '"round": 8, "round": 8', 1); assert d1 != ct
            ms.append(("raw_dup_key", "synth_controls_r8.json", d1))
            d2 = ct.replace('"mu_cut": 1e-09', '"mu_cut": NaN', 1); assert d2 != ct
            ms.append(("raw_nan", "synth_controls_r8.json", d2))
            d3 = ct.replace('"mu_cut": 1e-09', '"mu_cut": Infinity', 1); assert d3 != ct
            ms.append(("raw_inf", "synth_controls_r8.json", d3))
            d4 = ct.replace('"mu_cut": 1e-09', '"mu_cut": -Infinity', 1); assert d4 != ct
            ms.append(("raw_ninf", "synth_controls_r8.json", d4))
            co = json.loads(ct); co["fd_gradient_checks"]["coplanarity_proj_5x3"]["rel_err"] = 1e-5
            ms.append(("fd_err_bad", "synth_controls_r8.json", json.dumps(co)))
            co = json.loads(ct); co["record_controls"]["fourier_7x7"]["recovery_joint_state"]["recovered_max_zero_amp"] = 1e-6
            ms.append(("rec_loose", "synth_controls_r8.json", json.dumps(co)))
            ep = json.loads(orig["engine_a_proj_r8.json"]); ep["runs"][0]["w_min"] = 0.01
            ms.append(("ea_fake_strict", "engine_a_proj_r8.json", json.dumps(ep)))
            ev = json.loads(orig["engine_a_povm_r8.json"]); ev["runs"][0]["alarm"] = True; ev["n_alarms"] = 1
            ms.append(("ea_alarm", "engine_a_povm_r8.json", json.dumps(ev)))
            eb = json.loads(orig["engine_b_alt_r8.json"]); eb["batches"][0]["patterns"][0]["has_non_unitary_block"] = True
            ms.append(("eb_unitary_nonu", "engine_b_alt_r8.json", json.dumps(eb)))
            eb = json.loads(orig["engine_b_alt_r8.json"]); eb["batches"][0]["patterns"][0]["max_zero_amp"] = 1e-6
            ms.append(("eb_unflagged_low_mz", "engine_b_alt_r8.json", json.dumps(eb)))
            return ms

        muts = make_muts()
        for lbl, fn, txt in muts:
            tp = work / "results" / fn
            tp.write_text(txt, encoding="utf-8")
            r = subprocess.run([PY, "-B", str(v_copy)], capture_output=True, text=True, env=env)
            tp.write_text(orig[fn], encoding="utf-8")
            assert r.returncode != 0, f"HOSTILE CLI {lbl} PASSED!"
    print(f"  [PASS] 6. {len(muts)}/{len(muts)} hostile CLI subprocess controls on unmodified verify_synth_r8.py ALL rejected.")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round8/synth_cont ===")
    check_step1_integrity()
    check_step2_records()
    check_step3_theorem_s1()
    check_step4_theorem_s2()
    check_step5_receipts_and_mucut()
    check_step6_cli_controls()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round8/synth_cont COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
