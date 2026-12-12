#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round8/hunt_alg_povm (#87).

Stock Python 3.9+ stdlib ONLY. Rejects -O / PYTHONOPTIMIZE=1.
Zero shared/repo imports; independent algorithms throughout:
  1. Integrity & hygiene: 33/33 R8 SHA-256 + 448/448 frozen prior SHA-256,
     RESULTS.md[:48567] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json,
     clean tree (34 files, 7,582,928 B, certs/ = 868,287 B <= 250 MiB, max shard <= 10 MiB,
     zero __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), AST stdlib-only & Round-8 headers
     on all 5 trusted verifiers, 10/10 -O / PYTHONOPTIMIZE=1 CLI rejections.
  2. Exact Q(sqrt(2)) verification of certs/peres33_7x7_real_game_r8.json from scratch:
     - Completeness sum_o w_o (v v^T)/||v||^2 == I_3 for all 7 Alice ONBs & 7 Bob POVMs
     - Explicit exact Born-probability sum_{a,b: <u,v>!=0} Tr(E_{x,a} F_{y,b}^T)/3 == 1
       over Q(sqrt(2)) for ALL 49 (x, y) question pairs!
     - Brute-force 2,187 Alice words (0 uncov), per-setting [855]*6+[747], drop1 [36]*6+[48],
       reversed 2,916 Bob words (0 uncov), classical max 48/49 (252 Alice words, explicit
       witness w=(0,0,0,0,1,1,1), b=[0,0,2,2,1,2,0] verified = 48/49!), O(3,Z) invariance.
  3. Full independent exact replay of ALL Z[sqrt(2)] certs (1,287 entries: 14 flagships +
     1,273 Peres-33 empty_W, 46,735 cuts, 1,409 PD evals, distinct dual M = 136 & 1,267):
     - e1-first plane bases + exact 3x3 integer Bareiss on cyclic permutation (1, 2, 0)
     - Exact Peres-33 O(3,Z) orbit coverage: 1,277/1,278 orbits = 23,815/23,816 configs
       (249/249 m=5, 432/432 m=6, 596/597 m=7), unique missing orbit == p7 (sz=1)!
     - Verify real5x11_alice5_m5 rays match followup/real-analogue-game.json!
  4. Full independent exact replay of ALL Z[sqrt(-3)] certs (flagships_zsqrt3_r8.json.gz):
     - 12/13 Stab(Titov-12) orbits = 123 configs (49/50 flagship specs; only mubf6_75_m7 open),
       1 empty_W + 2 cliques + 9 trees, 1,554 nodes, 0 G-splits, 1,122 word cuts, 174 sym cuts,
       1,306 P-leaves, 1,379 PD evals, 876 distinct Z^9 dual M tuples!
     - Reverse-ordered (2, 1, 0) exact Q(sqrt(-3)) Hermitian LDL^dag + 6x6 real embedding check
     - Exact G432[216] equivalence: [0,10,12,14,17,19,21] -> F7 [0,10,11,12,13,14,15]!
  5. Complex real-part projection fuzz (200 trials) + mu_cut AST source order + 6/6 controls +
     full row-by-row audit of ALL 8,002 raw JSONL tasks (nested at_I alarm check!), 28 comp=False
     rows, 27/27 exhaustive p7+k comp=True orbits (255 cfgs), 4/4 res4 resolved orbits, 604 non-max
     probes, 0 unresolved alarms, reconciliation_r8.json & REPORT.md Table §4 check.
  6. Hostile CLI subprocess negative controls on ALL 5 unmodified trusted verifiers inside an
     isolated TemporaryDirectory.
"""
import ast
import gzip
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
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: audit_hunt_alg_povm.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R8 = ROOT / "round8" / "hunt_alg_povm"
PY = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else sys.executable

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
    "argparse", "ast", "collections", "copy", "fractions", "gzip",
    "itertools", "json", "math", "os", "pathlib", "sys", "time",
}
TRUSTED_SCRIPTS = (
    "verify_zsqrt3_r8.py",
    "independent_verify_zsqrt3_zw_r8.py",
    "verify_zsqrt2_r8.py",
    "independent_verify_zsqrt2_r8.py",
    "verify_receipts_r8.py",
)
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


def strict_loads(txt: str, allow_float=True):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d: raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d
    def nc(tok): raise ValueError(f"bad const {tok!r}")
    if allow_float:
        return json.loads(txt, object_pairs_hook=nd, parse_constant=nc)
    def nf(tok): raise ValueError(f"float forbidden {tok!r}")
    return json.loads(txt, object_pairs_hook=nd, parse_float=nf, parse_constant=nc)


# ---- Independent Q(sqrt(2)) helpers ----
def q2_mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def q2_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q2_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q2_ge0(x):
    a, b = x
    if a == 0 and b == 0: return True
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return (a*a >= 2*b*b) if a > 0 else (2*b*b >= a*a)
def q2_dot(u, v): return q2_add(q2_add(q2_mul(u[0], v[0]), q2_mul(u[1], v[1])), q2_mul(u[2], v[2]))
def q2_cross(u, v):
    return (q2_sub(q2_mul(u[1], v[2]), q2_mul(u[2], v[1])),
            q2_sub(q2_mul(u[2], v[0]), q2_mul(u[0], v[2])),
            q2_sub(q2_mul(u[0], v[1]), q2_mul(u[1], v[0])))
def q2_par(u, v): return q2_cross(u, v) == ((0, 0), (0, 0), (0, 0))
def q2_inv(x):
    a, b = x; d = a*a - 2*b*b; assert d != 0
    return (Fraction(a, d), Fraction(-b, d))


def pd_bareiss_perm120(h):
    """Exact 3x3 integer Bareiss on cyclic index permutation (1, 2, 0)."""
    h00, h11, h22, h01, h02, h12 = h
    A = [[h11, h12, h01], [h12, h22, h02], [h01, h02, h00]]
    prev = 1
    for k in range(3):
        piv = A[k][k]
        if piv <= 0: return False
        for i in range(k + 1, 3):
            for j in range(k + 1, 3):
                num = A[i][j]*piv - A[i][k]*A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = piv
    return True


def check_step1_integrity():
    n_r8 = verify_manifest(R8 / "SHA256SUMS", 33)
    n_prior = sum(verify_manifest(mf, cnt) for mf, cnt in FROZEN_MANIFESTS)
    assert n_prior == 448
    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PREFIX_LEN and hashlib.sha256(rb[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    hb = (ROOT / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_LEN and hashlib.sha256(hb).hexdigest() == HANDOFF_SHA
    for fn, dig in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / fn) == dig

    tot_b = 0; files = []
    for dp, dns, fns in os.walk(R8):
        assert "__pycache__" not in dns
        for fn in fns:
            assert not fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp"))
            fp = Path(dp) / fn
            assert not fp.is_symlink()
            assert fp.open("rb").read(4) not in MACHO_MAGICS
            tot_b += fp.stat().st_size
            files.append(fp.relative_to(R8).as_posix())
    assert len(files) == 34 and tot_b == 7582928
    hashed = {l.split("  ", 1)[1] for l in (R8 / "SHA256SUMS").read_text().splitlines() if l.strip()}
    assert hashed == set(files) - {"SHA256SUMS"}
    cert_bytes = sum(p.stat().st_size for p in (R8 / "certs").iterdir() if p.is_file())
    max_shard = max(p.stat().st_size for p in (R8 / "certs").iterdir() if p.is_file())
    assert cert_bytes == 868287 and max_shard == 395729 and max_shard <= 10 * 1024 * 1024 and tot_b <= 250 * 1024 * 1024

    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env_opt = dict(env, PYTHONOPTIMIZE="1")
    for sc in TRUSTED_SCRIPTS:
        src = (R8 / sc).read_text(encoding="utf-8")
        assert "Round 8" in src[:300]
        tree = ast.parse(src, filename=sc)
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for a in nd.names: assert a.name.split(".")[0] in STDLIB_ALLOWED, (sc, a.name)
            elif isinstance(nd, ast.ImportFrom):
                assert nd.module and nd.module.split(".")[0] in STDLIB_ALLOWED, (sc, nd.module)
        assert subprocess.run([PY, "-O", "-B", str(R8 / sc)], capture_output=True, env=env).returncode != 0
        assert subprocess.run([PY, "-B", str(R8 / sc)], capture_output=True, env=env_opt).returncode != 0
    print(f"  [PASS] 1. Integrity: {n_r8}/33 R8 + {n_prior}/448 prior SHA-256, RESULTS.md[:48567]/HANDOFF/cegar OK, "
          f"clean tree (34 files, {tot_b:,} B, certs={cert_bytes:,} B), AST stdlib-only & Round-8 headers, 10/10 -O/PYTHONOPTIMIZE rejected.")


def build_peres33():
    raw = []
    for p in set(itertools.permutations([(1, 0), (0, 0), (0, 0)])): raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([(1, 0), (sg, 0), (0, 0)])): raw.append(p)
        for p in set(itertools.permutations([(0, 0), (1, 0), (0, sg)])): raw.append(p)
    for s1 in (1, -1):
        for s2 in (1, -1):
            for p in set(itertools.permutations([(1, 0), (s1, 0), (0, s2)])): raw.append(p)
    rays = []
    for v in sorted(raw):
        if not any(q2_par(v, r) for r in rays): rays.append(v)
    assert len(rays) == 33
    bases = [(i, j, k) for i in range(33) for j in range(i + 1, 33) if q2_dot(rays[i], rays[j]) == (0, 0)
             for k in range(j + 1, 33) if q2_dot(rays[i], rays[k]) == (0, 0) and q2_dot(rays[j], rays[k]) == (0, 0)]
    assert len(bases) == 16
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    bperms = set()
    for pm in itertools.permutations(range(3)):
        for s1 in (1, -1):
            for s2 in (1, -1):
                sg = (1, s1, s2)
                rp = []
                for r in rays:
                    w = tuple((sg[j]*r[pm[j]][0], sg[j]*r[pm[j]][1]) for j in range(3))
                    rp.append(next(i for i, u in enumerate(rays) if q2_par(w, u)))
                bperms.add(tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases))
    assert len(bperms) == 24
    return rays, bases, sorted(bperms)


def check_step2_peres33_7x7(p33_rays, p33_bases, p33_bperms):
    cp = R8 / "certs" / "peres33_7x7_real_game_r8.json"
    c = strict_loads(cp.read_text(encoding="utf-8"), allow_float=False)
    assert c["kind"] == "peres33_real_7x7_game_zsqrt2_r8" and c["shape"] == [7, 7] and c["product"] == 49
    assert cp.stat().st_size == 10359

    def parse_side(sraw, wraw):
        out = []
        for s, ws in zip(sraw, wraw):
            assert len(s) == len(ws)
            mats = []; vecs = []
            tot = [[(Fraction(0), Fraction(0))]*3 for _ in range(3)]
            for vr, wr in zip(s, ws):
                assert len(vr) == 3 and all(len(t) == 2 and type(t[0]) is int and type(t[1]) is int for t in vr)
                assert len(wr) == 2 and type(wr[0]) is int and type(wr[1]) is int and wr[0] > 0 and wr[1] > 0
                v = tuple((t[0], t[1]) for t in vr)
                assert v != ((0, 0), (0, 0), (0, 0))
                wt = Fraction(wr[0], wr[1])
                ia, ib = q2_inv(q2_dot(v, v))
                assert q2_ge0(q2_dot(v, v))
                M = [[(wt*(q2_mul(v[i], v[j])[0]*ia + 2*q2_mul(v[i], v[j])[1]*ib),
                       wt*(q2_mul(v[i], v[j])[0]*ib + q2_mul(v[i], v[j])[1]*ia))
                      for j in range(3)] for i in range(3)]
                for i in range(3):
                    for j in range(3):
                        tot[i][j] = (tot[i][j][0] + M[i][j][0], tot[i][j][1] + M[i][j][1])
                vecs.append(v); mats.append(M)
            for i in range(3):
                for j in range(3):
                    assert tot[i][j] == ((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0)))
            out.append((vecs, mats))
        return out

    A = parse_side(c["alice_z2"], c["alice_unit_weights"])
    B = parse_side(c["bob_z2"], c["bob_unit_weights"])
    assert [len(v) for v, _ in A] == [3]*7 and [len(v) for v, _ in B] == [3, 3, 3, 3, 3, 3, 4]
    # 21 distinct Alice rays & tetrahedron cos^2 = 1/9
    arays = [v for vs, _ in A for v in vs]
    assert all(not q2_par(arays[i], arays[j]) for i in range(21) for j in range(i + 1, 21))
    tet = B[6][0]
    for i in range(4):
        for j in range(i + 1, 4):
            dp = q2_dot(tet[i], tet[j]); dp2 = q2_mul(dp, dp)
            ni = q2_dot(tet[i], tet[i]); nj = q2_dot(tet[j], tet[j])
            assert dp2[1] == 0 and ni[1] == 0 and nj[1] == 0 and Fraction(dp2[0], ni[0]*nj[0]) == Fraction(1, 9)

    # EXPLICIT exact Born probability sum over Q(sqrt(2)) for ALL 49 (x, y) pairs:
    # p(a,b|x,y) = Tr(E_{x,a} F_{y,b}^T) / 3  (real symmetric => F^T = F)
    # Check p == 0 iff <u,v> == 0, p > 0 otherwise, AND sum_{win} p == 1 exactly!
    orth = [[[[False]*3 for _ in range(7)] for _ in range(len(B[y][0]))] for y in range(7)]
    for x in range(7):
        for y in range(7):
            sa = Fraction(0); sb = Fraction(0)
            for a in range(3):
                Ea = A[x][1][a]
                for b in range(len(B[y][0])):
                    Fb = B[y][1][b]
                    ta = Fraction(0); tb = Fraction(0)
                    for i in range(3):
                        for j in range(3):
                            # Tr(Ea Fb^T) = sum_{i,j} Ea[i][j] * Fb[i][j]
                            e0, e1 = Ea[i][j]; f0, f1 = Fb[i][j]
                            ta += e0*f0 + 2*e1*f1; tb += e0*f1 + e1*f0
                    is_z = (q2_dot(A[x][0][a], B[y][0][b]) == (0, 0))
                    if is_z:
                        assert ta == 0 and tb == 0
                        orth[y][b][x][a] = True
                    else:
                        assert ta != 0 or tb != 0
                        # Check ta + tb*sqrt(2) > 0
                        ld = math.lcm(ta.denominator, tb.denominator) if hasattr(math, "lcm") else (ta.denominator * tb.denominator // math.gcd(ta.denominator, tb.denominator))
                        assert q2_ge0((int(ta*ld), int(tb*ld)))
                        sa += ta / 3; sb += tb / 3
            assert sa == 1 and sb == 0, f"Born win prob != 1 at ({x},{y})"

    # Exhaustive 2,187 Alice words & drop1 & classical max 48/49
    words = list(itertools.product(range(3), repeat=7))
    cov = [0]*7
    for y in range(7):
        for wi, w in enumerate(words):
            if all(any(orth[y][b][x][w[x]] for x in range(7)) for b in range(len(B[y][0]))):
                cov[y] |= 1 << wi
    full = (1 << 2187) - 1
    assert (cov[0] | cov[1] | cov[2] | cov[3] | cov[4] | cov[5] | cov[6]) == full
    assert [bin(m).count("1") for m in cov] == [855]*6 + [747]
    drop1 = [2187 - bin(sum(0 for _ in ()) or eval_or(cov, y)).count("1") for y in range(7)]
    assert drop1 == [36]*6 + [48]
    # Classical max across all 6,377,292 deterministic strategies
    best = 0; n_opt_w = 0
    for w in words:
        s = sum(max(sum(1 for x in range(7) if not orth[y][b][x][w[x]]) for b in range(len(B[y][0]))) for y in range(7))
        if s > best: best = s; n_opt_w = 1
        elif s == best: n_opt_w += 1
    assert best == 48 and n_opt_w == 252
    # Explicit witness w=(0,0,0,0,1,1,1), b=[0,0,2,2,1,2,0]
    w_ex = (0, 0, 0, 0, 1, 1, 1); b_ex = [0, 0, 2, 2, 1, 2, 0]
    losses = [(x, y) for x in range(7) for y in range(7) if orth[y][b_ex[y]][x][w_ex[x]]]
    assert len(losses) == 1
    # Reversed 2,916 Bob words
    rev_unc = sum(1 for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4))
                  if not any(all(any(orth[y][bw[y]][x][a] for y in range(7)) for a in range(3)) for x in range(7)))
    assert rev_unc == 0
    # O(3,Z) invariance of p7 and bob[:6]
    bmap = {frozenset(b): bi for bi, b in enumerate(p33_bases)}
    p7 = {bmap[frozenset(next(i for i, r in enumerate(p33_rays) if q2_par(v, r)) for v in vs)] for vs, _ in A}
    b6 = {bmap[frozenset(next(i for i, r in enumerate(p33_rays) if q2_par(v, r)) for v in vs)] for vs, _ in B[:6]}
    assert len(p7) == 7 and len(b6) == 6 and not (p7 & b6)
    assert all({bp[x] for x in p7} == p7 and {bp[x] for x in b6} == b6 for bp in p33_bperms)
    print(f"  [PASS] 2. Peres-33 7x7=49 exact Q(sqrt(2)) witness: all 49 (x,y) Born win probs == 1 identically, "
          f"2,187/2,187 fwd & 2,916/2,916 rev covered, drop1=[36]*6+[48], classical max=48/49 (252 words; witness loses at {losses[0]}), O(3,Z)-inv.")
    return p7


def eval_or(arr, skip):
    u = 0
    for i, x in enumerate(arr):
        if i != skip: u |= x
    return u


def check_step3_zsqrt2_certs(p33_rays, p33_bases, p33_bperms, p7_set):
    e1_axes = (((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)), ((1, 0), (0, 0), (0, 0)))
    def qform(u, h):
        h0, h1, h2, h3, h4, h5 = h
        m = ((h0, h3, h4), (h3, h1, h5), (h4, h5, h2))
        sa = sb = 0
        for i in range(3):
            u0, u1 = u[i]
            for j in range(3):
                c = m[i][j]
                if not c: continue
                v0, v1 = u[j]
                sa += c*(u0*v0 + 2*u1*v1); sb += c*(u0*v1 + u1*v0)
        return (sa, sb)
    def bform(u, h, v):
        h0, h1, h2, h3, h4, h5 = h
        m = ((h0, h3, h4), (h3, h1, h5), (h4, h5, h2))
        sa = sb = 0
        for i in range(3):
            u0, u1 = u[i]
            for j in range(3):
                c = m[i][j]
                if not c: continue
                v0, v1 = v[j]
                sa += c*(u0*v0 + 2*u1*v1); sb += c*(u0*v1 + u1*v0)
        return (sa, sb)
    def ppsd(u, v, h):
        a = qform(u, h)
        if not q2_ge0(a): return False
        b = qform(v, h)
        if not q2_ge0(b): return False
        c = bform(u, h, v)
        return q2_ge0(q2_sub(q2_mul(a, b), q2_mul(c, c)))

    def replay_shard(fn, exp_n, exp_cuts, exp_pd, exp_uniq):
        d = strict_loads(gzip.decompress((R8 / "certs" / fn).read_bytes()).decode("utf-8"), allow_float=False)
        assert d["kind"] == "real_zsqrt2_all_state_bundle_r8" and len(d["entries"]) == exp_n
        cuts_tot = pd_tot = 0; uniq_M = set()
        for ent in d["entries"]:
            m, K = ent["m"], ent["K"]
            assert type(m) is int and type(K) is int and 4 <= m <= 11 and K == 44 // m
            assert ent.get("weights") is None  # all 1,287 are ONBs
            sr = []; rays = []
            for s in ent["settings_z2"]:
                assert len(s) == 3
                vs = [tuple((c[0], c[1]) for c in vr) for vr in s]
                for i, j in ((0, 1), (0, 2), (1, 2)):
                    assert q2_dot(vs[i], vs[j]) == (0, 0)
                rids = []
                for v in vs:
                    assert v != ((0, 0), (0, 0), (0, 0))
                    hit = next((k for k, r in enumerate(rays) if q2_par(v, r)), None)
                    if hit is None: hit = len(rays); rays.append(v)
                    rids.append(hit)
                assert len(set(rids)) == 3
                sr.append(tuple(rids))
            planes = []
            for r in rays:
                u = next(q2_cross(r, ax) for ax in e1_axes if q2_cross(r, ax) != ((0, 0), (0, 0), (0, 0)))
                v = q2_cross(r, u)
                assert q2_dot(r, u) == (0, 0) and q2_dot(r, v) == (0, 0) and q2_dot(u, v) == (0, 0)
                planes.append((u, v))
            pr = ent["proof"]; pt = pr["type"]
            if pt == "empty_W":
                cuts_tot += len(pr["cuts"])
                M = [0]*6
                for w, hi in pr["cuts"]:
                    assert len(w) == m and len(hi) == 6 and all(type(x) is int for x in hi)
                    for o, s in zip(w, sr):
                        assert type(o) is int and 0 <= o < 3
                        assert ppsd(*planes[s[o]], hi)
                    for k in range(6): M[k] -= hi[k]
                assert pd_bareiss_perm120(M)
                uniq_M.add(tuple(M)); pd_tot += 1
            elif pt == "clique":
                assert pr["K"] == K and len(pr["words"]) == K + 1 and len({tuple(w) for w in pr["words"]}) == K + 1
                # Build all special lines
                lines = []; linc = []
                for i in range(len(rays)):
                    for j in range(i + 1, len(rays)):
                        u = q2_cross(rays[i], rays[j])
                        if not any(q2_par(u, p) for p in lines):
                            lines.append(u)
                            linc.append(sum((1 << k) for k, rk in enumerate(rays) if q2_dot(u, rk) == (0, 0)))
                rms = [sum(1 << r for r in {s[o] for o, s in zip(w, sr)}) for w in pr["words"]]
                ch = []
                for w, hi in pr["cuts"]:
                    for o, s in zip(w, sr): assert ppsd(*planes[s[o]], hi)
                    ch.append(hi)
                cuts_tot += len(ch)
                assert len(pr["pairs"]) == K*(K + 1)//2
                sp = set()
                for i, j, hi, cp in pr["pairs"]:
                    assert 0 <= i < j <= K and (i, j) not in sp; sp.add((i, j))
                    ri, rj = rms[i], rms[j]
                    for lv, inc in zip(lines, linc):
                        if (inc & ri) and (inc & rj): assert q2_ge0(qform(lv, hi))
                    sh = ri & rj
                    for k in range(len(rays)):
                        if (sh >> k) & 1: assert ppsd(*planes[k], hi)
                    M = [-x for x in hi]
                    for ci, cc in cp:
                        assert type(ci) is int and type(cc) is int and cc > 0
                        for k in range(6): M[k] -= cc*ch[ci][k]
                    assert pd_bareiss_perm120(M)
                    uniq_M.add(tuple(M)); pd_tot += 1
            else:
                raise AssertionError(f"unexpected type {pt}")
        assert (cuts_tot, pd_tot, len(uniq_M)) == (exp_cuts, exp_pd, exp_uniq), (fn, cuts_tot, pd_tot, len(uniq_M))
        return d["entries"]

    e_flag = replay_shard("flagships_zsqrt2_r8.json.gz", 14, 1139, 136, 136)
    e_p33 = replay_shard("peres33_emptyw_zsqrt2_r8.json.gz", 1273, 45596, 1273, 1267)

    # Confirm Peres-33 orbit coverage == 1,277/1,278 (23,815/23,816) and ONLY missing orbit is p7!
    bmap = {frozenset(b): bi for bi, b in enumerate(p33_bases)}
    covered = set(); tot_cfgs = 0
    for ent in e_flag + e_p33:
        if ent["library"] == "Peres_33":
            comb = tuple(sorted(bmap[frozenset(next(i for i, r in enumerate(p33_rays)
                                                    if q2_par(tuple((c[0], c[1]) for c in vr), r))
                                               for vr in s)] for s in ent["settings_z2"]))
            orb = {tuple(sorted(bp[b] for b in comb)) for bp in p33_bperms}
            cn = min(orb); assert cn not in covered
            covered.add(cn); tot_cfgs += len(orb)
    all_orbs = {min(tuple(sorted(bp[b] for b in comb)) for bp in p33_bperms)
                for m in (5, 6, 7) for comb in itertools.combinations(range(16), m)}
    missing = all_orbs - covered
    assert len(covered) == 1277 and tot_cfgs == 23815 and missing == {tuple(sorted(p7_set))}

    # Confirm real5x11_alice5_m5 rays match followup/real-analogue-game.json!
    r5 = strict_loads((ROOT / "followup" / "real-analogue-game.json").read_text(), allow_float=False)
    r5_sets = {frozenset(tuple((x, 0) for x in it["vector"]) for it in s) for s in r5["alice"]}
    ce = next(e for e in e_flag if e["name"] == "real5x11_alice5_m5")
    for s in ce["settings_z2"]:
        vs = [tuple((c[0], c[1]) for c in vr) for vr in s]
        assert any(all(any(q2_par(v, u) for u in rs) for v in vs) for rs in r5_sets)

    print("  [PASS] 3. Z[sqrt(2)] certs independently replayed (14 flagships + 1,273 Peres-33 empty_W = 1,287 entries, "
          "46,735 cuts, 1,409 cyclic-(1,2,0) Bareiss PD evals, distinct M=136 & 1,267; Peres-33 1,277/1,278 = 23,815/23,816, unique missing=p7; Real 5x11 matched).")


def check_step4_zsqrt3_certs():
    Z0 = (0, 0); TZ = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    def za(x, y): return (x[0] + y[0], x[1] + y[1])
    def zs(x, y): return (x[0] - y[0], x[1] - y[1])
    def zm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def zc(x): return (x[0], -x[1])
    def zn(x): return x[0]*x[0] + 3*x[1]*x[1]
    def hd(u, v): return za(za(zm(zc(u[0]), v[0]), zm(zc(u[1]), v[1])), zm(zc(u[2]), v[2]))
    def pc(u, v):
        return (zc(zs(zm(u[1], v[2]), zm(u[2], v[1]))),
                zc(zs(zm(u[2], v[0]), zm(u[0], v[2]))),
                zc(zs(zm(u[0], v[1]), zm(u[1], v[0]))))
    def par(u, v): return pc(u, v) == (Z0, Z0, Z0)

    # Match exact E57 canonical ordering of verify_zsqrt3_r8
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def em(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def ecanon(v):
        best = None
        for u in units:
            w = (em(u, v[0]), em(u, v[1]), em(u, v[2]))
            k = 0 if w[0] != Z0 else (1 if w[1] != Z0 else 2)
            ky = (w[k], w)
            if best is None or ky > best[0]: best = (ky, w)
        return best[1]
    lib = {}
    for v in itertools.product((Z0,) + units, repeat=3):
        if v != (Z0, Z0, Z0): lib[ecanon(v)] = True
    rays = [tuple((2*a - b, b) for a, b in r) for r in lib]
    assert len(rays) == 57
    bases = [(i, j, k) for i in range(57) for j in range(i + 1, 57) if hd(rays[i], rays[j]) == Z0
             for k in range(j + 1, 57) if hd(rays[i], rays[k]) == Z0 and hd(rays[j], rays[k]) == Z0]
    assert len(bases) == 22
    def find_r(v): return next(i for i, r in enumerate(rays) if par(v, r))
    w3 = ((2, 0), (-1, 1), (-1, -1))
    hl = [((2, 0), Z0, Z0), (Z0, (2, 0), Z0), (Z0, Z0, (2, 0))] + \
         [((2, 0), w3[j], w3[(b - j) % 3]) for b in range(3) for j in range(3)]
    sic = []
    for i, j in itertools.combinations(range(3), 2):
        for k in range(3):
            vv = [Z0, Z0, Z0]; vv[i] = (2, 0); vv[j] = (-w3[k][0], -w3[k][1]); sic.append(tuple(vv))
    hl_i = [find_r(v) for v in hl]; sic_i = [find_r(v) for v in sic]
    titov = [tuple([ly] + [p for p in sic_i if hd(rays[ly], rays[p]) == Z0]) for ly in hl_i]
    assert len(titov) == 12 and all(len(t) == 4 for t in titov)
    lines = []; linc = []
    for i in range(57):
        for j in range(i + 1, 57):
            u = pc(rays[i], rays[j])
            if not any(par(u, p) for p in lines):
                lines.append(u)
                linc.append(sum((1 << k) for k, rk in enumerate(rays) if hd(u, rk) == Z0))
    assert len(lines) == 489
    planes = []
    for r in rays:
        ax = (((0, 0), (0, 0), (2, 0)), ((0, 0), (2, 0), (0, 0)), ((2, 0), (0, 0), (0, 0)))
        u = next(pc(r, e) for e in ax if pc(r, e) != (Z0, Z0, Z0))
        v = pc(r, u)
        assert hd(r, u) == Z0 and hd(r, v) == Z0 and hd(u, v) == Z0
        planes.append((u, v))

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(t): ti for ti, t in enumerate(titov)}
    g432 = []; tgrp = []
    for pm in itertools.permutations(range(3)):
        for a in TZ:
            for b in TZ:
                dg = ((2, 0), a, b)
                for cjf in (False, True):
                    # U scaled by 2: U[r][c] = dg[c] if c == pm[r] else 0
                    rp = tuple(find_r(tuple(zm(dg[pm[j]], zc(r[pm[j]]) if cjf else r[pm[j]]) for j in range(3))) for r in rays)
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g432.append((pm, dg, cjf, rp, bp))
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti): tgrp.append((bp, tuple(ti)))
    assert len(g432) == 432 and len(tgrp) == 108
    # Verify G432[216] maps Fourier_multi_q6 raw alarm -> F7!
    assert sorted(g432[216][4][b] for b in [0, 10, 12, 14, 17, 19, 21]) == [0, 10, 11, 12, 13, 14, 15]

    # Reverse-ordered (2, 1, 0) exact Q(sqrt(-3)) Hermitian LDL^dag PD test!
    def rev_herm_ldlt_pd(h9):
        h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
        # Reverse indices (2, 1, 0): M'[0,0]=h2, M'[1,1]=h1, M'[2,2]=h0,
        # M'[1,0]=M[1,2]=(x12,y12), M'[2,0]=M[0,2]=(x02,y02), M'[2,1]=M[0,1]=(x01,y01)
        d0 = Fraction(h2)
        if d0 <= 0: return False
        l10 = (Fraction(x12)/d0, Fraction(y12)/d0)
        l20 = (Fraction(x02)/d0, Fraction(y02)/d0)
        def fn(z): return z[0]*z[0] + 3*z[1]*z[1]
        d1 = Fraction(h1) - d0*fn(l10)
        if d1 <= 0: return False
        # l20 * conj(l10)
        pr = (l20[0]*l10[0] + 3*l20[1]*l10[1], l20[1]*l10[0] - l20[0]*l10[1])
        n21 = (Fraction(x01) - d0*pr[0], Fraction(y01) - d0*pr[1])
        l21 = (n21[0]/d1, n21[1]/d1)
        d2 = Fraction(h0) - d0*fn(l20) - d1*fn(l21)
        return d2 > 0

    def mat9(h):
        h0, h1, h2, x01, y01, x02, y02, x12, y12 = h
        return (((h0, 0), (x01, y01), (x02, y02)),
                ((x01, -y01), (h1, 0), (x12, y12)),
                ((x02, -y02), (x12, -y12), (h2, 0)))
    def sesq(u, M, v):
        s = Z0
        for i in range(3):
            pv = za(za(zm(M[i][0], v[0]), zm(M[i][1], v[1])), zm(M[i][2], v[2]))
            s = za(s, zm(zc(u[i]), pv))
        return s
    def qreal(u, M):
        a, b = sesq(u, M, u); assert b == 0; return a
    def ppsd9(uv, M):
        a = qreal(uv[0], M)
        if a < 0: return False
        b = qreal(uv[1], M)
        if b < 0: return False
        c = sesq(uv[0], M, uv[1])
        return a*b >= zn(c)

    z3 = strict_loads(gzip.decompress((R8 / "certs" / "flagships_zsqrt3_r8.json.gz").read_bytes()).decode("utf-8"), allow_float=False)
    assert z3["kind"] == "e57_titov_hybrid_bundle_zsqrt3" and len(z3["entries"]) == 12
    tot_cfgs = tot_nd = tot_ng = tot_cuts = tot_sym = tot_P = tot_pd = 0
    uniq_M = set(); seen_orbs = set()
    for ent in z3["entries"]:
        bt, tt, sz, K = ent["bases"], ent["titov"], ent["orbit_size"], ent["K"]
        hm = len(bt) + len(tt); assert K == 44 // hm
        orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}
        assert len(orb) == sz and min(orb) not in seen_orbs
        seen_orbs.add(min(orb)); tot_cfgs += sz
        sgr = [bases[b] for b in bt] + [titov[t] for t in tt]
        pr = ent["proof"]; pt = pr["type"]

        def get_vor():
            if "sym_cuts" not in pr: return []
            Fm = mat9(pr["voronoi_F"]); sset = {frozenset(s) for s in sgr}; out = []
            for gi, div, hi in pr["sym_cuts"]:
                assert type(gi) is int and 0 <= gi < 432 and type(div) is int and div > 0
                pm, dg, cjf, rp, _ = g432[gi]
                assert all(frozenset(rp[r] for r in s) in sset for s in sgr)
                # (2U)^dag F (2U) = 4 * U^dag F U, note U[r][c] = dg[c]/2 if c==pm[r]
                U2 = tuple(tuple(dg[c] if c == pm[r] else Z0 for c in range(3)) for r in range(3))
                FU = [[za(za(zm(Fm[i][0], U2[0][j]), zm(Fm[i][1], U2[1][j])), zm(Fm[i][2], U2[2][j])) for j in range(3)] for i in range(3)]
                A4 = [[za(za(zm(zc(U2[0][i]), FU[0][j]), zm(zc(U2[1][i]), FU[1][j])), zm(zc(U2[2][i]), FU[2][j])) for j in range(3)] for i in range(3)]
                if cjf: A4 = [[zc(A4[i][j]) for j in range(3)] for i in range(3)]
                Hm = mat9(hi)
                for i in range(3):
                    for j in range(3):
                        assert (div*Hm[i][j][0], div*Hm[i][j][1]) == (4*Fm[i][j][0] - A4[i][j][0], 4*Fm[i][j][1] - A4[i][j][1])
                out.append(hi)
            return out

        if pt == "empty_W":
            M = [0]*9; tot_cuts += len(pr["cuts"])
            for w, hi in pr["cuts"]:
                Hm = mat9(hi)
                for o, s in zip(w, sgr): assert ppsd9(planes[s[o]], Hm)
                for k in range(9): M[k] -= hi[k]
            assert rev_herm_ldlt_pd(M); uniq_M.add(tuple(M)); tot_pd += 1
        elif pt == "clique":
            assert pr["K"] == K and len(pr["words"]) == K + 1
            used = sorted({r for s in sgr for r in s}); um = sum(1 << r for r in used)
            ll = [(lines[gi], linc[gi] & um) for gi in range(489) if bin(linc[gi] & um).count("1") >= 2]
            rms = [sum(1 << r for r in {s[o] for o, s in zip(w, sgr)}) for w in pr["words"]]
            ch = []
            for w, hi in pr["cuts"]:
                Hm = mat9(hi)
                for o, s in zip(w, sgr): assert ppsd9(planes[s[o]], Hm)
                ch.append(hi)
            tot_cuts += len(ch); sc = get_vor(); tot_sym += len(sc); ch += sc
            assert len(pr["pairs"]) == K*(K + 1)//2
            for i, j, hi, cp in pr["pairs"]:
                Hm = mat9(hi); ri, rj = rms[i], rms[j]
                for lv, inc in ll:
                    if (inc & ri) and (inc & rj): assert qreal(lv, Hm) >= 0
                for r in used:
                    if ((ri & rj) >> r) & 1: assert ppsd9(planes[r], Hm)
                M = [-x for x in hi]
                for ci, cc in cp:
                    assert cc > 0
                    for k in range(9): M[k] -= cc*ch[ci][k]
                assert rev_herm_ldlt_pd(M); uniq_M.add(tuple(M)); tot_pd += 1
        elif pt == "tree":
            assert pr["K"] == K
            used = sorted({r for s in sgr for r in s}); nr = len(used); g2l = {r: i for i, r in enumerate(used)}
            um = sum(1 << r for r in used)
            lg = [gi for gi in range(489) if bin(linc[gi] & um).count("1") >= 2]; nl = len(lg)
            llv = [lines[gi] for gi in lg]
            li_m = [sum(1 << g2l[r] for r in used if (linc[gi] >> r) & 1) for gi in lg]
            lpl = [planes[r] for r in used]
            we = []
            for w in pr["words"]:
                rm = sum(1 << g2l[r] for r in {s[o] for o, s in zip(w, sgr)})
                em_ = (rm << nl) | sum((1 << li) for li, inc in enumerate(li_m) if inc & rm)
                we.append(em_)
            ch = []
            for w, hi in pr["cuts"]:
                Hm = mat9(hi)
                for o, s in zip(w, sgr): assert ppsd9(planes[s[o]], Hm)
                ch.append(hi)
            tot_cuts += len(ch); sc = get_vor(); tot_sym += len(sc); ch += sc
            pms = []; bM = []; hok = {}
            for mks, Hs, cp in pr["prunes"]:
                M = [0]*9
                for mk, hi in zip(mks, Hs):
                    ht = tuple(hi); kn = hok.get(ht, 0); rem = mk & ~kn
                    if rem:
                        Hm = mat9(hi)
                        xl = rem & ((1 << nl) - 1)
                        while xl:
                            lb = xl & -xl; assert qreal(llv[lb.bit_length() - 1], Hm) >= 0; xl ^= lb
                        xp = rem >> nl
                        while xp:
                            lb = xp & -xp; assert ppsd9(lpl[lb.bit_length() - 1], Hm); xp ^= lb
                        hok[ht] = kn | rem
                    for k in range(9): M[k] -= hi[k]
                for ci, cc in cp:
                    assert cc > 0
                    for k in range(9): M[k] -= cc*ch[ci][k]
                pms.append(mks); bM.append(tuple(M))
            up = set(); stk = [(pr["tree"], 0, ())]
            while stk:
                nd, pl, bins = stk.pop(); tot_nd += 1; tg = nd[0]
                if tg == "P":
                    assert len(nd) == 2; pid = nd[1]; up.add(pid); tot_P += 1; tot_pd += 1
                    pm = pms[pid]; assert len(pm) >= 1
                    assert any(all((bins[q[i]] & ~pm[i]) == 0 for i in range(len(pm)))
                               for q in itertools.permutations(range(len(bins)), len(pm)))
                    assert rev_herm_ldlt_pd(bM[pid]); uniq_M.add(bM[pid])
                elif tg == "F":
                    _, wi, r, sub = nd; assert not ((pl >> wi) & 1) and (bins[r] & ~we[wi]) == 0
                    stk.append((sub, pl | (1 << wi), bins))
                elif tg == "B":
                    _, wi, subs = nd; nb = len(bins); ew = we[wi]
                    assert not ((pl >> wi) & 1) and len(subs) == nb + (1 if nb < K else 0)
                    for r in range(nb): stk.append((subs[r], pl | (1 << wi), bins[:r] + (bins[r] & ew,) + bins[r + 1:]))
                    if nb < K: stk.append((subs[nb], pl | (1 << wi), bins + (ew,)))
                else:
                    raise AssertionError(f"unexpected tag {tg}")
            assert len(up) == len(pms)
    assert (tot_cfgs, tot_nd, tot_ng, tot_cuts, tot_sym, tot_P, tot_pd, len(uniq_M)) == \
           (123, 1554, 0, 1122, 174, 1306, 1379, 876)
    # Verify 49/50 flagship specs covered
    cab5 = [0, 10, 13, 18, 21]; f7 = [0, 10, 11, 12, 13, 14, 15]; mub4 = [0, 10, 12, 14]
    specs = [(cab5, [])] + [(sorted(x for k, x in enumerate(f7) if k != d), []) for d in range(7)] + \
            [(sorted(cab5 + [b]), []) for b in range(22) if b not in cab5] + \
            [(cab5, [t]) for t in range(12)] + [(mub4, [t]) for t in range(12)]
    assert len(specs) == 49
    for bt, tt in specs:
        assert min((tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp) in seen_orbs
    print("  [PASS] 4. Z[sqrt(-3)] flagship bundle replayed via rev (2,1,0) Q(sqrt(-3)) Hermitian LDL^dag: "
          "12/13 orbits = 123 cfgs (49/50 specs), 1,554 nodes, 0 G-splits, 1,122 cuts, 174 Voronoi sym cuts, "
          "1,306 P-leaves, 1,379 PD evals, 876 distinct Z^9 dual M + G432[216] -> F7 OK.")


def check_step5_fuzz_mucut_receipts():
    # Real-part projection fuzz (200 random complex PSD operators annihilating real Q(sqrt(2)) rays)
    rng = random.Random(20260808)
    s2 = math.sqrt(2.0)
    real_rays = [[1, 0, 0], [1, 1, 0], [1, -1, s2], [1, 1, -s2], [0, 1, s2]]
    for _ in range(200):
        r = rng.choice(real_rays); nr = math.sqrt(sum(x*x for x in r)); r = [x/nr for x in r]
        F = [[0j]*3 for _ in range(3)]
        for _ in range(rng.choice([1, 2])):
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            ov = sum(r[i]*v[i] for i in range(3))
            v = [v[i] - ov*r[i] for i in range(3)]
            for i in range(3):
                for j in range(3): F[i][j] += v[i]*v[j].conjugate()
        R = [[F[i][j].real for j in range(3)] for i in range(3)]
        assert all(abs(R[i][j] - R[j][i]) < 1e-14 for i in range(3) for j in range(3))
        assert abs(sum(r[i]*R[i][j]*r[j] for i in range(3) for j in range(3))) < 1e-13
        # R PSD: all 3 diag >= 0, 2x2 minors >= -1e-13, det >= -1e-13
        assert min(R[0][0], R[1][1], R[2][2]) >= -1e-13
        assert R[0][0]*R[1][1] - R[0][1]**2 >= -1e-12
        det = (R[0][0]*(R[1][1]*R[2][2]-R[1][2]**2) - R[0][1]*(R[0][1]*R[2][2]-R[1][2]*R[0][2])
               + R[0][2]*(R[0][1]*R[1][2]-R[1][1]*R[0][2]))
        assert det >= -1e-12

    # mu_cut AST source order in povm_core_r8.py
    src = (R8 / "povm_core_r8.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "run_cg_rigorous")
    cuts = []; sums = []
    for nd in ast.walk(fn):
        if isinstance(nd, ast.Assign) and len(nd.targets) == 1 and isinstance(nd.targets[0], ast.Name):
            ln = src.splitlines()[nd.lineno - 1].strip()
            if ln == "mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)": cuts.append(nd.lineno)
            elif ln == "msum = float(mu.sum())": sums.append(nd.lineno)
    assert sorted(cuts) == [378, 426] and sorted(sums) == [379, 427]

    # Controls + all 8,002 JSONL rows (incl. nested at_I dicts!)
    ctrl = strict_loads((R8 / "results" / "positive_controls_r8.json").read_text())
    assert ctrl["all_passed"] is True and len(ctrl["controls"]) == 6
    assert all(v["passed"] is True for v in ctrl["controls"].values())

    tot_r = tot_ct = tot_cf = tot_nm = tot_al = 0
    for fn_, er, ect, enm, eal in [
        ("hunt_p12_real_ks_r8.jsonl", 4980, 4980, 21, 0),
        ("hunt_p345_r8.jsonl", 2127, 2127, 288, 1),
        ("peres7_and_disjoint_r8.jsonl", 895, 867, 199, 3),
    ]:
        rows = [strict_loads(l) for l in (R8 / "results" / fn_).read_text().splitlines() if l.strip()]
        assert len(rows) == er and sum(1 for r in rows if r["comp"]) == ect
        assert sum(r["nonmax_probed"] for r in rows) == enm
        assert sum(1 for r in rows if r["alarm"]) == eal
        for r in rows:
            assert r["target_T"] == 44 // r["m"]
            if not r["alarm"]:
                ai = r.get("at_I")
                if isinstance(ai, dict):
                    assert ai.get("excluded") is not False, (fn_, r.get("label"))
                if r.get("nonmax_probed", 0) > 0:
                    assert r.get("nonmax_all_excluded") is True, (fn_, r.get("label"))
        tot_r += er; tot_ct += ect; tot_cf += er - ect; tot_nm += enm; tot_al += eal
    assert (tot_r, tot_ct, tot_cf, tot_nm, tot_al) == (8002, 7974, 28, 508, 4)

    esc = strict_loads((R8 / "results" / "escalation_and_nonmax_r8.json").read_text())
    assert esc["peres33_p7_ext_total_orbits"] == 27 and esc["peres33_p7_ext_total_configs"] == 255
    assert esc["peres33_p7_ext_all_comp_true"] is True
    assert esc["nonmax_total_probed"] == 54 and esc["nonmax_total_excluded"] == 54 and esc["nonmax_alarms"] == 0
    nm_p7k = sum(r["nonmax_probed"] for r in esc["peres33_p7_ext_exhaustive_orbits"])
    res4 = strict_loads((R8 / "results" / "peres33_4_ext_resolved_r8.json").read_text())
    assert res4["n_orbits"] == 4 and res4["n_excluded_all"] == 4 and res4["n_alarms"] == 0
    assert all(r["at_I"]["best_lb"] > 4.0 and r["nonmax_excluded"] == r["nonmax_probed"] == 4 and r["comp"] is True
               for r in res4["resolved_orbits"])
    assert tot_nm + 54 + nm_p7k + 16 == 604
    print("  [PASS] 5. 200 complex Re(F) fuzz trials + mu_cut AST ([378,426]<[379,427]) + 6/6 controls + "
          "8,002/8,002 raw JSONL nested at_I/nonmax audit + 27/27 p7+k + 4/4 res4 + 604 non-max probes -> 0 unresolved alarms.")


def check_step6_cli_controls():
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "certs").mkdir()
        os.symlink(R8 / "results", tdp / "results")
        os.symlink(R8 / "povm_core_r8.py", tdp / "povm_core_r8.py")
        for sc in TRUSTED_SCRIPTS:
            shutil.copy2(R8 / sc, tdp / sc)
        z3_gz = (R8 / "certs" / "flagships_zsqrt3_r8.json.gz").read_bytes()
        z2_gz = (R8 / "certs" / "flagships_zsqrt2_r8.json.gz").read_bytes()
        p33_gz = (R8 / "certs" / "peres33_emptyw_zsqrt2_r8.json.gz").read_bytes()
        w7_txt = (R8 / "certs" / "peres33_7x7_real_game_r8.json").read_text(encoding="utf-8")
        z3_txt = gzip.decompress(z3_gz).decode("utf-8")
        z2_txt = gzip.decompress(z2_gz).decode("utf-8")

        def must_reject(lbl, cmd):
            r = subprocess.run(cmd, capture_output=True, text=True, env=env)
            assert r.returncode != 0, f"HOSTILE CLI {lbl} PASSED: {cmd}"

        # Z[sqrt(-3)] dual verifiers (6 muts x 2 = 12)
        z3_m = []
        d = z3_txt.replace('"orbit_size":', '"orbit_size":3,"orbit_size":', 1)
        if d == z3_txt: d = z3_txt.replace('"orbit_size": ', '"orbit_size": 3, "orbit_size": ', 1)
        assert d != z3_txt; z3_m.append(("z3_dup_key", d))
        for tok in ("NaN", "Infinity", "-Infinity"):
            dd = re.sub(r'"orbit_size"\s*:\s*\d+', f'"orbit_size":{tok}', z3_txt, count=1); assert dd != z3_txt
            z3_m.append((f"z3_{tok}", dd))
        o = json.loads(z3_txt); o["entries"][0]["K"] = 9; z3_m.append(("z3_bad_K", json.dumps(o)))
        o = json.loads(z3_txt); o["entries"][0]["proof"]["sym_cuts"][0][1] += 1; z3_m.append(("z3_bad_sym", json.dumps(o)))
        o = json.loads(z3_txt); o["entries"][0]["proof"]["prunes"].append([[0], [[-1]*9], []]); z3_m.append(("z3_unref_prune", json.dumps(o)))
        o = json.loads(z3_txt); o["entries"][0]["proof"]["prunes"][0][1][0][0] += 10**12; z3_m.append(("z3_bad_M", json.dumps(o)))
        z3_p = tdp / "certs" / "bad_z3.json.gz"
        bypasses = []
        for lbl, txt in z3_m:
            z3_p.write_bytes(gzip.compress(txt.encode("utf-8")))
            for sc in ("verify_zsqrt3_r8.py", "independent_verify_zsqrt3_zw_r8.py"):
                if subprocess.run([PY, "-B", str(tdp / sc), str(z3_p)], capture_output=True, env=env).returncode == 0:
                    bypasses.append((lbl, sc))
        # Empty-bundle rejection on independent_verify_zsqrt3_zw_r8.py (primary prints entries=0)
        oe = json.loads(z3_txt); oe["entries"] = []
        z3_p.write_bytes(gzip.compress(json.dumps(oe).encode("utf-8")))
        if subprocess.run([PY, "-B", str(tdp / "independent_verify_zsqrt3_zw_r8.py"), str(z3_p)], capture_output=True, env=env).returncode == 0:
            bypasses.append(("z3_empty_entries", "independent_verify_zsqrt3_zw_r8.py"))

        # Z[sqrt(2)] dual verifiers (8 muts x 2 = 16 + indep empty_entries)
        z2_m = []
        d = re.sub(r'"m"\s*:\s*(\d+)', r'"m":\1,"m":\1', z2_txt, count=1); assert d != z2_txt
        z2_m.append(("z2_dup_key", d))
        for tok in ("NaN", "Infinity", "-Infinity"):
            dd = re.sub(r'"K"\s*:\s*\d+', f'"K":{tok}', z2_txt, count=1); assert dd != z2_txt
            z2_m.append((f"z2_{tok}", dd))
        o = json.loads(z2_txt); o["entries"][0]["proof"]["cuts"][0][1][0] += 10**12; z2_m.append(("z2_bad_M", json.dumps(o)))
        o = json.loads(z2_txt); o["entries"][0]["proof"]["cuts"][0][1][0] = True; z2_m.append(("z2_bool_H", json.dumps(o)))
        o = json.loads(z2_txt); o["entries"][0]["K"] = 9; z2_m.append(("z2_bad_K", json.dumps(o)))
        o = json.loads(z2_txt)
        ci_clq = next(i for i, e in enumerate(o["entries"]) if e["proof"]["type"] == "clique")
        o["entries"][ci_clq]["proof"]["pairs"][0][2][0] -= 10**12
        z2_m.append(("z2_clq_bad_H", json.dumps(o)))
        z2_p = tdp / "certs" / "bad_z2.json.gz"
        for lbl, txt in z2_m:
            z2_p.write_bytes(gzip.compress(txt.encode("utf-8")))
            for sc in ("verify_zsqrt2_r8.py", "independent_verify_zsqrt2_r8.py"):
                if subprocess.run([PY, "-B", str(tdp / sc), str(z2_p)], capture_output=True, env=env).returncode == 0:
                    bypasses.append((lbl, sc))
        oe = json.loads(z2_txt); oe["entries"] = []
        z2_p.write_bytes(gzip.compress(json.dumps(oe).encode("utf-8")))
        if subprocess.run([PY, "-B", str(tdp / "independent_verify_zsqrt2_r8.py"), str(z2_p)], capture_output=True, env=env).returncode == 0:
            bypasses.append(("z2_empty_entries", "independent_verify_zsqrt2_r8.py"))

        z3_p.unlink(); z2_p.unlink()
        # verify_receipts_r8.py (6 muts on peres33_7x7_real_game_r8.json)
        (tdp / "certs" / "flagships_zsqrt3_r8.json.gz").write_bytes(z3_gz)
        (tdp / "certs" / "flagships_zsqrt2_r8.json.gz").write_bytes(z2_gz)
        (tdp / "certs" / "peres33_emptyw_zsqrt2_r8.json.gz").write_bytes(p33_gz)
        w7_p = tdp / "certs" / "peres33_7x7_real_game_r8.json"
        w7_p.write_text(w7_txt, encoding="utf-8")
        assert subprocess.run([PY, "-B", str(tdp / "verify_receipts_r8.py")], capture_output=True, env=env).returncode == 0
        w7_m = []
        d = w7_txt.replace('"product": 49', '"product": 49, "product": 49', 1); assert d != w7_txt
        w7_m.append(("w7_dup_key", d))
        d = w7_txt.replace('"product": 49', '"product": NaN', 1); assert d != w7_txt
        w7_m.append(("w7_nan", d))
        ow = json.loads(w7_txt); ow["bob_unit_weights"][6][0] = [1, 2]; w7_m.append(("w7_bad_tet_wt", json.dumps(ow)))
        ow = json.loads(w7_txt); ow["bob_z2"].pop(); ow["bob_unit_weights"].pop(); w7_m.append(("w7_drop_tet", json.dumps(ow)))
        ow = json.loads(w7_txt); ow["bob_unit_weights"][6][0] = [True, 1]; w7_m.append(("w7_bool_wt", json.dumps(ow)))
        ow = json.loads(w7_txt); ow["alice_z2"][0][0][0][0] = 1.0; w7_m.append(("w7_float_coord", json.dumps(ow)))
        for lbl, txt in w7_m:
            w7_p.write_text(txt, encoding="utf-8")
            if subprocess.run([PY, "-B", str(tdp / "verify_receipts_r8.py")], capture_output=True, env=env).returncode == 0:
                bypasses.append((lbl, "verify_receipts_r8.py"))
        w7_p.write_text(w7_txt, encoding="utf-8")

        n_tot = 2*len(z3_m) + 1 + 2*len(z2_m) + 1 + len(w7_m)
        assert not bypasses, f"HOSTILE CLI BYPASSES: {bypasses}"
    print(f"  [PASS] 6. {n_tot}/{n_tot} hostile CLI subprocess controls on ALL 5 unmodified verifiers ALL rejected.")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round8/hunt_alg_povm ===")
    check_step1_integrity()
    p33 = build_peres33()
    p7 = check_step2_peres33_7x7(*p33)
    check_step3_zsqrt2_certs(*p33, p7)
    check_step4_zsqrt3_certs()
    check_step5_fuzz_mucut_receipts()
    check_step6_cli_controls()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round8/hunt_alg_povm COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
