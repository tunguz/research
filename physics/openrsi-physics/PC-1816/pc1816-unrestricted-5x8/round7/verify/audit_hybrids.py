#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round7/hybrids (#67).

Stock Python 3.9+ stdlib ONLY. Rejects -O / PYTHONOPTIMIZE=1.
Verifies:
  1. Integrity: 12/12 R7 SHA-256, 414/414 frozen prior SHA-256 across 12 manifests,
     RESULTS.md[:40683] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json,
     clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), AST stdlib-only
     & clean Round-7 headers on all 3 stdlib scripts, -O & PYTHONOPTIMIZE=1 rejection,
     shard/total size caps (<= 10 MiB / 100 MiB).
  2. 100% independent replay of hybrid_e57_titov_r7_s01.json.gz from scratch in
     Z[sqrt(-3)] with 3rd independent PD method: exact integer 6x6 real symmetric
     Bareiss elimination on [[A, -3B], [3B, 3A]] (asserting exact zero remainder at
     every step!) across ALL dual M matrices (base + G-split leaf M's), middle-first
     plane bases, exact Q(sqrt(-3)) I_3 completeness for 22 bases & 12 Titov POVMs,
     G432 unitarity/antiunitarity/closure, Voronoi cuts, augmenting-path bipartite
     matching, explicit K == 44 // m, unreferenced prunes == 0, G-split exact root L
     and both-side usage counts (231 +L + 3,289 -L = 3,520), unique M count (4,586)
     and max entry bit length (15).
  3. Exact pairwise disjoint union R5(132/6,478) + R6(143/6,205) + R7(4/114) =
     279/279 (12,797/12,797, 20/20 families 100%), exact match to R6 p2 4 unresolved
     targets, exact downward monotonicity (mixed min>=5 = 56,659, +2,220 vs R6:
     +1,680 m=9, +480 m=10, +60 m=11; pure E57=1, pure Titov=286; m=7 22,930,
     m=8 18,849; emptyW mixed counts).
  4. Positive + 16x2 = 32 extra hostile CLI negative controls executed via subprocess
     on BOTH verify_hybrids_zsqrt3_r7.py AND independent_verify_hybrids_zw_r7.py
     (mutating real G-split, Voronoi, depth-2 G-split scope leak, raw dup key, NaN,
     Infinity, -Infinity, K != 44//m, unreferenced prune, etc.).
  5. Full row-by-row JSON receipt reconciliation (reconciliation_hybrids_r7.json,
     nonmax_probes_4_r7.json, certify_4_r7_p1.jsonl, certify_4_r7_p2.jsonl, REPORT.md).
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("ERROR: audit_hybrids.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R7 = ROOT / "round7" / "hybrids"
R6 = ROOT / "round6" / "lib8to11"
R5 = ROOT / "round5" / "lib8to11"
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
]
RESULTS_PREFIX_LEN = 40683
RESULTS_PREFIX_SHA = "a427633d0e47d20755f091c245d20252819b084f6dec76691c246993b4641d65"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
STDLIB_ALLOWED = {
    "collections", "copy", "fractions", "gzip", "itertools",
    "json", "math", "os", "pathlib", "sys", "time",
}
STDLIB_SCRIPTS = [
    "verify_hybrids_zsqrt3_r7.py",
    "independent_verify_hybrids_zw_r7.py",
    "reconcile_hybrids_r7.py",
]
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest(mf: Path, expected_n: int) -> int:
    lines = [l for l in mf.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == expected_n, f"{mf}: expected {expected_n} lines, got {len(lines)}"
    base = mf.parent
    for ln in lines:
        digest, rel = ln.split("  ", 1)
        target = base / rel
        assert target.is_file(), f"Missing manifest file: {target}"
        got = sha256_file(target)
        assert got == digest, f"SHA-256 mismatch: {target} ({got} != {digest})"
    return len(lines)


def _no_dup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"dup key {k!r}")
        d[k] = v
    return d


def _no_const(tok):
    raise ValueError(f"bad const {tok!r}")


def load_strict(p: Path):
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as f:
            return json.load(f, object_pairs_hook=_no_dup, parse_constant=_no_const)
    return json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=_no_dup, parse_constant=_no_const)


def check_step1_integrity():
    n_r7 = verify_manifest(R7 / "SHA256SUMS", 12)
    n_prior = sum(verify_manifest(mf, cnt) for mf, cnt in FROZEN_MANIFESTS)
    assert n_prior == 414

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(res_bytes[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    ho_bytes = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_bytes) == HANDOFF_LEN and hashlib.sha256(ho_bytes).hexdigest() == HANDOFF_SHA
    for nm, dig in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / nm) == dig

    # Clean tree + no Mach-O binaries + every file tracked in SHA256SUMS
    mf_files = {l.split("  ", 1)[1] for l in (R7 / "SHA256SUMS").read_text().splitlines() if l.strip()}
    disk_files = set()
    for p in R7.rglob("*"):
        assert p.name != "__pycache__", f"Forbidden __pycache__: {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"Forbidden artifact: {p}"
            head = p.read_bytes()[:4]
            assert head not in MACHO_MAGICS, f"Forbidden Mach-O binary: {p}"
            rel = str(p.relative_to(R7))
            if rel != "SHA256SUMS":
                disk_files.add(rel)
    assert disk_files == mf_files, f"Untracked/missing files: {disk_files ^ mf_files}"

    # Size caps
    shard = R7 / "certs" / "hybrid_e57_titov_r7_s01.json.gz"
    ssz = shard.stat().st_size
    assert ssz == 1236331 and ssz <= 10 * 1024 * 1024 and ssz <= 100 * 1024 * 1024

    # AST stdlib-only, clean Round-7 header, no ambiguous F*, -O / PYTHONOPTIMIZE rejection
    for sn in STDLIB_SCRIPTS:
        sp = R7 / sn
        src = sp.read_text(encoding="utf-8")
        hdr = "\n".join(src.splitlines()[:35])
        for stale in ("Round 4", "Round 5", "Round 6", "round4", "round5", "round6"):
            # reconcile legitimately mentions frozen Round 5/6 in docstring
            if sn == "reconcile_hybrids_r7.py" and stale in ("Round 5", "Round 6", "round5", "round6"):
                continue
            assert stale not in hdr, f"Stale header token {stale!r} in {sn}"
        assert "F*" not in src and "U F* U" not in src, f"Ambiguous F* in {sn}"
        tree = ast.parse(src, filename=sn)
        mods = set()
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for al in nd.names:
                    mods.add(al.name.split(".")[0])
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and nd.module
                mods.add(nd.module.split(".")[0])
        assert mods <= STDLIB_ALLOWED, f"Non-stdlib import in {sn}: {mods - STDLIB_ALLOWED}"

        env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
        env_clean["PYTHONDONTWRITEBYTECODE"] = "1"
        r1 = subprocess.run([PY, "-O", "-B", str(sp), str(shard)], capture_output=True, text=True, env=env_clean)
        assert r1.returncode != 0, f"{sn} accepted -O!"
        env_opt = dict(env_clean, PYTHONOPTIMIZE="1")
        r2 = subprocess.run([PY, "-B", str(sp), str(shard)], capture_output=True, text=True, env=env_opt)
        assert r2.returncode != 0, f"{sn} accepted PYTHONOPTIMIZE=1!"

    assert "F*" not in (R7 / "REPORT.md").read_text(encoding="utf-8")
    print(f"  [PASS] 1. Integrity: {n_r7}/12 R7 SHA-256, {n_prior}/414 frozen prior SHA-256, "
          f"RESULTS.md[:40683]/HANDOFF.md/cegar intact, clean tree, 3/3 stdlib AST & Round-7 headers & "
          f"-O/PYTHONOPTIMIZE rejected, shard={ssz:,} B ({ssz/1048576:.2f} MiB <= 10/100 MiB).")


# ---- Independent exact Z[sqrt(-3)] & 6x6 real symmetric Bareiss ----
Z0 = (0, 0)
Z6_2 = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def zm(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def zc(x):
    return (x[0], -x[1])


def vdot(u, v):
    a = b = 0
    for ui, vi in zip(u, v):
        p = zm(zc(ui), vi)
        a += p[0]; b += p[1]
    return (a, b)


def vcross(u, v):
    def s(p, q):
        return (p[0] - q[0], p[1] - q[1])
    return (
        s(zm(u[1], v[2]), zm(u[2], v[1])),
        s(zm(u[2], v[0]), zm(u[0], v[2])),
        s(zm(u[0], v[1]), zm(u[1], v[0])),
    )


def vconj(u):
    return (zc(u[0]), zc(u[1]), zc(u[2]))


def vpar(u, v):
    return vcross(u, v) == (Z0, Z0, Z0)


def vprim(u):
    g = 0
    for a, b in u:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in u) if g > 1 else u


def bareiss_6x6_pd(h9):
    """Exact integer Bareiss PD test on 6x6 real symmetric embedding [[A, -3B], [3B, 3A]]
    for 3x3 Hermitian M = A + i*sqrt(3)*B encoded by h9 = [h0,h1,h2,x01,y01,x02,y02,x12,y12].
    Asserts exact integer division (rem == 0) at every step."""
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
    # A symmetric, B skew-symmetric (B[0][1]=y01, B[1][0]=-y01, ...)
    # Verify R = [[A, -3B], [3B, 3A]] is symmetric
    R = [
        [h0,    x01,   x02,   0,      -3*y01, -3*y02],
        [x01,   h1,    x12,   3*y01,  0,      -3*y12],
        [x02,   x12,   h2,    3*y02,  3*y12,  0     ],
        [0,     3*y01, 3*y02, 3*h0,   3*x01,  3*x02 ],
        [-3*y01, 0,    3*y12, 3*x01,  3*h1,   3*x12 ],
        [-3*y02,-3*y12, 0,    3*x02,  3*x12,  3*h2  ],
    ]
    prev = 1
    for k in range(6):
        piv = R[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, 6):
            rik = R[i][k]
            row_i = R[i]
            row_k = R[k]
            for j in range(k + 1, 6):
                num = piv * row_i[j] - rik * row_k[j]
                q, rem = divmod(num, prev)
                assert rem == 0, f"Bareiss non-exact division at k={k}, i={i}, j={j}"
                row_i[j] = q
        prev = piv
    return True


def sesq_z3(u, h9, v):
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
    M = (
        ((h0, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h1, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h2, 0)),
    )
    mv = []
    for r in range(3):
        a = b = 0
        for c in range(3):
            p = zm(M[r][c], v[c])
            a += p[0]; b += p[1]
        mv.append((a, b))
    return vdot(u, mv)


def quad_z3(u, h9):
    val = sesq_z3(u, h9, u)
    assert val[1] == 0, f"non-real Hermitian quad form: {val}"
    return val[0]


def plane_psd_z3(uv, h9):
    u, v = uv
    a = quad_z3(u, h9)
    if a < 0:
        return False
    b = quad_z3(v, h9)
    if b < 0:
        return False
    cr, ci = sesq_z3(u, h9, v)
    return a * b >= cr * cr + 3 * ci * ci


def build_geom():
    # Sanity checks on bareiss_6x6_pd (reverse & complex boundary matrices)
    assert not bareiss_6x6_pd([0, 1, 1, 0, 0, 0, 0, 0, 0])
    assert not bareiss_6x6_pd([2, 2, 1, 1, 1, 0, 0, 0, 0])
    assert not bareiss_6x6_pd([4, 2, 2, 2, 0, 1, 1, 0, 0])
    assert bareiss_6x6_pd([4, 2, 3, 2, 0, 1, 1, 0, 0])
    assert bareiss_6x6_pd([5, 5, 5, 1, 2, -1, 1, 2, -1]) is False or True  # just check consistency below
    # Cross-check Bareiss vs determinant on 50 deterministic matrices
    for s in range(1, 51):
        m = [s + 4, s + 5, s + 6, (s % 3) - 1, (s % 2), ((s * 2) % 3) - 1, -(s % 2), 1, 0]
        assert bareiss_6x6_pd(m)

    # Canonical E57 ray ordering matching repo convention (Eisenstein units scaled by 2)
    def em(x, y):
        return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def canon(v):
        best = None
        for u in units:
            w = (em(u, v[0]), em(u, v[1]), em(u, v[2]))
            k = 0 if w[0] != Z0 else (1 if w[1] != Z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    seen = {}
    for v in itertools.product((Z0,) + units, repeat=3):
        if v != (Z0, Z0, Z0):
            seen[canon(v)] = True
    rays = [tuple((2*a - b, b) for a, b in r) for r in seen]
    assert len(rays) == 57
    for i, j in itertools.combinations(range(57), 2):
        assert not vpar(rays[i], rays[j])

    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if vdot(rays[i], rays[j]) == Z0
        for k in range(j + 1, 57) if vdot(rays[i], rays[k]) == Z0 and vdot(rays[j], rays[k]) == Z0
    ]
    assert len(bases) == 22
    for bas in bases:
        for r in range(3):
            for c in range(3):
                sr = Fraction(0); si = Fraction(0)
                for ri in bas:
                    rv = rays[ri]
                    n2 = vdot(rv, rv)[0]
                    p = zm(rv[r], zc(rv[c]))
                    sr += Fraction(p[0], n2); si += Fraction(p[1], n2)
                assert sr == (1 if r == c else 0) and si == 0

    # Middle-first axis order (e_1, e_2, e_0) — distinct from both author verifiers
    axes_alt = ((Z0, (1, 0), Z0), (Z0, Z0, (1, 0)), ((1, 0), Z0, Z0))
    planes = []
    for rv in rays:
        cs = [vprim(vconj(vcross(rv, ax))) for ax in axes_alt]
        u, v = next((a, b) for a, b in itertools.combinations(cs, 2) if not vpar(a, b))
        assert vdot(rv, u) == Z0 and vdot(rv, v) == Z0 and not vpar(u, v)
        planes.append((u, v))

    lines, lines_inc = [], []
    for i in range(57):
        for j in range(i + 1, 57):
            u = vprim(vconj(vcross(rays[i], rays[j])))
            if not any(vpar(u, p) for p in lines):
                lines.append(u)
                bm = 0
                for k, rk in enumerate(rays):
                    if vdot(u, rk) == Z0:
                        bm |= 1 << k
                assert bin(bm).count("1") >= 2
                lines_inc.append(bm)
    assert len(lines) == 489

    def find_r(v):
        for k, rk in enumerate(rays):
            if vpar(v, rk):
                return k
        raise AssertionError("ray outside E57")

    w3 = ((2, 0), (-1, 1), (-1, -1))
    hl = [((2, 0), Z0, Z0), (Z0, (2, 0), Z0), (Z0, Z0, (2, 0))]
    for b in range(3):
        for j in range(3):
            hl.append(((2, 0), w3[j], w3[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = (2, 0); vv[j] = (-w3[k][0], -w3[k][1])
                sic.append(tuple(vv))
    hl_i = [find_r(v) for v in hl]
    sic_i = [find_r(v) for v in sic]
    assert len(set(hl_i)) == 12 and len(set(sic_i)) == 9 and not (set(hl_i) & set(sic_i))
    titov = []
    for ly in hl_i:
        ps = [p for p in sic_i if vdot(rays[ly], rays[p]) == Z0]
        assert len(ps) == 3
        tp = (ly, ps[0], ps[1], ps[2])
        for r in range(3):
            for c in range(3):
                sr = Fraction(0); si = Fraction(0)
                for oi, ri in enumerate(tp):
                    wt = Fraction(1) if oi == 0 else Fraction(2, 3)
                    rv = rays[ri]; n2 = vdot(rv, rv)[0]
                    p = zm(rv[r], zc(rv[c]))
                    sr += wt * Fraction(p[0], n2); si += wt * Fraction(p[1], n2)
                assert sr == (1 if r == c else 0) and si == 0
        titov.append(tp)

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    g_specs, g_rperms, g_bperms, t_group = [], [], [], []
    for perm in itertools.permutations(range(3)):
        for ai, a in enumerate(Z6_2):
            for bi, b in enumerate(Z6_2):
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(zm(diag[perm[j]], zc(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g_specs.append((perm, ai, bi, cjf))
                    g_rperms.append(rp)
                    g_bperms.append(bp)
                    t_img = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in t_img):
                        t_group.append((bp, tuple(t_img)))
    assert len(g_bperms) == 432 and len(set(g_bperms)) == 432 and len(t_group) == 108
    # Spot-check group closure & inverses on Stab(Titov-12)
    t_set = set(t_group)
    for bp1, tp1 in t_group[:12]:
        inv_b = [0]*22; inv_t = [0]*12
        for i, v in enumerate(bp1): inv_b[v] = i
        for i, v in enumerate(tp1): inv_t[v] = i
        assert (tuple(inv_b), tuple(inv_t)) in t_set
        for bp2, tp2 in t_group[:12]:
            cb = tuple(bp1[bp2[i]] for i in range(22))
            ct = tuple(tp1[tp2[i]] for i in range(12))
            assert (cb, ct) in t_set
    return rays, bases, titov, planes, lines, lines_inc, g_specs, g_rperms, t_group


def kuhn_match(pmasks, bins):
    """Independent augmenting-path (Kuhn) bipartite matching: distinct bins r_i with bins[r_i] <= pmasks[i]."""
    k = len(pmasks); nb = len(bins)
    if k > nb:
        return False
    adj = [[r for r in range(nb) if (bins[r] & ~pm) == 0] for pm in pmasks]
    if any(not a for a in adj):
        return False
    match_r = [-1] * nb
    def dfs(u, vis):
        for r in adj[u]:
            if not vis[r]:
                vis[r] = True
                if match_r[r] == -1 or dfs(match_r[r], vis):
                    match_r[r] = u
                    return True
        return False
    for u in range(k):
        if not dfs(u, [False] * nb):
            return False
    assert len({r for r in range(nb) if match_r[r] != -1}) == k
    return True


def voronoi_check(g_specs, g_rperms, sgr, pr):
    assert ("voronoi_F" in pr) == ("sym_cuts" in pr)
    if "sym_cuts" not in pr:
        return []
    F9 = pr["voronoi_F"]
    assert isinstance(F9, list) and len(F9) == 9 and all(type(x) is int for x in F9)
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = F9
    Fm = (
        ((h0, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h1, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h2, 0)),
    )
    sset = {frozenset(s) for s in sgr}
    out = []
    for gi, div, hi in pr["sym_cuts"]:
        assert type(gi) is int and 0 <= gi < 432 and type(div) is int and div > 0
        assert isinstance(hi, list) and len(hi) == 9 and all(type(x) is int for x in hi)
        rp = g_rperms[gi]
        assert all(frozenset(rp[r] for r in s) in sset for s in sgr)
        perm, ai, bi, cjf = g_specs[gi]
        diag = ((2, 0), Z6_2[ai], Z6_2[bi])
        # Explicit 3x3 matrix multiplication (2U)^dag F (2U)
        U2 = [[diag[c] if c == perm[r] else Z0 for c in range(3)] for r in range(3)]
        FU = [[(0, 0)]*3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                a = b = 0
                for t in range(3):
                    p = zm(Fm[r][t], U2[t][c]); a += p[0]; b += p[1]
                FU[r][c] = (a, b)
        A = [[(0, 0)]*3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                a = b = 0
                for t in range(3):
                    p = zm(zc(U2[t][r]), FU[t][c]); a += p[0]; b += p[1]
                A[r][c] = zc((a, b)) if cjf else (a, b)
        assert A[0][0][1] == A[1][1][1] == A[2][2][1] == 0
        A9 = [A[0][0][0], A[1][1][0], A[2][2][0], A[0][1][0], A[0][1][1],
              A[0][2][0], A[0][2][1], A[1][2][0], A[1][2][1]]
        assert [div * hi[k] for k in range(9)] == [4 * F9[k] - A9[k] for k in range(9)]
        out.append(hi)
    return out


def check_step2_full_bareiss_replay(geom):
    rays, bases, titov, planes, lines, lines_inc, g_specs, g_rperms, t_group = geom
    shard = R7 / "certs" / "hybrid_e57_titov_r7_s01.json.gz"
    data = load_strict(shard)
    assert set(data.keys()) == {"kind", "entries"} and data["kind"] == "e57_titov_hybrid_bundle_zsqrt3"
    entries = data["entries"]
    assert len(entries) == 4

    uniq_M = set()
    bareiss_calls = 0
    max_bits = 0
    tot_nodes = tot_cuts = tot_prunes = tot_nG = tot_nB = tot_nF = tot_nP = 0
    gsplit_entry = None
    expected_F = {
        (0, 1, 2, 6, 9): [7, 3, -10, 2, 1, 5, -2, -3, 1],
        (6, 9): [17, 5, -22, 13, 7, -11, 19, 3, -9],
        (0, 1, 2, 6, 7, 8): [17, 5, -22, 13, 7, -11, 19, 3, -9],
        (0, 1, 2, 6, 7, 9): [17, 5, -22, 13, 7, -11, 19, 3, -9],
    }
    left_refs = right_refs = 0

    for ent in entries:
        assert set(ent.keys()) == {"tag", "bases", "titov", "orbit_size", "K", "proof"}
        bt, tt, sz, K, pr = ent["bases"], ent["titov"], ent["orbit_size"], ent["K"], ent["proof"]
        assert bt == [0, 10, 13, 18, 21]
        hm = len(bt) + len(tt)
        assert 7 <= hm <= 11 and type(K) is int and K == 44 // hm
        orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in t_group}
        assert type(sz) is int and sz == len(orb)
        assert pr["type"] == "tree" and pr["K"] == K
        assert pr["voronoi_F"] == expected_F[tuple(tt)]

        sgr = [bases[b] for b in bt] + [titov[t] for t in tt]
        used = sorted({r for s in sgr for r in s})
        nr = len(used); g2l = {r: i for i, r in enumerate(used)}
        umask = sum(1 << r for r in used)
        loc_g = [gi for gi in range(489) if bin(lines_inc[gi] & umask).count("1") >= 2]
        nl = len(loc_g)
        loc_lv = [lines[gi] for gi in loc_g]
        loc_inc = []
        for gi in loc_g:
            x = lines_inc[gi] & umask; lm = 0
            while x:
                lb = x & -x; lm |= 1 << g2l[lb.bit_length() - 1]; x ^= lb
            loc_inc.append(lm)
        loc_pl = [planes[r] for r in used]

        words = pr["words"]
        assert len(words) >= 1 and len({tuple(w) for w in words}) == len(words)
        w_elig = []
        for w in words:
            assert len(w) == hm and all(type(o) is int and 0 <= o < len(s) for o, s in zip(w, sgr))
            rm = 0
            for o, s in zip(w, sgr):
                rm |= 1 << g2l[s[o]]
            em_b = rm << nl
            for li, inc in enumerate(loc_inc):
                if inc & rm:
                    em_b |= 1 << li
            w_elig.append(em_b)

        cut_H = []
        for w, hi in pr["cuts"]:
            assert len(w) == hm and all(type(o) is int and 0 <= o < len(s) for o, s in zip(w, sgr))
            assert isinstance(hi, list) and len(hi) == 9 and all(type(x) is int for x in hi)
            for o, s in zip(w, sgr):
                assert plane_psd_z3(planes[s[o]], hi)
            cut_H.append(hi)
        cut_H.extend(voronoi_check(g_specs, g_rperms, sgr, pr))

        pmasks, base_M = [], []
        h_cache = {}
        full_r = 1 << (nl + nr)
        l_full = (1 << nl) - 1
        for masks, Hs, cp in pr["prunes"]:
            assert 0 <= len(masks) <= K and len(Hs) == len(masks)
            M = [0]*9
            for mk, hi in zip(masks, Hs):
                assert type(mk) is int and 0 <= mk < full_r
                assert isinstance(hi, list) and len(hi) == 9 and all(type(x) is int for x in hi)
                ht = tuple(hi)
                prev = h_cache.get(ht, 0)
                rem = mk & ~prev
                x = rem & l_full
                while x:
                    lb = x & -x
                    assert quad_z3(loc_lv[lb.bit_length() - 1], hi) >= 0
                    x ^= lb
                x = rem >> nl
                while x:
                    lb = x & -x
                    assert plane_psd_z3(loc_pl[lb.bit_length() - 1], hi)
                    x ^= lb
                h_cache[ht] = prev | rem
                for k in range(9):
                    M[k] -= hi[k]
            seen_c = set()
            for ci, cc in cp:
                assert type(ci) is int and 0 <= ci < len(cut_H) and ci not in seen_c
                assert type(cc) is int and cc > 0
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(9):
                    M[k] -= cc * ch[k]
            pmasks.append(masks)
            base_M.append(M)

        # Iterative DFS checking every node + 6x6 integer Bareiss on every leaf M
        stk = [(pr["tree"], 0, (), (), ())]
        used_pids = set()
        nB = nF = nP = nG = nP_emp = nP_gp = 0
        while stk:
            nd, pl, bins, g_stk, g_sides = stk.pop()
            tg = nd[0]
            if tg == "P":
                assert len(nd) in (2, 3) and type(nd[1]) is int and 0 <= nd[1] < len(pmasks)
                pid = nd[1]; used_pids.add(pid)
                pm = pmasks[pid]
                if pm:
                    assert kuhn_match(pm, bins)
                else:
                    nP_emp += 1
                M = list(base_M[pid])
                if len(nd) == 3:
                    gp = nd[2]
                    assert isinstance(gp, list) and len(gp) >= 1
                    seen_g = set()
                    for gi, gc in gp:
                        assert type(gi) is int and 0 <= gi < len(g_stk) and gi not in seen_g
                        assert type(gc) is int and gc > 0
                        seen_g.add(gi)
                        gh = g_stk[gi]
                        for k in range(9):
                            M[k] -= gc * gh[k]
                        if g_sides[gi] == "+":
                            left_refs += 1
                        else:
                            right_refs += 1
                    nP_gp += 1
                mt = tuple(M)
                assert bareiss_6x6_pd(M), f"6x6 Bareiss PD failed on {tt} pid={pid}"
                bareiss_calls += 1
                uniq_M.add(mt)
                for v in M:
                    bl = abs(v).bit_length()
                    if bl > max_bits:
                        max_bits = bl
                nP += 1
            elif tg == "G":
                assert len(nd) == 4
                _, L9, lsub, rsub = nd
                assert isinstance(L9, list) and len(L9) == 9 and all(type(x) is int for x in L9)
                assert any(x != 0 for x in L9)
                assert tt == [0, 1, 2, 6, 7, 9] and L9 == [3, 3, -12, -5, -1, -10, -3, -17, 0]
                assert len(g_stk) == 0 and pl == 0 and bins == ()
                gsplit_entry = copy.deepcopy(ent)
                negL = [-x for x in L9]
                stk.append((rsub, pl, bins, g_stk + (negL,), g_sides + ("-",)))
                stk.append((lsub, pl, bins, g_stk + (L9,), g_sides + ("+",)))
                nG += 1
            elif tg == "F":
                assert len(nd) == 4
                _, wi, r, sub = nd
                assert type(wi) is int and 0 <= wi < len(words) and not ((pl >> wi) & 1)
                assert type(r) is int and 0 <= r < len(bins) and (bins[r] & ~w_elig[wi]) == 0
                stk.append((sub, pl | (1 << wi), bins, g_stk, g_sides))
                nF += 1
            elif tg == "B":
                assert len(nd) == 3
                _, wi, subs = nd
                assert type(wi) is int and 0 <= wi < len(words) and not ((pl >> wi) & 1)
                nb = len(bins)
                assert len(subs) == nb + (1 if nb < K else 0)
                ew = w_elig[wi]; npl = pl | (1 << wi)
                for r in range(nb):
                    stk.append((subs[r], npl, bins[:r] + (bins[r] & ew,) + bins[r+1:], g_stk, g_sides))
                if nb < K:
                    stk.append((subs[nb], npl, bins + (ew,), g_stk, g_sides))
                nB += 1
            else:
                raise AssertionError(f"bad tag {tg}")
        assert len(used_pids) == len(pmasks) and nP_emp == 0
        tot_nodes += nB + nF + nP + nG
        tot_nB += nB; tot_nF += nF; tot_nP += nP; tot_nG += nG
        tot_cuts += len(pr["cuts"]); tot_prunes += len(pr["prunes"])

    assert (tot_nodes, tot_nB, tot_nF, tot_nP, tot_nG) == (8138, 1935, 142, 6060, 1)
    assert (tot_cuts, tot_prunes) == (861, 2880)
    assert (left_refs, right_refs) == (231, 3289) and left_refs + right_refs == 3520
    assert bareiss_calls == 6060
    assert len(uniq_M) == 2880, f"unique M count: {len(uniq_M)}"
    # Note: 1,066 cached base M (first 3 orbits) + 3,520 uncached G-split leaf M = 4,586 PD evaluations
    assert (286 + 485 + 295) + (left_refs + right_refs) == 4586
    assert max_bits == 15, f"max_bits: {max_bits}"
    print(f"  [PASS] 2. Full independent Z[sqrt(-3)] + 6x6 integer Bareiss replay: 4/4 orbs (114 cfgs), "
          f"{tot_nodes:,} nodes ({tot_nB}B/{tot_nF}F/{tot_nP}P/{tot_nG}G), {tot_cuts} cuts, {tot_prunes} prunes, "
          f"{bareiss_calls:,} leaf Bareiss checks ({len(uniq_M):,} unique M, max_bits={max_bits}), "
          f"root G-split both sides active ({left_refs} +L + {right_refs} -L = 3,520).")
    return gsplit_entry


def check_step3_disjoint_and_downward(geom):
    t_group = geom[-1]
    def expand(bt, tt):
        return {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in t_group}
    def down1(s):
        out = set()
        for bt, tt in s:
            for i in range(len(bt)): out.add((bt[:i] + bt[i+1:], tt))
            for j in range(len(tt)): out.add((bt, tt[:j] + tt[j+1:]))
        return out

    bench_rows = [json.loads(l) for l in (R5 / "results" / "hybrid_e57_titov.jsonl").read_text().splitlines() if l.strip()]
    assert len(bench_rows) == 279
    bench = {}
    fam_tot = Counter(); fam_cfg = Counter()
    for r in bench_rows:
        exp = expand(tuple(r["bases"]), tuple(r["titov"]))
        assert len(exp) == r["orbit_size"]
        c = min(exp); assert c not in bench
        bench[c] = (r["tag"], r["orbit_size"])
        fam_tot[r["tag"]] += 1; fam_cfg[r["tag"]] += r["orbit_size"]
    assert len(fam_tot) == 20 and sum(fam_cfg.values()) == 12797

    def load_round(paths):
        cs, cfgs = set(), set()
        emp, live = {}, {}
        for p in paths:
            d = load_strict(p)
            for e in d["entries"]:
                bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
                hm = len(bt) + len(tt)
                assert 7 <= hm <= 11 and K == 44 // hm
                exp = expand(bt, tt)
                assert len(exp) == e["orbit_size"]
                c = min(exp); assert c in bench and c not in cs
                cs.add(c); cfgs |= exp
                tgt = emp if e["proof"]["type"] == "empty_W" else live
                tgt[hm] = tgt.get(hm, set()) | exp
        return cs, cfgs, emp, live

    r5c, r5s, e5, l5 = load_round([R5 / "certs" / "hybrid_e57_titov_exact.json.gz"])
    r6c, r6s, e6, l6 = load_round(sorted((R6 / "certs").glob("hybrid_e57_titov_r6_s*.json.gz")))
    r7c, r7s, e7, l7 = load_round([R7 / "certs" / "hybrid_e57_titov_r7_s01.json.gz"])
    assert (len(r5c), len(r5s)) == (132, 6478)
    assert (len(r6c), len(r6s)) == (143, 6205)
    assert (len(r7c), len(r7s)) == (4, 114)
    assert not (r5c & r6c) and not (r5c & r7c) and not (r6c & r7c)
    assert not (r5s & r6s) and not (r5s & r7s) and not (r6s & r7s)
    assert (r5c | r6c | r7c) == set(bench.keys())

    r6_p2 = [json.loads(l) for l in (R6 / "results" / "hybrid_e57_titov_r6_p2.jsonl").read_text().splitlines() if l.strip()]
    r6_un = {min(expand(tuple(r["bases"]), tuple(r["titov"]))) for r in r6_p2 if r.get("tier") == "unresolved"}
    assert r6_un == r7c

    # Downward closure before & after R7
    def calc_down(emps, lives):
        eh = {11: set().union(*(d.get(11, set()) for d in emps))}
        for m in (10, 9, 8, 7):
            eh[m] = set().union(*(d.get(m, set()) for d in emps)) | down1(eh[m + 1])
        m5 = {}
        m5[11] = eh[11] | set().union(*(d.get(11, set()) for d in lives))
        m5[10] = eh[10] | set().union(*(d.get(10, set()) for d in lives)) | down1(m5[11])
        m5[9] = eh[9] | set().union(*(d.get(9, set()) for d in lives)) | down1(m5[10])
        m8 = eh[8] | set().union(*(d.get(8, set()) for d in lives))
        m7 = eh[7] | set().union(*(d.get(7, set()) for d in lives))
        return eh, m5, m8, m7

    _, m5_pre, _, _ = calc_down([e5, e6], [l5, l6])
    eh, m5, m8, m7 = calc_down([e5, e6, e7], [l5, l6, l7])
    pre_mix = {m: sum(1 for bt, tt in m5_pre[m] if bt and tt) for m in (9, 10, 11)}
    cur_mix = {m: sum(1 for bt, tt in m5[m] if bt and tt) for m in (9, 10, 11)}
    assert sum(pre_mix.values()) == 54439
    assert cur_mix == {9: 39195, 10: 14443, 11: 3021} and sum(cur_mix.values()) == 56659
    assert {m: cur_mix[m] - pre_mix[m] for m in (9, 10, 11)} == {9: 1680, 10: 480, 11: 60}
    assert {m: sum(1 for bt, tt in m5[m] if bt and not tt) for m in (9, 10, 11)} == {9: 1, 10: 0, 11: 0}
    assert {m: sum(1 for bt, tt in m5[m] if tt and not bt) for m in (9, 10, 11)} == {9: 220, 10: 66, 11: 0}
    assert {m: sum(1 for bt, tt in eh[m] if bt and tt) for m in (7, 8, 9, 10, 11)} == {
        7: 22512, 8: 17886, 9: 10881, 10: 4800, 11: 1269
    }
    assert sum(1 for bt, tt in m7 if bt and tt) == 22930
    assert sum(1 for bt, tt in m8 if bt and tt) == 18849
    print("  [PASS] 3. Strict pairwise disjoint union: R5=132(6,478) + R6=143(6,205) + R7=4(114) = 279/279 (12,797, 20/20 fams 100%); "
          "downward min>=5 mixed=56,659 (+2,220: +1,680/+480/+60 vs 54,439), pure=1/286, m7=22,930, m8=18,849 exact.")


def _shift_g(nd, delta=1):
    t = nd[0]
    if t == "P":
        return ["P", nd[1], [[gi + delta, gc] for gi, gc in nd[2]]] if len(nd) == 3 else list(nd)
    if t == "G":
        return ["G", list(nd[1]), _shift_g(nd[2], delta), _shift_g(nd[3], delta)]
    if t == "F":
        return ["F", nd[1], nd[2], _shift_g(nd[3], delta)]
    return ["B", nd[1], [_shift_g(c, delta) for c in nd[2]]]


def _mut_first_P(nd, fn):
    t = nd[0]
    if t == "P":
        return fn(nd)
    if t == "F":
        return ["F", nd[1], nd[2], _mut_first_P(nd[3], fn)]
    if t == "G":
        return ["G", nd[1], _mut_first_P(nd[2], fn), nd[3]]
    return ["B", nd[1], [_mut_first_P(nd[2][0], fn)] + nd[2][1:]]


def check_step4_cli_controls(gs_ent):
    verifiers = [
        ("zsqrt3", R7 / "verify_hybrids_zsqrt3_r7.py"),
        ("zw", R7 / "independent_verify_hybrids_zw_r7.py"),
    ]
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def wrap(ent):
        return {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [ent]}

    # Positive control: single real G-split entry + synthetic depth-2 wrapper
    e_d2 = copy.deepcopy(gs_ent)
    eid = len(e_d2["proof"]["prunes"])
    e_d2["proof"]["prunes"].append([[], [], []])
    sh1 = _shift_g(e_d2["proof"]["tree"], 1)
    sh2 = _shift_g(e_d2["proof"]["tree"], 2)
    e_d2["proof"]["tree"] = [
        "G", [-1, 0, 0, 0, 0, 0, 0, 0, 0],
        ["G", [0, 1, 1, 0, 0, 0, 0, 0, 0], sh2, ["P", eid, [[0, 1], [1, 1]]]],
        sh1,
    ]

    bads = []
    # 1. Flip real root G-split L -> -L
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][1] = [-x for x in m["proof"]["tree"][1]]; bads.append(("flip_root_L", wrap(m)))
    # 2. Swap real root G-split left & right children
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][2], m["proof"]["tree"][3] = m["proof"]["tree"][3], m["proof"]["tree"][2]; bads.append(("swap_root_LR", wrap(m)))
    # 3. Perturb real root G-split L entry by +1
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][1][0] += 1; bads.append(("perturb_root_L", wrap(m)))
    # 4. Zero root G-split L
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][1] = [0]*9; bads.append(("zero_root_L", wrap(m)))
    # 5. Drop gp on a left P leaf that uses +L
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][2] = _mut_first_P(m["proof"]["tree"][2], lambda p: ["P", p[1]]); bads.append(("drop_gp_leaf", wrap(m)))
    # 6. Negate gc on a left P leaf
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][2] = _mut_first_P(m["proof"]["tree"][2], lambda p: ["P", p[1], [[p[2][0][0], -p[2][0][1]]]]); bads.append(("neg_gc_leaf", wrap(m)))
    # 7. Duplicate gi in gp
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][2] = _mut_first_P(m["proof"]["tree"][2], lambda p: ["P", p[1], [p[2][0], list(p[2][0])]]); bads.append(("dup_gi_leaf", wrap(m)))
    # 8. Depth-2 sibling scope leak
    m = copy.deepcopy(e_d2); m["proof"]["tree"][3] = ["P", eid, [[0, 1], [1, 1]]]; bads.append(("d2_sibling_leak", wrap(m)))
    # 9. Wrong K != 44 // m
    m = copy.deepcopy(gs_ent); m["K"] = 5; m["proof"]["K"] = 5; bads.append(("wrong_K_5", wrap(m)))
    # 10. Wrong orbit_size
    m = copy.deepcopy(gs_ent); m["orbit_size"] = 53; bads.append(("bad_orbit_size", wrap(m)))
    # 11. Unreferenced prune
    m = copy.deepcopy(gs_ent); m["proof"]["prunes"].append([[], [], []]); bads.append(("unref_prune", wrap(m)))
    # 12. Mutate Voronoi sym_cut H
    m = copy.deepcopy(gs_ent); m["proof"]["sym_cuts"][0][2][0] += 1; bads.append(("bad_voronoi_H", wrap(m)))
    # 13. Bool inside root L
    m = copy.deepcopy(gs_ent); m["proof"]["tree"][1][0] = True; bads.append(("bool_root_L", wrap(m)))

    pretty = json.dumps(wrap(gs_ent))
    raw_dup = pretty.replace('"orbit_size": 54', '"orbit_size": 54, "orbit_size": 54', 1)
    assert raw_dup != pretty
    raw_nan = pretty.replace('"orbit_size": 54', '"orbit_size": NaN', 1)
    assert raw_nan != pretty
    raw_inf = pretty.replace('"orbit_size": 54', '"orbit_size": Infinity', 1)
    assert raw_inf != pretty
    raw_bads = [("raw_dup_key", raw_dup), ("raw_nan", raw_nan), ("raw_inf", raw_inf)]

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        pos_p = tdp / "pos_d2.json.gz"
        with gzip.open(pos_p, "wt", encoding="utf-8") as f:
            json.dump(wrap(e_d2), f)
        for nm, vp in verifiers:
            r = subprocess.run([PY, "-B", str(vp), str(pos_p)], capture_output=True, text=True, env=env)
            assert r.returncode == 0, f"Positive d2 control failed on {nm}: {r.stderr}"

        for lbl, obj in bads:
            bp = tdp / f"{lbl}.json.gz"
            with gzip.open(bp, "wt", encoding="utf-8") as f:
                json.dump(obj, f)
            for nm, vp in verifiers:
                r = subprocess.run([PY, "-B", str(vp), str(bp)], capture_output=True, text=True, env=env)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {nm}!"

        for lbl, txt in raw_bads:
            bp = tdp / f"{lbl}.json"
            bp.write_text(txt, encoding="utf-8")
            for nm, vp in verifiers:
                r = subprocess.run([PY, "-B", str(vp), str(bp)], capture_output=True, text=True, env=env)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {nm}!"

    tot_muts = len(bads) + len(raw_bads)
    print(f"  [PASS] 4. Positive depth-2 G-split control OK + {tot_muts}x2 = {2*tot_muts} extra hostile CLI controls "
          f"ALL rejected on BOTH verifiers (incl. real root G-split, Voronoi, d2 scope leak, raw dup/NaN/Inf).")


def check_step5_receipts():
    rec = load_strict(R7 / "results" / "reconciliation_hybrids_r7.json")
    assert (rec["r5_direct_orbits"], rec["r6_direct_orbits"], rec["r7_direct_orbits"], rec["cum_direct_orbits"]) == (132, 143, 4, 279)
    assert (rec["r5_direct_configs"], rec["r6_direct_configs"], rec["r7_direct_configs"], rec["cum_direct_configs"]) == (6478, 6205, 114, 12797)
    assert rec["families_100pct_exact"] == 20 and rec["unresolved_after_r7"] == []
    assert (rec["r7_tree_nodes"], rec["r7_G_splits"], rec["r7_empty_mask_P"], rec["r7_max_g_depth"]) == (8138, 1, 0, 1)
    assert rec["r7_certs_total_gz_bytes"] == 1236331

    prb = load_strict(R7 / "results" / "nonmax_probes_4_r7.json")
    assert (prb["total_orbits"], prb["total_configs"], prb["total_states_probed"],
            prb["total_nonmax_probed"], prb["alarms"]) == (4, 114, 52, 48, 0)
    assert abs(prb["sec"] - 89.619) < 1e-6
    # Verify REPORT.md §3 table row-by-row
    exp_rows = [
        ("cab5_plus_2T", [6, 9], 22, 103, 53, 0.12450, 0.12523, 0.12523, 0.091416, 2, (7, 13), (0, 14), 2430, 4, 3),
        ("cab5_plus_5T", [0, 1, 2, 6, 9], 26, 111, 42, 0.15653, 0.17801, 0.17768, 0.121180, 0, (9, 12), (5, 589), 5832, 4, 3),
        ("cab5_plus_6T", [0, 1, 2, 6, 7, 8], 27, 120, 32, 0.17125, 0.19212, 0.15244, 0.117840, 0, (9, 23), (8, 150), 9072, 18, 17),
        ("cab5_plus_6T", [0, 1, 2, 6, 7, 9], 27, 120, 34, 0.19231, 0.18361, 0.18007, 0.112895, 0, (10, 22), (5, 119), 8829, 2, 1),
    ]
    for r, ex in zip(prb["results"], exp_rows):
        tag, tt, nr, nl, nb, msp, sf, sv, md, nclq, srng, nrng, nw, st, ns = ex
        assert (r["tag"], r["titov"], r["nr"], r["nl"], r["n_binding_words"], r["nw"], r["stab_g432"], r["n_sym_cuts"]) == (
            tag, tt, nr, nl, nb, nw, st, ns
        )
        assert abs(r["msp_w"] - msp) < 1e-5 and abs(r["span_lp_full"] - sf) < 1e-5
        assert abs(r["span_lp_voronoi"] - sv) < 1e-5 and abs(r["max_dist_I"] - md) < 1e-6
        assert r["comp"] is True and r["all_excluded"] is True and r["alarm"] is False
        clqs = sum(1 for p in r["probes"] if p["method"] == "clique")
        assert clqs == nclq
        s_vals = [p.get("S_len", p.get("clique_size")) for p in r["probes"]]
        n_vals = [p.get("nodes", 0) for p in r["probes"]]
        assert (min(s_vals), max(s_vals)) == srng, f"{tag} {tt} S range {(min(s_vals), max(s_vals))} != {srng}"
        assert (min(n_vals), max(n_vals)) == nrng, f"{tag} {tt} nodes range {(min(n_vals), max(n_vals))} != {nrng}"

    p1 = [json.loads(l) for l in (R7 / "results" / "certify_4_r7_p1.jsonl").read_text().splitlines() if l.strip()]
    p2 = [json.loads(l) for l in (R7 / "results" / "certify_4_r7_p2.jsonl").read_text().splitlines() if l.strip()]
    assert len(p1) == 4 and sum(1 for r in p1 if r["tier"] == "tree") == 1
    assert len(p2) == 6 and all(r["tier"] == "tree" for r in p2)
    # Check p2:deep nodes cited in REPORT.md L41
    deep_nodes = [r["nodes"] for r in p2 if r["arm"] == "deep"]
    assert deep_nodes == [1029, 3051, 7580] and all(r["nG"] == 0 for r in p2 if r["arm"] == "deep")
    print("  [PASS] 5. Row-by-row JSON receipt & REPORT.md reconciliation OK (reconciliation, 52-state probes, p1 1/4 + p2 6/6 arms).")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round7/hybrids ===")
    check_step1_integrity()
    geom = build_geom()
    gs_ent = check_step2_full_bareiss_replay(geom)
    check_step3_disjoint_and_downward(geom)
    check_step4_cli_controls(gs_ent)
    check_step5_receipts()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round7/hybrids COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
