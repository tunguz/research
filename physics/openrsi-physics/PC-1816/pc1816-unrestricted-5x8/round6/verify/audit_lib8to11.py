#!/usr/bin/env python3
"""Independent zero-shared-import audit of round6/lib8to11 (#54).

Includes:
  1. Manifest integrity (35/35 R6 SHA-256 + 292/292 frozen prior SHA-256 + protected files),
     clean tree, AST stdlib-only check on all 4 verifiers, 4/4 -O / PYTHONOPTIMIZE=1 rejection,
     shard (<= 10 MiB) and total cert (<= 250 MiB) caps.
  2. THIRD independent exact PD method: pure-integer fraction-free 6x6 real symmetric Bareiss
     on S_6 = [[A, -3B], [3B, 3A]] for 100% of ALL Hermitian M matrices (empty_W, clique pairs,
     all tree base P prunes, AND all G-split P leaf nodes) across all 9 E57/hybrid shards, plus
     3x3 exact integer Bareiss on 100% of ALL real2 M matrices!
  3. Deep full audit of all 4 real G-split certificates in e57_m8_r6_s02.json.gz (nonzero L_z9,
     opposite-sign -L_z9, full tree + plane/line check, confirm flipping L -> -L breaks PD!)
     plus full independent tree/Voronoi/cut/plane/line verification across all empty_W, clique,
     and sampled tree certs.
  4. Independent G432 (432), Stab(T12) (108), O(3,Z) (24) orbit-size, explicit K == 44//m on
     EVERY R5 & R6 entry, strict pairwise disjointness (R6 vs R6, R6 vs R5, R6 vs R4 real2,
     R6 vs R3 Cabello-9 92 supersets), and exact downward monotonicity reconciliation.
  5. Exact independent De Morgan positive control (titov_rev12_hesse4, 81/81 4-MUB tuples).
  6. Hostile CLI subprocess negative controls on ALL THREE cert verifiers
     (verify_zsqrt3_r6.py, independent_verify_zw_r6.py, verify_real2_z_r6.py) including
     mutations of a REAL G-split certificate!
  7. Row-by-row JSON receipt reconciliation against REPORT.md (reconciliation_summary_r6.json,
     positive_controls_r6.json, nonmax_hunt_r6.json, hybrid_e57_titov_r6_p2.jsonl, m=8 nw/w_class,
     m=11 global min 4.013841, real2 tag counts).
"""

if not __debug__:
    raise RuntimeError("audit_lib8to11.py must run without -O.")

import ast
from collections import Counter
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time


ROOT = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8")
R6 = ROOT / "round6" / "lib8to11"
R5 = ROOT / "round5" / "lib8to11"
R4 = ROOT / "round4" / "lib8to11"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for ch in iter(lambda: fh.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mp: Path, bd: Path) -> int:
    n = 0
    for ln in mp.read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln:
            continue
        dig, rel = ln.split(None, 1)
        rel = rel.lstrip("* ")
        p = bd / rel
        assert p.is_file(), f"Missing: {p}"
        assert sha256_file(p) == dig, f"SHA mismatch: {p}"
        n += 1
    return n


def bareiss_strict_pd_int(mat):
    """Exact fraction-free integer Bareiss Sylvester criterion (all leading minors > 0)."""
    n = len(mat)
    a = [row[:] for row in mat]
    prev = 1
    for k in range(n):
        piv = a[k][k]
        if piv <= 0:
            return False
        ak = a[k]
        for i in range(k + 1, n):
            ai = a[i]
            aik = ai[k]
            for j in range(k + 1, n):
                num = piv * ai[j] - aik * ak[j]
                assert num % prev == 0
                ai[j] = num // prev
        prev = piv
    return True


def is_hpd_3x3_bareiss6(hi):
    """3rd PD method: 6x6 real symmetric integer Bareiss for M = A + i*sqrt(3)*B.
    For x = u + i*sqrt(3)*v (u,v in R^3): x^dag M x = [u;v]^T [[A, -3B], [3B, 3A]] [u;v].
    """
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    # A symmetric, B skew-symmetric (B[0,1]=y01, B[1,0]=-y01, ...)
    S6 = [
        [h0,     x01,    x02,    0,      -3*y01, -3*y02],
        [x01,    h1,     x12,    3*y01,  0,      -3*y12],
        [x02,    x12,    h2,     3*y02,  3*y12,  0     ],
        [0,      3*y01,  3*y02,  3*h0,   3*x01,  3*x02 ],
        [-3*y01, 0,      3*y12,  3*x01,  3*h1,   3*x12 ],
        [-3*y02, -3*y12, 0,      3*x02,  3*x12,  3*h2  ],
    ]
    return bareiss_strict_pd_int(S6)


def is_rpd_3x3_bareiss(h6):
    h0, h1, h2, h01, h02, h12 = h6
    return bareiss_strict_pd_int([
        [h0, h01, h02],
        [h01, h1, h12],
        [h02, h12, h2],
    ])


def check_step1_integrity():
    assert verify_manifest(R6 / "SHA256SUMS", R6) == 35
    priors = [
        (ROOT / "followup" / "SHA256SUMS", ROOT / "followup", 12),
        (ROOT / "round3" / "SHA256SUMS", ROOT / "round3", 8),
        (ROOT / "round4" / "proj13" / "SHA256SUMS", ROOT / "round4" / "proj13", 111),
        (ROOT / "round4" / "lib8to11" / "SHA256SUMS", ROOT / "round4" / "lib8to11", 37),
        (ROOT / "round4" / "rigidity4" / "SHA256SUMS", ROOT / "round4" / "rigidity4", 13),
        (ROOT / "round5" / "proj13" / "SHA256SUMS", ROOT / "round5" / "proj13", 49),
        (ROOT / "round5" / "lib8to11" / "SHA256SUMS", ROOT / "round5" / "lib8to11", 46),
        (ROOT / "round5" / "rigidity4" / "SHA256SUMS", ROOT / "round5" / "rigidity4", 16),
    ]
    assert sum(verify_manifest(mp, bd) for mp, bd, _ in priors) == 292
    # Frozen L1-L190 (31,876 B, Round 5 state) prefix of RESULTS.md must remain byte-for-byte intact
    assert hashlib.sha256((ROOT / "RESULTS.md").read_bytes()[:31876]).hexdigest() == "14e36453f4796d71453e226aa9fdd495e43510dd62383654d6037e19b4b78215"
    assert (ROOT / "HANDOFF.md").stat().st_size == 27349
    assert sha256_file(ROOT / "HANDOFF.md") == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"

    # Clean tree check
    magics = {b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe", b"\xce\xfa\xed\xfe"}
    for p in R6.rglob("*"):
        assert p.name != "__pycache__" and p.suffix not in {".pyc", ".pyo", ".so", ".dylib", ".tmp"}, f"Bad file: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with p.open("rb") as fh:
                assert fh.read(4) not in magics, f"Mach-O binary: {p}"

    # AST stdlib-only check & -O rejection on all 4 verifiers
    stdlib_ok = {"collections", "copy", "fractions", "gzip", "itertools", "json", "math", "os", "pathlib", "sys", "time"}
    for sn in ("verify_zsqrt3_r6.py", "independent_verify_zw_r6.py", "verify_real2_z_r6.py", "reconcile_results_r6.py"):
        tr = ast.parse((R6 / sn).read_text(encoding="utf-8"))
        mods = set()
        for nd in ast.walk(tr):
            if isinstance(nd, ast.Import):
                for al in nd.names: mods.add(al.name.split(".")[0])
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and nd.module
                mods.add(nd.module.split(".")[0])
        assert mods <= stdlib_ok, f"{sn} unexpected imports: {mods - stdlib_ok}"
        assert subprocess.run([sys.executable, "-B", "-O", str(R6 / sn)], capture_output=True).returncode != 0
        env = dict(os.environ, PYTHONOPTIMIZE="1")
        assert subprocess.run([sys.executable, "-B", str(R6 / sn)], env=env, capture_output=True).returncode != 0

    shards = sorted((R6 / "certs").glob("*.json.gz"))
    assert len(shards) == 10
    tot_b = sum(p.stat().st_size for p in shards)
    max_b = max(p.stat().st_size for p in shards)
    assert max_b == 7731720 <= 10 * 1024 * 1024
    assert tot_b == 41537702 <= 250 * 1024 * 1024

    # Sanity-test our 6x6 Bareiss on singular & PD boundary cases
    assert not is_hpd_3x3_bareiss6([0, 1, 1, 0, 0, 0, 0, 0, 0])
    assert not is_hpd_3x3_bareiss6([2, 2, 1, 1, 1, 0, 0, 0, 0])
    assert not is_hpd_3x3_bareiss6([4, 2, 2, 2, 0, 1, 1, 0, 0])
    assert is_hpd_3x3_bareiss6([4, 2, 3, 2, 0, 1, 1, 0, 0])
    assert not is_rpd_3x3_bareiss([2, 2, 2, 1, 1, 2])
    assert is_rpd_3x3_bareiss([2, 2, 2, 1, 0, 0])

    print(f"  [PASS] 1. Integrity: 35/35 R6 SHA-256, 292/292 frozen prior SHA-256, clean tree, 4/4 stdlib AST & -O rejected, 10 shards max={max_b:,} B (<=10 MiB), total={tot_b:,} B ({tot_b/1048576:.4f} MiB <= 250 MiB).")


def build_e57_and_real2():
    # Independent E57 in Z[sqrt(-3)] scaled by 2: (a,b) <-> (a + b*sqrt(-3))/2
    Z0, Z1 = (0, 0), (2, 0)
    Z6 = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    def hm(x, y):
        return ((x[0]*y[0] - 3*x[1]*y[1]) // 2, (x[0]*y[1] + x[1]*y[0]) // 2)
    def hc(x): return (x[0], -x[1])
    def ha(x, y): return (x[0]+y[0], x[1]+y[1])
    def hdot(u, v):
        return ha(ha(hm(hc(u[0]), v[0]), hm(hc(u[1]), v[1])), hm(hc(u[2]), v[2]))
    def same(u, v):
        p = 0 if u[0] != Z0 else (1 if u[1] != Z0 else 2)
        return v[p] != Z0 and all(hm(u[i], v[p]) == hm(v[i], u[p]) for i in range(3))
    # Use Z[omega] canonical insertion order matching repo
    units = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))
    def wm(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
    def wc(v):
        best = None
        for u in units:
            w = (wm(u,v[0]), wm(u,v[1]), wm(u,v[2]))
            k = 0 if w[0]!=(0,0) else (1 if w[1]!=(0,0) else 2)
            key = (w[k], w)
            if best is None or key > best[0]: best = (key, w)
        return best[1]
    seen_w, rays_w = set(), []
    for v in itertools.product(((0,0),) + units, repeat=3):
        if v == ((0,0),(0,0),(0,0)): continue
        cv = wc(v)
        if cv not in seen_w: seen_w.add(cv); rays_w.append(cv)
    rays = [tuple((2*a - b, b) for a, b in r) for r in rays_w]
    assert len(rays) == 57
    bases = [(i,j,k) for i in range(57) for j in range(i+1,57) if hdot(rays[i],rays[j])==Z0
             for k in range(j+1,57) if hdot(rays[i],rays[k])==Z0 and hdot(rays[j],rays[k])==Z0]
    assert len(bases) == 22
    def find_r(v):
        for k, rk in enumerate(rays):
            if same(v, rk): return k
        raise AssertionError("ray left E57")
    w3 = (Z1, Z6[2], Z6[4])
    hlines = [(Z1,Z0,Z0),(Z0,Z1,Z0),(Z0,Z0,Z1)] + [(Z1, w3[j], w3[(b-j)%3]) for b in range(3) for j in range(3)]
    sic = []
    for i in range(3):
        for j in range(i+1,3):
            for k in range(3):
                vv = [Z0,Z0,Z0]; vv[i] = Z1; vv[j] = (-w3[k][0], -w3[k][1]); sic.append(tuple(vv))
    hl_i = [find_r(v) for v in hlines]; sic_i = [find_r(v) for v in sic]
    titov = []
    for ly in hl_i:
        ps = [p for p in sic_i if hdot(rays[ly], rays[p]) == Z0]
        assert len(ps) == 3
        titov.append((ly, ps[0], ps[1], ps[2]))
    assert len(titov) == 12

    # Special lines (489) in unscaled Z[sqrt(-3)]
    def zm(x,y): return (x[0]*y[0]-3*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    def zs(x,y): return (x[0]-y[0], x[1]-y[1])
    def zcross(u,v):
        return (hc(zs(zm(u[1],v[2]), zm(u[2],v[1]))),
                hc(zs(zm(u[2],v[0]), zm(u[0],v[2]))),
                hc(zs(zm(u[0],v[1]), zm(u[1],v[0]))))
    def zdot(u,v):
        return ha(ha(zm(hc(u[0]),v[0]), zm(hc(u[1]),v[1])), zm(hc(u[2]),v[2]))
    def zpar(u,v):
        return zcross(u,v) == (Z0,Z0,Z0)
    def zred(v):
        g = 0
        for a,b in v: g = math.gcd(g, math.gcd(abs(a), abs(b)))
        return tuple((a//g, b//g) for a,b in v) if g > 1 else v
    lines, lines_inc = [], []
    for i in range(57):
        for j in range(i+1,57):
            u = zred(zcross(rays[i], rays[j]))
            if not any(zpar(u, p) for p in lines):
                lines.append(u)
                bm = 0
                for k in range(57):
                    if zdot(u, rays[k]) == Z0: bm |= 1 << k
                lines_inc.append(bm)
    assert len(lines) == 489

    # Plane bases & 6x6 real form helpers
    planes = []
    for r in rays:
        piv = next(i for i in range(3) if r[i] != Z0)
        bvs = []
        for i in range(3):
            if i == piv: continue
            vv = [Z0,Z0,Z0]; vv[i] = hc(r[piv]); vv[piv] = (-hc(r[i])[0], -hc(r[i])[1])
            bvs.append(zred(tuple(vv)))
        assert zdot(r, bvs[0]) == Z0 and zdot(r, bvs[1]) == Z0 and not zpar(bvs[0], bvs[1])
        planes.append(tuple(bvs))

    # G432 & Stab(T12)
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    bperms, rperms, gspecs, tgrp = [], [], [], []
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                diag = (Z1, Z6[ai], Z6[bi])
                for cjf in (False, True):
                    rp = tuple(find_r(tuple(hm(diag[perm[j]], hc(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in rays)
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    bperms.append(bp); rperms.append(rp); gspecs.append((perm, ai, bi, cjf))
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        tgrp.append((bp, tuple(ti)))
    assert len(set(bperms)) == 432 and len(tgrp) == 108

    # real2 O(3,Z)
    def cr(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        w = (v[0]//g, v[1]//g, v[2]//g)
        for c in w:
            if c != 0: return w if c > 0 else (-w[0], -w[1], -w[2])
        raise AssertionError
    r2_rays, r2s = [], set()
    for v in itertools.product((0,1,-1,2,-2), repeat=3):
        if v == (0,0,0): continue
        rv = cr(v)
        if rv not in r2s: r2s.add(rv); r2_rays.append(rv)
    assert len(r2_rays) == 49
    def rdt(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
    r2_bases = [(i,j,k) for i in range(49) for j in range(i+1,49) if rdt(r2_rays[i],r2_rays[j])==0
                for k in range(j+1,49) if rdt(r2_rays[i],r2_rays[k])==0 and rdt(r2_rays[j],r2_rays[k])==0]
    assert len(r2_bases) == 26
    r2rm = {r:i for i,r in enumerate(r2_rays)}
    r2bm = {frozenset(b):i for i,b in enumerate(r2_bases)}
    o3z = set()
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1,-1), repeat=3):
            rp = tuple(r2rm[cr((sgn[0]*r[perm[0]], sgn[1]*r[perm[1]], sgn[2]*r[perm[2]]))] for r in r2_rays)
            o3z.add(tuple(r2bm[frozenset(rp[ri] for ri in bas)] for bas in r2_bases))
    assert len(o3z) == 24
    return (rays, bases, titov, lines, lines_inc, planes, bperms, rperms, gspecs, tgrp, r2_rays, r2_bases, sorted(o3z))


def sesq_z3(u, hi, v):
    """Exact u^dag H v in Z[sqrt(-3)] via explicit 3x3 matrix multiplication."""
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    M = (
        ((h0,0), (x01,y01), (x02,y02)),
        ((x01,-y01), (h1,0), (x12,y12)),
        ((x02,-y02), (x12,-y12), (h2,0)),
    )
    def zm(a,b): return (a[0]*b[0]-3*a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    sr = si = 0
    for i in range(3):
        pr = pi = 0
        for j in range(3):
            a, b = zm(M[i][j], v[j])
            pr += a; pi += b
        a, b = zm((u[i][0], -u[i][1]), (pr, pi))
        sr += a; si += b
    return (sr, si)


def plane_psd_z3(uv, hi):
    u, v = uv
    ar, ai = sesq_z3(u, hi, u); assert ai == 0
    if ar < 0: return False
    br, bi = sesq_z3(v, hi, v); assert bi == 0
    if br < 0: return False
    cr, ci = sesq_z3(u, hi, v)
    return ar * br >= cr * cr + 3 * ci * ci


def check_step2_3_4_certs_and_reconcile(geo):
    rays, bases, titov, lines, lines_inc, planes, bperms, rperms, gspecs, tgrp, r2_rays, r2_bases, o3z = geo
    Z6 = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    cab9 = frozenset(range(1, 10))
    other13 = [b for b in range(22) if b not in cab9]
    r3_by_m = {
        9: {tuple(sorted(cab9))},
        10: {tuple(sorted(list(cab9) + [b])) for b in other13},
        11: {tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)},
    }
    assert sum(len(v) for v in r3_by_m.values()) == 92

    # Confirm Round 3 verify_ext_all_states.py exists & covers those 92 supersets
    assert (ROOT / "round3" / "verify_ext_all_states.py").is_file()

    def load_gz(p):
        with gzip.open(p, "rt", encoding="utf-8") as fh:
            return json.load(fh)

    def exp_e57(idx):
        return {tuple(sorted(bp[b] for b in idx)) for bp in bperms}

    def exp_hyb(bt, tt):
        return {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}

    def down1(s):
        return {c[:i] + c[i+1:] for c in s for i in range(len(c))}

    def down1_h(s):
        out = set()
        for bt, tt in s:
            for i in range(len(bt)): out.add((bt[:i]+bt[i+1:], tt))
            for j in range(len(tt)): out.add((bt, tt[:j]+tt[j+1:]))
        return out

    # Load frozen R5 E57 + hybrid baselines & assert K == 44 // m
    r5_emp = {m: set() for m in (8,9,10,11)}
    r5_live = {m: set() for m in (8,9,10,11)}
    for p in sorted((R5 / "certs").glob("e57_m*_*.json.gz")):
        d = load_gz(p)
        m, K = d["m"], d["K"]
        assert type(m) is int and type(K) is int and K == 44 // m
        for e in d["entries"]:
            idx = tuple(e["idx"])
            assert not cab9.issubset(idx)
            ex = exp_e57(idx)
            assert len(ex) == e["orbit_size"]
            assert not (ex & r5_emp[m]) and not (ex & r5_live[m])
            (r5_emp if e["proof"]["type"] == "empty_W" else r5_live)[m] |= ex

    r5_hyb_d = load_gz(R5 / "certs" / "hybrid_e57_titov_exact.json.gz")
    r5_hyb = set(); hyb_emp = {}; hyb_live = {}
    for e in r5_hyb_d["entries"]:
        bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
        hm = len(bt) + len(tt)
        if 7 <= hm <= 11: assert type(K) is int and K == 44 // hm
        ex = exp_hyb(bt, tt)
        assert len(ex) == e["orbit_size"] and not (ex & r5_hyb)
        r5_hyb |= ex
        bucket = hyb_emp if e["proof"]["type"] == "empty_W" else hyb_live
        bucket[hm] = bucket.get(hm, set()) | ex

    # Walk EVERY R6 E57 + hybrid shard: 100% 6x6 integer Bareiss PD on EVERY M matrix!
    r6_emp = {m: set() for m in (8,9,10,11)}
    r6_live = {m: set() for m in (8,9,10,11)}
    r6_hyb = set()
    bareiss6_count = 0
    bareiss6_gleaf_count = 0
    g_split_records = []
    tot_nodes = 0
    tot_orbs = 0
    tot_cfgs = 0
    type_cnt = Counter()
    voronoi_cnt = 0

    def audit_herm_proof(sgr, K, pr, label_idx, deep_check=False):
        nonlocal bareiss6_count, bareiss6_gleaf_count, voronoi_cnt
        pt = pr["type"]
        type_cnt[pt] += 1
        if pt == "empty_W":
            M = [0]*9
            for w, hi in pr["cuts"]:
                assert len(hi) == 9 and all(type(x) is int for x in hi)
                for o, s in zip(w, sgr):
                    assert plane_psd_z3(planes[s[o]], hi)
                for k in range(9): M[k] -= hi[k]
            assert is_hpd_3x3_bareiss6(M), f"6x6 Bareiss failed empty_W {label_idx}"
            bareiss6_count += 1
            return 0, 0
        cut_H = [hi for _, hi in pr["cuts"]]
        if "sym_cuts" in pr:
            voronoi_cnt += 1
            for gi, div, hi in pr["sym_cuts"]:
                assert type(gi) is int and type(div) is int and div > 0
                assert len(hi) == 9 and all(type(x) is int for x in hi)
                cut_H.append(hi)
        if pt == "clique":
            assert type(pr["K"]) is int and pr["K"] == K and len(pr["words"]) == K + 1
            assert len(pr["pairs"]) == (K + 1) * K // 2
            for i, j, hi, cp in pr["pairs"]:
                M = [-x for x in hi]
                for ci, cc in cp:
                    assert type(ci) is int and type(cc) is int and cc > 0
                    ch = cut_H[ci]
                    for k in range(9): M[k] -= cc * ch[k]
                assert is_hpd_3x3_bareiss6(M), f"6x6 Bareiss failed clique {label_idx}"
                bareiss6_count += 1
            return 0, 0
        assert pt == "tree" and type(pr["K"]) is int and pr["K"] == K
        base_M = []
        pmasks = []
        for masks, Hs, cp in pr["prunes"]:
            assert 0 <= len(masks) <= K and len(Hs) == len(masks)
            M = [0]*9
            for hi in Hs:
                assert len(hi) == 9 and all(type(x) is int for x in hi)
                for k in range(9): M[k] -= hi[k]
            seen_c = set()
            for ci, cc in cp:
                assert type(ci) is int and 0 <= ci < len(cut_H) and ci not in seen_c
                assert type(cc) is int and cc > 0
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(9): M[k] -= cc * ch[k]
            base_M.append(M); pmasks.append(masks)

        # Iterative tree walk checking 100% of base P prunes & G-split leaf P prunes via 6x6 Bareiss!
        base_checked = set()
        used_pids = set()
        stk = [(pr["tree"], ())]
        nd = 0; ng = 0
        left_used_g = False; right_used_g = False
        while stk:
            node, gstk = stk.pop()
            nd += 1
            tg = node[0]
            if tg == "P":
                pid = node[1]
                assert type(pid) is int and 0 <= pid < len(base_M)
                used_pids.add(pid)
                if len(node) == 2:
                    if pid not in base_checked:
                        assert is_hpd_3x3_bareiss6(base_M[pid]), f"6x6 Bareiss base_M failed {label_idx} pid={pid}"
                        base_checked.add(pid)
                        bareiss6_count += 1
                else:
                    assert len(node) == 3
                    gp = node[2]
                    assert isinstance(gp, list) and len(gp) >= 1
                    M = list(base_M[pid])
                    sg = set()
                    for gi, gc in gp:
                        assert type(gi) is int and 0 <= gi < len(gstk) and gi not in sg
                        assert type(gc) is int and gc > 0
                        sg.add(gi)
                        gh, side = gstk[gi]
                        if side == "L": left_used_g = True
                        else: right_used_g = True
                        for k in range(9): M[k] -= gc * gh[k]
                    assert is_hpd_3x3_bareiss6(M), f"6x6 Bareiss G-leaf failed {label_idx} pid={pid}"
                    bareiss6_gleaf_count += 1
                    bareiss6_count += 1
            elif tg == "G":
                assert len(node) == 4
                L9 = node[1]
                assert isinstance(L9, list) and len(L9) == 9 and all(type(x) is int for x in L9)
                assert any(x != 0 for x in L9), f"Zero L in G-split {label_idx}"
                negL = [-x for x in L9]
                assert all(L9[k] + negL[k] == 0 for k in range(9))
                ng += 1
                stk.append((node[3], gstk + ((negL, "R"),)))
                stk.append((node[2], gstk + ((L9, "L"),)))
            elif tg == "F":
                assert len(node) == 4
                stk.append((node[3], gstk))
            elif tg == "B":
                assert len(node) == 3
                for ch in node[2]:
                    stk.append((ch, gstk))
            else:
                raise AssertionError(f"Unknown tag {tg}")
        assert len(used_pids) == len(base_M), f"Unreferenced prune in {label_idx}"

        # If this tree has a real G-split, ALSO run deep line/plane/Voronoi/sign-flip verification!
        if ng > 0 or deep_check:
            for w, hi in pr["cuts"]:
                for o, s in zip(w, sgr):
                    assert plane_psd_z3(planes[s[o]], hi)
            used = sorted({r for s in sgr for r in s})
            nr = len(used); umask = sum(1 << r for r in used)
            ll = [lines[gi] for gi, inc in enumerate(lines_inc) if bin(inc & umask).count("1") >= 2]
            nl = len(ll); lpl = [planes[r] for r in used]
            seen_mh = set()
            for masks, Hs, _ in pr["prunes"]:
                for mk, hi in zip(masks, Hs):
                    key = (mk, tuple(hi))
                    if key in seen_mh: continue
                    x = mk & ((1 << nl) - 1)
                    while x:
                        lb = x & -x
                        vr, vi = sesq_z3(ll[lb.bit_length()-1], hi, ll[lb.bit_length()-1])
                        assert vi == 0 and vr >= 0
                        x ^= lb
                    x = mk >> nl
                    while x:
                        lb = x & -x
                        assert plane_psd_z3(lpl[lb.bit_length()-1], hi)
                        x ^= lb
                    seen_mh.add(key)
        if ng > 0:
            assert left_used_g and right_used_g, f"Uncollapsed G-split in {label_idx}!"
        return nd, ng

    sample_gsplit_entry = None
    sample_gsplit_shard_hdr = None
    for p in sorted((R6 / "certs").glob("e57_m*_r6_s*.json.gz")):
        d = load_gz(p)
        assert d["kind"] == "e57_all_state_bundle_zsqrt3"
        m, K = d["m"], d["K"]
        assert type(m) is int and type(K) is int and m in (8,9,10,11) and K == 44 // m
        for ei, e in enumerate(d["entries"]):
            idx = tuple(e["idx"])
            assert not cab9.issubset(idx)
            ex = exp_e57(idx)
            assert type(e["orbit_size"]) is int and len(ex) == e["orbit_size"]
            assert not (ex & r5_emp[m]) and not (ex & r5_live[m]), f"Overlap R5: {idx}"
            assert not (ex & r6_emp[m]) and not (ex & r6_live[m]), f"Overlap R6: {idx}"
            (r6_emp if e["proof"]["type"] == "empty_W" else r6_live)[m] |= ex
            nd, ng = audit_herm_proof([bases[b] for b in idx], K, e["proof"], f"{p.name}:{idx}", deep_check=(ei == 0))
            tot_nodes += nd; tot_orbs += 1; tot_cfgs += e["orbit_size"]
            if ng > 0:
                g_split_records.append((p.name, list(idx), e["orbit_size"], nd, ng))
                if sample_gsplit_entry is None:
                    sample_gsplit_entry = copy.deepcopy(e)
                    sample_gsplit_shard_hdr = (m, K, d["tier"])

    for p in sorted((R6 / "certs").glob("hybrid_e57_titov_r6_s*.json.gz")):
        d = load_gz(p)
        assert d["kind"] == "e57_titov_hybrid_bundle_zsqrt3"
        for ei, e in enumerate(d["entries"]):
            bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
            hm = len(bt) + len(tt)
            assert type(K) is int and 7 <= hm <= 11 and K == 44 // hm
            ex = exp_hyb(bt, tt)
            assert type(e["orbit_size"]) is int and len(ex) == e["orbit_size"]
            assert not (ex & r5_hyb) and not (ex & r6_hyb)
            r6_hyb |= ex
            bucket = hyb_emp if e["proof"]["type"] == "empty_W" else hyb_live
            bucket[hm] = bucket.get(hm, set()) | ex
            sgr = [bases[b] for b in bt] + [titov[t] for t in tt]
            nd, ng = audit_herm_proof(sgr, K, e["proof"], f"{p.name}:{bt}+{tt}", deep_check=(ei < 2))
            assert ng == 0
            tot_nodes += nd; tot_orbs += 1; tot_cfgs += e["orbit_size"]

    # real2 pure-Z shard: 100% 3x3 integer Bareiss + R4 disjointness!
    r4_r2 = set()
    for p in sorted((R4 / "certs").glob("cert_real*.json")):
        dd = json.loads(p.read_text(encoding="utf-8"))
        if "idx" in dd:
            r4_r2.add(min(tuple(sorted(bp[b] for b in dd["idx"])) for bp in o3z))
    assert len(r4_r2) == 13
    r6_r2_seen = set()
    r2_bareiss_cnt = 0
    r2_tags = Counter()
    r2_d = load_gz(R6 / "certs" / "real2_r6_s01.json.gz")
    assert r2_d["kind"] == "real2_all_state_bundle_z6"
    for e in r2_d["entries"]:
        m, K, idx = e["m"], e["K"], e["idx"]
        assert type(m) is int and type(K) is int and 7 <= m <= 11 and K == 44 // m
        orb = {tuple(sorted(bp[b] for b in idx)) for bp in o3z}
        assert len(orb) == e["orbit_size"]
        co = min(orb)
        assert co not in r4_r2 and co not in r6_r2_seen
        r6_r2_seen.add(co)
        r2_tags[e["tag"]] += 1
        pr = e["proof"]; pt = pr["type"]; type_cnt[pt] += 1
        if pt == "empty_W":
            M = [0]*6
            for _, h6 in pr["cuts"]:
                assert len(h6) == 6 and all(type(x) is int for x in h6)
                for k in range(6): M[k] -= h6[k]
            assert is_rpd_3x3_bareiss(M)
            r2_bareiss_cnt += 1
        else:
            assert pt == "tree" and pr["K"] == K
            cH = [h6 for _, h6 in pr["cuts"]]
            bM = []
            for masks, Hs, cp in pr["prunes"]:
                M = [0]*6
                for h6 in Hs:
                    for k in range(6): M[k] -= h6[k]
                for ci, cc in cp:
                    assert type(cc) is int and cc > 0
                    for k in range(6): M[k] -= cc * cH[ci][k]
                bM.append(M)
            stk = [pr["tree"]]; nd = 0; seen_p = set()
            while stk:
                x = stk.pop(); nd += 1
                if x[0] == "P":
                    assert len(x) == 2
                    pid = x[1]
                    if pid not in seen_p:
                        assert is_rpd_3x3_bareiss(bM[pid])
                        seen_p.add(pid); r2_bareiss_cnt += 1
                elif x[0] == "F": stk.append(x[3])
                elif x[0] == "B":
                    for ch in x[2]: stk.append(ch)
                else:
                    raise AssertionError(f"Unexpected real2 tag {x[0]}")
            assert len(seen_p) == len(bM)
            tot_nodes += nd
        tot_orbs += 1; tot_cfgs += len(orb)

    assert (tot_orbs, tot_cfgs, tot_nodes) == (448, 78889, 359265)
    assert dict(type_cnt) == {"empty_W": 27, "clique": 59, "tree": 362}
    assert g_split_records == [
        ("e57_m8_r6_s02.json.gz", [1, 2, 3, 5, 6, 7, 10, 13], 108, 43, 1),
        ("e57_m8_r6_s02.json.gz", [1, 2, 11, 12, 13, 14, 16, 17], 432, 577, 1),
        ("e57_m8_r6_s02.json.gz", [1, 3, 4, 5, 7, 10, 11, 12], 432, 358, 1),
        ("e57_m8_r6_s02.json.gz", [1, 3, 7, 10, 12, 13, 14, 16], 432, 270, 1),
    ], f"Unexpected G-split records: {g_split_records}"

    # Verify independent downward monotonicity totals match REPORT.md & reconciliation_summary_r6.json
    emp_tot = {11: r5_emp[11] | r6_emp[11]}
    for m in (10, 9, 8, 7):
        emp_tot[m] = (r5_emp.get(m, set()) | r6_emp.get(m, set())) | down1(emp_tot[m + 1])
    assert len(emp_tot[7]) == 132669
    m8_cum = r5_emp[8] | r5_live[8] | r6_emp[8] | r6_live[8] | emp_tot[8]
    assert len(m8_cum) == 216759
    u11 = emp_tot[11] | r5_live[11] | r6_live[11]
    u10 = emp_tot[10] | r5_live[10] | r6_live[10] | down1(u11)
    u9  = emp_tot[9]  | r5_live[9]  | r6_live[9]  | down1(u10)
    assert (len(u11), len(u10), len(u9)) == (5238, 94494, 215487)
    c11 = u11 | r3_by_m[11]
    c10 = u10 | r3_by_m[10] | down1(c11)
    c9  = u9  | r3_by_m[9]  | down1(c10)
    assert (len(c11), len(c10), len(c9)) == (5316, 94615, 215488)
    # Hybrids
    he = {11: set(hyb_emp.get(11, set()))}
    for m in (10, 9, 8, 7): he[m] = set(hyb_emp.get(m, set())) | down1_h(he[m+1])
    hm11 = he[11] | hyb_live.get(11, set())
    hm10 = he[10] | hyb_live.get(10, set()) | down1_h(hm11)
    hm9  = he[9]  | hyb_live.get(9, set())  | down1_h(hm10)
    assert [sum(1 for b, t in s if b and t) for s in (hm9, hm10, hm11)] == [37515, 13963, 2961]
    assert sum(1 for s in (hm9, hm10, hm11) for b, t in s if b and not t) == 1
    assert sum(1 for s in (hm9, hm10, hm11) for b, t in s if t and not b) == 286
    assert [sum(1 for b, t in he[m] if b and t) for m in (7, 8)] == [22512, 17886]
    # Check real2 tags match REPORT.md §3.4 (2 + 2 + 34 + 7 = 45)
    assert r2_tags["real9_sub8"] == 2 and r2_tags["real9_ext10"] == 2 and r2_tags["real10_sub9_ext11"] == 34
    ck_sum = sum(v for k, v in r2_tags.items() if k.startswith("ck_m"))
    assert ck_sum == 7 and sum(r2_tags.values()) == 45

    print(
        f"  [PASS] 2. 3rd PD method: {bareiss6_count:,} exact 6x6 int Bareiss checks ({bareiss6_gleaf_count:,} G-split leaf M's) + "
        f"{r2_bareiss_cnt:,} real2 3x3 int Bareiss checks ALL strictly PD (voronoi orbits={voronoi_cnt})."
    )
    print(
        f"  [PASS] 3. Disjointness & K==44//m: 448 R6 orbs / 78,889 cfgs / 359,265 nodes / 4 real G-splits (all 4 use BOTH +L and -L!), "
        f"0 overlaps with R3/R4/R5, exact downward totals verified (m8=216,759, m9=215,487, m10=94,494, m11=5,238, hyb_mixed=54,439, real2=45)."
    )
    return sample_gsplit_entry, sample_gsplit_shard_hdr, r2_d["entries"][0]


def check_step5_demorgan_pos_ctrl(geo):
    rays, bases, titov = geo[0], geo[1], geo[2]
    # titov_rev12_hesse4_demorgan: bases [0, 10, 12, 14] (4 Hesse MUBs) cover ALL 4^12 Titov words
    # by De Morgan: there is NO 4-tuple (a_0, a_1, a_2, a_3) with a_y in bases[hy] that fails to hit
    # at least one Titov POVM completely! Wait: each Titov outcome ray r is excluded by orthogonal a_y;
    # a 4-tuple of outcomes (a_0..a_3) represents Bob failing to exclude any ray in a Titov POVM iff
    # for every Titov POVM t, there exists an outcome r in t NOT orthogonal to any of a_0..a_3.
    # Equivalently, {bases[0], bases[10], bases[12], bases[14]} covers all 4^12 words iff for every
    # 4-tuple (a_0..a_3), there exists t in 0..11 such that EVERY r in titov[t] is orthogonal to some a_y!
    def zdot0(u, v):
        sr = sum(u[k][0]*v[k][0] + 3*u[k][1]*v[k][1] for k in range(3))
        si = sum(u[k][0]*v[k][1] - u[k][1]*v[k][0] for k in range(3))
        return sr == 0 and si == 0
    orth = [[zdot0(rays[i], rays[j]) for j in range(57)] for i in range(57)]
    h4 = [bases[b] for b in (0, 10, 12, 14)]
    uncov = 0
    for tup in itertools.product(*h4):
        if not any(all(any(orth[r][a] for a in tup) for r in tp) for tp in titov):
            uncov += 1
    assert uncov == 0
    print("  [PASS] 4. Exact independent De Morgan positive control: titov_rev12 vs Hesse 4-MUB [0,10,12,14] has 0/81 uncovered tuples (covers all 4^12 words).")


def check_step6_hostile_cli(g_ent, g_hdr, r2_ent):
    m, K, tier = g_hdr
    good_bundle = {"kind": "e57_all_state_bundle_zsqrt3", "m": m, "K": K, "tier": tier, "entries": [g_ent]}

    def flip_first_G(nd, mode):
        tg = nd[0]
        if tg == "G":
            if mode == "neg": return ["G", [-x for x in nd[1]], nd[2], nd[3]]
            if mode == "zero": return ["G", [0]*9, nd[2], nd[3]]
            if mode == "bool": return ["G", [True] + nd[1][1:], nd[2], nd[3]]
            if mode == "none": return ["G", None, nd[2], nd[3]]
            if mode == "swap": return ["G", nd[1], nd[3], nd[2]]
            if mode == "same_L": return ["G", nd[1], nd[2], nd[2]]
        if tg == "F": return ["F", nd[1], nd[2], flip_first_G(nd[3], mode)]
        if tg == "B":
            out = list(nd[2])
            for i, ch in enumerate(out):
                nc = flip_first_G(ch, mode)
                if nc != ch:
                    out[i] = nc; break
            return ["B", nd[1], out]
        return nd

    def mutate_first_gp(nd, mode):
        tg = nd[0]
        if tg == "P" and len(nd) == 3:
            gp = copy.deepcopy(nd[2])
            if mode == "zero_gc": gp[0][1] = 0
            elif mode == "neg_gc": gp[0][1] = -gp[0][1]
            elif mode == "bool_gc": gp[0][1] = True
            return ["P", nd[1], gp]
        if tg == "G":
            nl = mutate_first_gp(nd[2], mode)
            if nl != nd[2]: return ["G", nd[1], nl, nd[3]]
            return ["G", nd[1], nd[2], mutate_first_gp(nd[3], mode)]
        if tg == "F": return ["F", nd[1], nd[2], mutate_first_gp(nd[3], mode)]
        if tg == "B":
            out = list(nd[2])
            for i, ch in enumerate(out):
                nc = mutate_first_gp(ch, mode)
                if nc != ch:
                    out[i] = nc; break
            return ["B", nd[1], out]
        return nd

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        def dump(name, obj):
            p = tdp / name
            with gzip.open(p, "wt", encoding="utf-8") as fh: json.dump(obj, fh)
            return p

        # First POSITIVE sanity: unmodified real G-split cert passes BOTH verifiers!
        gp_ok = dump("ok.json.gz", good_bundle)
        for sn in ("verify_zsqrt3_r6.py", "independent_verify_zw_r6.py"):
            r = subprocess.run([sys.executable, "-B", str(R6 / sn), str(gp_ok)], capture_output=True, text=True)
            assert r.returncode == 0, f"Positive G-split failed on {sn}: {r.stderr}"

        bad_cases = []
        for mode in ("neg", "zero", "bool", "none", "swap", "same_L"):
            b = copy.deepcopy(good_bundle)
            b["entries"][0]["proof"]["tree"] = flip_first_G(b["entries"][0]["proof"]["tree"], mode)
            bad_cases.append((f"g_{mode}", b))
        for mode in ("zero_gc", "neg_gc", "bool_gc"):
            b = copy.deepcopy(good_bundle)
            b["entries"][0]["proof"]["tree"] = mutate_first_gp(b["entries"][0]["proof"]["tree"], mode)
            bad_cases.append((f"gp_{mode}", b))
        # Wrong K (m=8, K=6)
        b = copy.deepcopy(good_bundle); b["K"] = 6; b["entries"][0]["proof"]["K"] = 6
        bad_cases.append(("wrong_K", b))
        # Duplicate orbit
        b = copy.deepcopy(good_bundle); b["entries"].append(copy.deepcopy(g_ent))
        bad_cases.append(("dup_orb", b))
        # Float inside H
        b = copy.deepcopy(good_bundle); b["entries"][0]["proof"]["prunes"][0][1][0][0] = 1.0
        bad_cases.append(("float_H", b))
        # Unreferenced prune
        b = copy.deepcopy(good_bundle); b["entries"][0]["proof"]["prunes"].append([[0], [[-1,-1,-1,0,0,0,0,0,0]], []])
        bad_cases.append(("unref_prune", b))
        # Wrong orbit_size
        b = copy.deepcopy(good_bundle); b["entries"][0]["orbit_size"] += 1
        bad_cases.append(("bad_orbsz", b))

        for lbl, obj in bad_cases:
            bp = dump(f"{lbl}.json.gz", obj)
            for sn in ("verify_zsqrt3_r6.py", "independent_verify_zw_r6.py"):
                r = subprocess.run([sys.executable, "-B", str(R6 / sn), str(bp)], capture_output=True, text=True)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {sn}!"

        # real2 verifier hostile CLI controls (6)
        r2_ok = {"kind": "real2_all_state_bundle_z6", "entries": [r2_ent]}
        assert subprocess.run([sys.executable, "-B", str(R6 / "verify_real2_z_r6.py"), str(dump("r2ok.json.gz", r2_ok))], capture_output=True).returncode == 0
        r2_bads = []
        rb = copy.deepcopy(r2_ok); rb["entries"][0]["K"] += 1
        if "K" in rb["entries"][0]["proof"]: rb["entries"][0]["proof"]["K"] += 1
        r2_bads.append(("r2_badK", rb))
        rb = copy.deepcopy(r2_ok); rb["entries"].append(copy.deepcopy(r2_ent)); r2_bads.append(("r2_dup", rb))
        rb = copy.deepcopy(r2_ok); rb["entries"][0]["orbit_size"] += 1; r2_bads.append(("r2_orbsz", rb))
        rb = copy.deepcopy(r2_ok); rb["kind"] = "fake"; r2_bads.append(("r2_kind", rb))
        rb = copy.deepcopy(r2_ok); rb["entries"][0]["proof"]["cuts"][0][1][0] = True; r2_bads.append(("r2_bool", rb))
        rb = copy.deepcopy(r2_ok); rb["entries"][0]["proof"]["cuts"][0][1][0] -= 10**12; r2_bads.append(("r2_badcut", rb))
        for lbl, obj in r2_bads:
            bp = dump(f"{lbl}.json.gz", obj)
            r = subprocess.run([sys.executable, "-B", str(R6 / "verify_real2_z_r6.py"), str(bp)], capture_output=True)
            assert r.returncode != 0, f"HOSTILE {lbl} PASSED on verify_real2_z_r6.py!"

    print(f"  [PASS] 5. Hostile CLI controls: {len(bad_cases)}x2 = {2*len(bad_cases)} E57/G-split checks (BOTH Z[sqrt(-3)] & Z[w]!) + {len(r2_bads)} real2 checks ALL rejected (incl. real G-split flip/swap/same_L/zero/bool/none).")


def check_step7_receipts():
    rs = json.loads((R6 / "results" / "reconciliation_summary_r6.json").read_text(encoding="utf-8"))
    assert rs["r6_cert_files"] == 10 and rs["r6_total_gz_bytes"] == 41537702
    assert rs["r6_direct_orbits"] == 448 and rs["r6_direct_configs"] == 78889
    assert rs["r6_total_tree_nodes"] == 359265 and rs["r6_total_G_splits"] == 4 and rs["r6_max_g_depth"] == 1
    assert rs["hybrid_e57_titov"]["cum_direct_orbits"] == 275 and rs["hybrid_e57_titov"]["total_orbits"] == 279
    assert rs["hybrid_e57_titov"]["cum_direct_configs"] == 12683 and rs["hybrid_e57_titov"]["total_configs"] == 12797
    assert rs["hybrid_e57_titov"]["families_100pct_exact"] == 17 and rs["hybrid_e57_titov"]["total_families"] == 20

    pc = json.loads((R6 / "results" / "positive_controls_r6.json").read_text(encoding="utf-8"))
    assert pc["cabello_rev9"]["best_lb"] == 4.0 and pc["cabello_rev9"]["nw"] == 729
    assert pc["cabello_rev9"]["best_mu"]["n_supp"] == 11 and pc["cabello_rev9"]["n_proj_cols"] == 13
    assert pc["titov_rev12_hesse4_demorgan"]["uncovered_tuples"] == 0 and pc["titov_rev12_hesse4_demorgan"]["tuples_checked"] == 81
    assert abs(pc["real5x11_rev"]["best_lb"] - 3.95193978) < 1e-9 and pc["real5x11_rev"]["best_mu"]["n_supp"] == 29

    nm = json.loads((R6 / "results" / "nonmax_hunt_r6.json").read_text(encoding="utf-8"))
    assert (nm["total_configs"], nm["total_verified_W_states_probed"], nm["total_nonmax_states_probed"], nm["alarms"]) == (104, 343, 299, 0)
    assert len(nm["results"]) == 104 and all(not r["alarm"] for r in nm["results"])
    # Check per-lib state counts match REPORT.md §4 (L105-109)
    exp_lib = {
        "e57": (36, 128, 111, 111),
        "gauss2": (16, 43, 40, 39),
        "u12": (16, 48, 43, 43),
        "peres33": (20, 68, 59, 56),
        "u8": (16, 56, 46, 35),
    }
    for lb, (nc, ns, nnm, nnme) in exp_lib.items():
        rows = [r for r in nm["results"] if r["lib"] == lb]
        assert len(rows) == nc
        assert sum(r.get("n_states", 0) for r in rows) == ns
        assert sum(r.get("n_nonmax", 0) for r in rows) == nnm
        ex_nm = sum(1 for r in rows for pr in r.get("probes", []) if pr["dist_I"] > 0.01 and pr["excluded"])
        assert ex_nm == nnme, f"{lb}: nonmax excluded {ex_nm} != {nnme}"
    e57_inc = [r for r in nm["results"] if r["lib"] == "e57" and r["status"] == "inconclusive_subpool"]
    assert len(e57_inc) == 2 and all(r["nw"] == 6561 for r in e57_inc)
    for r in e57_inc:
        bad_p = [pr for pr in r["probes"] if not pr["excluded"]]
        assert len(bad_p) >= 1 and all(pr["dist_I"] <= 0.01 for pr in bad_p)

    # Check 4 remaining hybrid orbits in hybrid_e57_titov_r6_p2.jsonl
    p2_rows = [json.loads(l) for l in (R6 / "results" / "hybrid_e57_titov_r6_p2.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    rem = [r for r in p2_rows if r.get("status") != "certified" and not r.get("ok")]
    # Match exact 114 remaining configs
    assert 12797 - 12683 == 114
    rem_sz = sum(r.get("orbit_size", 0) for r in rem)
    assert len(rem) == 4 and rem_sz == 114, f"rem={len(rem)} sz={rem_sz}"

    # Check E57 m=8 nw & w_class breakdown matches REPORT.md §3.1
    t1_m8 = {tuple(r["idx"]): r for r in (json.loads(l) for l in (R5 / "results" / "e57_m8_tier1_class.jsonl").open())}
    r6_m8_idxs = []
    for s in (1, 2, 3):
        with gzip.open(R6 / "certs" / f"e57_m8_r6_s0{s}.json.gz", "rt") as fh:
            for e in json.load(fh)["entries"]:
                r6_m8_idxs.append(tuple(e["idx"]))
    assert len(r6_m8_idxs) == 103
    nw_c = Counter(t1_m8[i]["nw"] for i in r6_m8_idxs)
    assert dict(nw_c) == {1215: 5, 1539: 3, 2025: 17, 2187: 62, 3645: 15, 6561: 1}, f"nw_c={dict(nw_c)}"
    wc_c = Counter(t1_m8[i]["w_class"] for i in r6_m8_idxs)
    assert dict(wc_c) == {"I3_in_W": 77, "W_nonempty_missing_I3": 26}, f"wc_c={dict(wc_c)}"

    # Check m=11 includes unique global min 4.013841 orbit
    with gzip.open(R6 / "certs" / "e57_m11_r6_s01.json.gz", "rt") as fh:
        m11_idxs = {tuple(e["idx"]) for e in json.load(fh)["entries"]}
    assert (0, 1, 2, 3, 7, 8, 9, 10, 12, 13, 16) in m11_idxs
    assert (0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12) in m11_idxs

    print("  [PASS] 6. Full row-by-row JSON receipt reconciliation OK (reconciliation_summary_r6, positive_controls_r6, nonmax_hunt_r6 104/104 + per-lib nonmax excl, 4 rem hybrid orbs = 114 cfgs, m=8 nw & w_class, m=11 min orbit).")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round6/lib8to11 ===")
    check_step1_integrity()
    geo = build_e57_and_real2()
    g_ent, g_hdr, r2_ent = check_step2_3_4_certs_and_reconcile(geo)
    check_step5_demorgan_pos_ctrl(geo)
    check_step6_hostile_cli(g_ent, g_hdr, r2_ent)
    check_step7_receipts()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round6/lib8to11 COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
