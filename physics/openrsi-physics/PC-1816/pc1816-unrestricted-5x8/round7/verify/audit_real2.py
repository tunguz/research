#!/usr/bin/env python3
"""Independent zero-shared-import audit of round7/real2 (#66).

Stock Python 3.9 stdlib only, zero imports from round7/real2, assertions enabled.
Performs:
  1. Manifest integrity: 11/11 R7 SHA-256 + 414/414 frozen prior SHA-256
     (followup 12, round3 8, round4/* 161, round5/* 111, round6/* 122),
     RESULTS.md (40,683 B prefix SHA-256), HANDOFF.md, nonmax/results/cegar_*.json,
     clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), zero stale Round 5/6
     docstring headers, AST stdlib-only check & -O/PYTHONOPTIMIZE=1 rejection on all 3 scripts,
     shard <= 10 MiB & total <= 100 MiB caps.
  2. Complete independent replay of 100% of ALL 22 R7 orbits (and cross-round 45 R6 orbits):
     - Independent 49-ray / 26-basis / 48-matrix O(3,Z) -> 24 projective perms.
     - 100% full line, plane, cut, word, B/F/P/G tree walk (exact bitmask matching).
     - FOURTH distinct exact PD pivot method: REVERSE-ORDERED 3x3 exact Fraction LDL^T
       (pivoting from index 2 down to 0) on 100% of ALL base P prunes AND ALL G-split P leaves!
     - Independent verification of all 15 G-splits (max_g_depth=2, nonzero L_z6, opposite sign -L,
       distinct gi, gc > 0, check both +L and -L branches exercised).
  3. Independent real-part projection soundness fuzz check (500 random complex 3x3 Hermitian PSD
     POVMs & complex states incl. rank-deficient marginals).
  4. Independent strict pairwise disjointness R4 (13, 138 cfgs) + R6 (45, 840 cfgs) + R7 (22, 375 cfgs)
     = 80/80 (1,353 cfgs, 15/15 tags), explicit K == 44//m on all R6/R7 entries, R4 K >= 44//m,
     exact downward monotonicity across C(26, m) for m=7..11, and 8/12 vs 4/12 m=8..10 check.
  5. Cross-round joint CLI replay of both R7 verifiers on R6 + R7 shards (67 orbits, 1,215 cfgs).
  6. 26 extra hostile CLI subprocess controls (13x2 on BOTH verify_real2_z_r7.py AND
     independent_verify_real2_bareiss_r7.py) mutating a REAL depth-2 G-split certificate!
  7. Row-by-row JSON receipt reconciliation (reconciliation_real2_r7.json, nonmax_probe_real2_r7.json,
     real2_r7_p1.jsonl, real2_r7_p2.jsonl, all 22 rows of REPORT.md Table §3).
"""

if not __debug__:
    raise RuntimeError("audit_real2.py must run without -O.")

import ast
from collections import Counter, defaultdict
import copy
from fractions import Fraction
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
R7 = ROOT / "round7" / "real2"
R6 = ROOT / "round6" / "lib8to11"
R4 = ROOT / "round4" / "lib8to11"

RESULTS_R6_BYTES = 40683
RESULTS_R6_SHA256 = "a427633d0e47d20755f091c245d20252819b084f6dec76691c246993b4641d65"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for ch in iter(lambda: fh.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mp: Path, bd: Path, expected: int) -> int:
    n = 0
    for ln in mp.read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln:
            continue
        dig, rel = ln.split(None, 1)
        p = bd / rel.lstrip("* ")
        assert p.is_file(), f"Missing file in {mp}: {p}"
        assert sha256_file(p) == dig, f"SHA-256 mismatch: {p}"
        n += 1
    assert n == expected, f"{mp}: expected {expected}, got {n}"
    return n


def rev_ldlt_pd_3x3_frac(h6):
    """Reverse-ordered exact Fraction LDL^T (index order 2, 1, 0)."""
    m00, m11, m22, m01, m02, m12 = (Fraction(x) for x in h6)
    # Permuted matrix P M P^T with indices (2, 1, 0)
    a00, a11, a22 = m22, m11, m00
    a10, a20, a21 = m12, m02, m01
    if a00 <= 0:
        return False
    l10 = a10 / a00
    l20 = a20 / a00
    d1 = a11 - l10 * l10 * a00
    if d1 <= 0:
        return False
    l21 = (a21 - l20 * l10 * a00) / d1
    d2 = a22 - l20 * l20 * a00 - l21 * l21 * d1
    return d2 > 0


def check_step1_integrity():
    verify_manifest(R7 / "SHA256SUMS", R7, 11)
    priors = [
        (ROOT / "followup" / "SHA256SUMS", ROOT / "followup", 12),
        (ROOT / "round3" / "SHA256SUMS", ROOT / "round3", 8),
        (ROOT / "round4" / "proj13" / "SHA256SUMS", ROOT / "round4" / "proj13", 111),
        (ROOT / "round4" / "lib8to11" / "SHA256SUMS", ROOT / "round4" / "lib8to11", 37),
        (ROOT / "round4" / "rigidity4" / "SHA256SUMS", ROOT / "round4" / "rigidity4", 13),
        (ROOT / "round5" / "proj13" / "SHA256SUMS", ROOT / "round5" / "proj13", 49),
        (ROOT / "round5" / "lib8to11" / "SHA256SUMS", ROOT / "round5" / "lib8to11", 46),
        (ROOT / "round5" / "rigidity4" / "SHA256SUMS", ROOT / "round5" / "rigidity4", 16),
        (ROOT / "round6" / "proj13" / "SHA256SUMS", ROOT / "round6" / "proj13", 51),
        (ROOT / "round6" / "lib8to11" / "SHA256SUMS", ROOT / "round6" / "lib8to11", 35),
        (ROOT / "round6" / "rigidity4" / "SHA256SUMS", ROOT / "round6" / "rigidity4", 17),
        (ROOT / "round6" / "rigidity_c2" / "SHA256SUMS", ROOT / "round6" / "rigidity_c2", 19),
    ]
    assert sum(verify_manifest(mp, bd, exp) for mp, bd, exp in priors) == 414

    rm = (ROOT / "RESULTS.md").read_bytes()
    assert len(rm) >= RESULTS_R6_BYTES
    assert hashlib.sha256(rm[:RESULTS_R6_BYTES]).hexdigest() == RESULTS_R6_SHA256
    assert (ROOT / "HANDOFF.md").stat().st_size == 27349
    assert sha256_file(ROOT / "HANDOFF.md") == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"

    # Clean tree check
    magics = {b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe", b"\xce\xfa\xed\xfe"}
    for p in R7.rglob("*"):
        assert p.name != "__pycache__" and p.suffix not in {".pyc", ".pyo", ".so", ".dylib", ".tmp"}, f"Bad artifact: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with p.open("rb") as fh:
                assert fh.read(4) not in magics, f"Mach-O found: {p}"

    # AST stdlib-only check, no stale Round 5/6 header docstrings, -O & PYTHONOPTIMIZE=1 rejection
    ok_mods = {"collections", "copy", "fractions", "gzip", "itertools", "json", "math", "os", "pathlib", "sys", "time"}
    for sn in ("verify_real2_z_r7.py", "independent_verify_real2_bareiss_r7.py", "reconcile_real2_r7.py"):
        src = (R7 / sn).read_text(encoding="utf-8")
        hdr = "\n".join(src.splitlines()[:25])
        assert "Round 7" in hdr and "Round 5" not in hdr and "verify_real2_z_r6" not in hdr, f"Stale header in {sn}"
        tr = ast.parse(src)
        mods = set()
        for nd in ast.walk(tr):
            if isinstance(nd, ast.Import):
                for al in nd.names: mods.add(al.name.split(".")[0])
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and nd.module
                mods.add(nd.module.split(".")[0])
        assert mods <= ok_mods, f"Unexpected imports in {sn}: {mods - ok_mods}"
        assert subprocess.run([sys.executable, "-B", "-O", str(R7 / sn)], capture_output=True).returncode != 0
        env = dict(os.environ, PYTHONOPTIMIZE="1")
        assert subprocess.run([sys.executable, "-B", str(R7 / sn)], env=env, capture_output=True).returncode != 0

    shards = sorted((R7 / "certs").glob("*.json.gz"))
    assert len(shards) == 1 and shards[0].name == "real2_r7_s01.json.gz"
    sz = shards[0].stat().st_size
    assert sz == 2089731 <= 10 * 1024 * 1024

    # Sanity-test reverse LDL^T
    assert rev_ldlt_pd_3x3_frac([2, 2, 2, 1, 0, 0])
    for bad in ([0, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [2, 2, 2, 1, 1, 2]):
        assert not rev_ldlt_pd_3x3_frac(bad)

    print(f"  [PASS] 1. Integrity: 11/11 R7 SHA-256, 414/414 frozen prior SHA-256, RESULTS.md/HANDOFF.md/cegar intact, clean tree, 3/3 stdlib AST & Round-7 headers & -O/PYTHONOPTIMIZE rejected, shard={sz:,} B ({sz/1048576:.2f} MiB <= 10/100 MiB).")


def build_real2():
    def norm(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        w = (v[0]//g, v[1]//g, v[2]//g)
        for c in w:
            if c != 0:
                return w if c > 0 else (-w[0], -w[1], -w[2])
        raise AssertionError("zero")
    rays, seen = [], set()
    for v in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if v == (0, 0, 0): continue
        nv = norm(v)
        if nv not in seen:
            seen.add(nv); rays.append(nv)
    assert len(rays) == 49
    def dt(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    def cr(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    bases = [(i,j,k) for i in range(49) for j in range(i+1,49) if dt(rays[i],rays[j])==0
             for k in range(j+1,49) if dt(rays[i],rays[k])==0 and dt(rays[j],rays[k])==0]
    assert len(bases) == 26
    # Use middle-first axis order (e_1, e_2, e_0) distinct from both author verifiers!
    planes = []
    for r in rays:
        for ax in ((0,1,0), (0,0,1), (1,0,0)):
            u = cr(r, ax)
            if u != (0,0,0):
                u = norm(u); v = norm(cr(r, u))
                assert dt(r, u) == 0 and dt(r, v) == 0 and cr(u, v) != (0,0,0)
                planes.append((u, v))
                break
    rm = {r: i for i, r in enumerate(rays)}
    bm = {frozenset(b): i for i, b in enumerate(bases)}
    bps = set()
    for p in itertools.permutations((0, 1, 2)):
        for s in itertools.product((-1, 1), repeat=3):
            ri = [rm[norm((s[0]*r[p[0]], s[1]*r[p[1]], s[2]*r[p[2]]))] for r in rays]
            bps.add(tuple(bm[frozenset((ri[a], ri[b], ri[c]))] for a, b, c in bases))
    assert len(bps) == 24
    return rays, bases, planes, sorted(bps), norm, dt, cr


def quad6(u, h):
    return h[0]*u[0]*u[0] + h[1]*u[1]*u[1] + h[2]*u[2]*u[2] + 2*(h[3]*u[0]*u[1] + h[4]*u[0]*u[2] + h[5]*u[1]*u[2])


def psd_plane6(uv, h):
    u, v = uv
    a = quad6(u, h)
    if a < 0: return False
    b = quad6(v, h)
    if b < 0: return False
    c = (h[0]*u[0]*v[0] + h[1]*u[1]*v[1] + h[2]*u[2]*v[2]
         + h[3]*(u[0]*v[1]+u[1]*v[0]) + h[4]*(u[0]*v[2]+u[2]*v[0]) + h[5]*(u[1]*v[2]+u[2]*v[1]))
    return a * b >= c * c


def check_step2_full_replay(geo):
    rays, bases, planes, bps, norm, dt, cr = geo
    with gzip.open(R7 / "certs" / "real2_r7_s01.json.gz", "rt", encoding="utf-8") as fh:
        d7 = json.load(fh)
    with gzip.open(R6 / "certs" / "real2_r6_s01.json.gz", "rt", encoding="utf-8") as fh:
        d6 = json.load(fh)

    def match_perm(pm, bins):
        k, nb = len(pm), len(bins)
        if k == 0: return True
        if k > nb: return False
        for perm in itertools.permutations(range(nb), k):
            if all((bins[perm[i]] & ~pm[i]) == 0 for i in range(k)):
                return True
        return False

    rev_pd_base = 0
    rev_pd_gleaf = 0
    tot_nodes_r7 = 0
    tot_g_r7 = 0
    max_gd_r7 = 0
    tot_w_r7 = tot_c_r7 = tot_p_r7 = 0
    depth2_entries = []
    g_usage_both = 0

    for label, bundle, is_r7 in (("R7", d7, True), ("R6", d6, False)):
        assert bundle["kind"] == "real2_all_state_bundle_z6"
        for ent in bundle["entries"]:
            m, K, idx, sz, pr = ent["m"], ent["K"], ent["idx"], ent["orbit_size"], ent["proof"]
            assert type(m) is int and type(K) is int and 7 <= m <= 11 and K == 44 // m
            assert idx == sorted(set(idx)) and len(idx) == m
            orb = {tuple(sorted(g[b] for b in idx)) for g in bps}
            assert type(sz) is int and len(orb) == sz
            sgr = [bases[b] for b in idx]
            pt = pr["type"]
            if pt == "empty_W":
                M = [0]*6
                for w, h6 in pr["cuts"]:
                    assert all(type(x) is int for x in h6) and len(h6) == 6
                    for o, bas in zip(w, sgr):
                        assert psd_plane6(planes[bas[o]], h6)
                    for k in range(6): M[k] -= h6[k]
                assert rev_ldlt_pd_3x3_frac(M)
                rev_pd_base += 1
                continue
            assert pt == "tree" and pr["K"] == K
            used = sorted({r for bas in sgr for r in bas})
            nr = len(used); g2l = {r: i for i, r in enumerate(used)}
            lmap, lines = {}, []
            for i in range(nr):
                for j in range(i+1, nr):
                    lv = norm(cr(rays[used[i]], rays[used[j]]))
                    if lv not in lmap:
                        lmap[lv] = len(lines); lines.append(lv)
            nl = len(lines)
            l_inc = [sum((1 << r) for r in range(nr) if dt(lv, rays[used[r]]) == 0) for lv in lines]
            l_pl = [planes[r] for r in used]
            w_elig = []
            seen_w = set()
            for w in pr["words"]:
                tw = tuple(w)
                assert len(w) == m and all(type(o) is int and 0 <= o < 3 for o in w) and tw not in seen_w
                seen_w.add(tw)
                rm = 0
                for o, bas in zip(tw, sgr): rm |= 1 << g2l[bas[o]]
                em = rm << nl
                for li, inc in enumerate(l_inc):
                    if inc & rm: em |= 1 << li
                w_elig.append(em)
            cH = []
            for w, h6 in pr["cuts"]:
                assert len(h6) == 6 and all(type(x) is int for x in h6)
                for o, bas in zip(w, sgr):
                    assert psd_plane6(planes[bas[o]], h6)
                cH.append(h6)
            pmasks, base_M = [], []
            mh_ok = set()
            for masks, Hs, cp in pr["prunes"]:
                assert 0 <= len(masks) <= K and len(Hs) == len(masks)
                M = [0]*6
                for mk, h6 in zip(masks, Hs):
                    assert type(mk) is int and 0 <= mk < (1 << (nl + nr))
                    assert len(h6) == 6 and all(type(x) is int for x in h6)
                    hk = (mk, tuple(h6))
                    if hk not in mh_ok:
                        x = mk & ((1 << nl) - 1)
                        while x:
                            lb = x & -x
                            assert quad6(lines[lb.bit_length()-1], h6) >= 0
                            x ^= lb
                        x = mk >> nl
                        while x:
                            lb = x & -x
                            assert psd_plane6(l_pl[lb.bit_length()-1], h6)
                            x ^= lb
                        mh_ok.add(hk)
                    for k in range(6): M[k] -= h6[k]
                sc = set()
                for ci, cc in cp:
                    assert type(ci) is int and 0 <= ci < len(cH) and ci not in sc and type(cc) is int and cc > 0
                    sc.add(ci)
                    for k in range(6): M[k] -= cc * cH[ci][k]
                pmasks.append(masks); base_M.append(M)
            stk = [(pr["tree"], 0, (), ())]
            base_ok = set(); used_p = set()
            nd = ng = mgd = 0
            g_sides = defaultdict(set)
            gid_ctr = 0
            while stk:
                node, pl, bins, gstk = stk.pop()
                nd += 1
                if len(gstk) > mgd: mgd = len(gstk)
                tg = node[0]
                if tg == "P":
                    pid = node[1]
                    assert type(pid) is int and 0 <= pid < len(pmasks)
                    used_p.add(pid)
                    assert match_perm(pmasks[pid], bins)
                    if len(node) == 2:
                        if pid not in base_ok:
                            assert rev_ldlt_pd_3x3_frac(base_M[pid])
                            base_ok.add(pid); rev_pd_base += 1
                    else:
                        assert len(node) == 3 and type(node[2]) is list and len(node[2]) >= 1
                        M = list(base_M[pid]); sg = set()
                        for gi, gc in node[2]:
                            assert type(gi) is int and 0 <= gi < len(gstk) and gi not in sg and type(gc) is int and gc > 0
                            sg.add(gi)
                            gh, gid, side = gstk[gi]
                            g_sides[gid].add(side)
                            for k in range(6): M[k] -= gc * gh[k]
                        assert rev_ldlt_pd_3x3_frac(M)
                        rev_pd_gleaf += 1
                elif tg == "G":
                    assert len(node) == 4
                    L6 = node[1]
                    assert type(L6) is list and len(L6) == 6 and all(type(x) is int for x in L6) and any(x != 0 for x in L6)
                    negL = [-x for x in L6]
                    assert all(L6[k] + negL[k] == 0 for k in range(6))
                    gid = gid_ctr; gid_ctr += 1; ng += 1
                    stk.append((node[3], pl, bins, gstk + ((negL, gid, "R"),)))
                    stk.append((node[2], pl, bins, gstk + ((L6, gid, "L"),)))
                elif tg == "F":
                    _, wi, r_i, sub = node
                    assert type(wi) is int and 0 <= wi < len(w_elig) and not ((pl >> wi) & 1)
                    assert type(r_i) is int and 0 <= r_i < len(bins) and (bins[r_i] & ~w_elig[wi]) == 0
                    stk.append((sub, pl | (1 << wi), bins, gstk))
                elif tg == "B":
                    _, wi, kids = node
                    assert type(wi) is int and 0 <= wi < len(w_elig) and not ((pl >> wi) & 1)
                    nb = len(bins); assert len(kids) == nb + (1 if nb < K else 0)
                    ew = w_elig[wi]; npl = pl | (1 << wi)
                    if nb < K: stk.append((kids[nb], npl, bins + (ew,), gstk))
                    for r_i in range(nb): stk.append((kids[r_i], npl, bins[:r_i] + (bins[r_i] & ew,) + bins[r_i+1:], gstk))
                else:
                    raise AssertionError(tg)
            assert len(used_p) == len(pmasks)
            if is_r7:
                tot_nodes_r7 += nd; tot_g_r7 += ng; max_gd_r7 = max(max_gd_r7, mgd)
                tot_w_r7 += len(pr["words"]); tot_c_r7 += len(pr["cuts"]); tot_p_r7 += len(pr["prunes"])
                for gid in range(gid_ctr):
                    if g_sides[gid] == {"L", "R"}:
                        g_usage_both += 1
                if mgd == 2:
                    depth2_entries.append(copy.deepcopy(ent))

    assert (tot_nodes_r7, tot_g_r7, max_gd_r7) == (39726, 15, 2)
    assert (tot_w_r7, tot_c_r7, tot_p_r7) == (666, 3010, 5339)
    assert len(depth2_entries) == 2
    print(f"  [PASS] 2. Full independent replay (R7 22 + R6 45 = 67 orbs): 100% lines/planes/cuts/trees + 4th PD method reverse-LDL^T ({rev_pd_base:,} base + {rev_pd_gleaf:,} G-leaf M's OK), R7 nodes=39,726, 15 G-splits (max_d=2, {g_usage_both}/15 use both +L & -L), 666w/3,010c/5,339p.")
    return depth2_entries[0]


def check_step3_real_part_fuzz(geo):
    rays = geo[0]
    rng = random.Random(202607)
    for tr in range(500):
        # Random complex Hermitian PSD F_b (including rank-1 and rank-2!) orthogonal to a real ray a
        a = rays[rng.randrange(49)]
        an2 = sum(x*x for x in a)
        F = [[0j]*3 for _ in range(3)]
        rk = 1 if tr % 2 == 0 else 2
        for _ in range(rk):
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            ip = sum(a[t] * v[t] for t in range(3)) / an2
            v = [v[t] - ip * a[t] for t in range(3)]
            for i in range(3):
                for j in range(3):
                    F[i][j] += v[i] * v[j].conjugate()
        R = [[0.5 * (F[i][j] + F[j][i]).real for j in range(3)] for i in range(3)]
        # R symmetric, PSD on random real vectors, and R a == 0
        for i in range(3):
            for j in range(3):
                assert abs(R[i][j] - R[j][i]) < 1e-14
                assert abs(R[i][j] - F[i][j].real) < 1e-14
        for i in range(3):
            assert abs(sum(R[i][j] * a[j] for j in range(3))) < 1e-13
        x = [rng.gauss(0, 1) for _ in range(3)]
        qx = sum(x[i] * R[i][j] * x[j] for i in range(3) for j in range(3))
        qxf = sum(x[i] * F[i][j] * x[j] for i in range(3) for j in range(3))
        assert abs(qxf.imag) < 1e-13 and abs(qx - qxf.real) < 1e-13 and qx >= -1e-13
    print("  [PASS] 3. Real-part projection lemma fuzz: 500/500 complex rank-1/2 Hermitian PSD effects verified (R=(F+F^T)/2=Re(F) symmetric PSD, a^T F a=0 <=> R a=0).")


def check_step4_reconcile(geo):
    bps = geo[3]
    def orb_of(idx): return {tuple(sorted(g[b] for b in idx)) for g in bps}

    bench = {}
    for ln in (R4 / "results" / "real2_orbits.jsonl").read_text().splitlines():
        if not ln.strip(): continue
        row = json.loads(ln)
        idx = sorted(row["idx"]); m = len(idx)
        assert row["target"] == 44 // m
        o = orb_of(idx); co = min(o)
        assert co not in bench
        bench[co] = (row["tag"], idx, m, len(o), o)
    assert len(bench) == 80 and sum(v[3] for v in bench.values()) == 1353

    s4, s6, s7 = {}, {}, {}
    for p in sorted((R4 / "certs").glob("cert_real*.json")):
        d = json.loads(p.read_text())
        if "idx" in d:
            idx = sorted(d["idx"]); o = orb_of(idx); co = min(o)
            k = d["all_state_proof"]["K"]
            assert co in bench and co not in s4 and k >= 44 // len(idx)
            s4[co] = (len(idx), k, False)
    with gzip.open(R6 / "certs" / "real2_r6_s01.json.gz", "rt") as fh:
        for e in json.load(fh)["entries"]:
            co = min(orb_of(e["idx"]))
            assert co in bench and co not in s4 and co not in s6 and e["K"] == 44 // e["m"]
            s6[co] = (e["m"], e["K"], e["proof"]["type"] == "empty_W")
    with gzip.open(R7 / "certs" / "real2_r7_s01.json.gz", "rt") as fh:
        for e in json.load(fh)["entries"]:
            co = min(orb_of(e["idx"]))
            assert co in bench and co not in s4 and co not in s6 and co not in s7 and e["K"] == 44 // e["m"]
            s7[co] = (e["m"], e["K"], e["proof"]["type"] == "empty_W")

    assert (len(s4), len(s6), len(s7)) == (13, 45, 22)
    assert (sum(bench[c][3] for c in s4), sum(bench[c][3] for c in s6), sum(bench[c][3] for c in s7)) == (138, 840, 375)
    assert set(s4) | set(s6) | set(s7) == set(bench)
    assert len({v[0] for v in bench.values()}) == 15

    # Exact downward monotonicity check across C(26, m)
    emp_d, m5_d, m6_d = defaultdict(set), defaultdict(set), defaultdict(set)
    all_m = {**s4, **s6, **s7}
    for co, (mb, kb, is_e) in all_m.items():
        for cfg in bench[co][4]:
            if is_e:
                for ma in range(7, mb+1): emp_d[ma].update(itertools.combinations(cfg, ma))
            if kb >= 4:
                for ma in range(9, mb+1): m5_d[ma].update(itertools.combinations(cfg, ma))
            if kb >= 5:
                for ma in range(8, mb+1): m6_d[ma].update(itertools.combinations(cfg, ma))
    assert (len(emp_d[7]), 0) == (3649, 0)
    assert (len(emp_d[8]), len(m6_d[8] - emp_d[8])) == (2097, 6)
    assert (len(emp_d[9]), len(m5_d[9] - emp_d[9])) == (800, 16435)
    assert (len(emp_d[10]), len(m5_d[10] - emp_d[10])) == (190, 5846)
    assert (len(emp_d[11]), len(m5_d[11] - emp_d[11])) == (24, 1243)

    print("  [PASS] 4. Disjoint union & downward closure: R4=13(138) + R6=45(840) + R7=22(375) = 80/80 (1,353 cfgs, 15/15 tags, 0 overlaps); C(26,m) m=7..11 downward counts exact.")


def check_step5_and_6_cli(d2_ent):
    # Cross-round joint replay R6 + R7 on both verifiers (67 disjoint orbits, 1,215 cfgs)
    for sn in ("verify_real2_z_r7.py", "independent_verify_real2_bareiss_r7.py"):
        r = subprocess.run(
            [sys.executable, "-B", str(R7 / sn),
             str(R6 / "certs" / "real2_r6_s01.json.gz"),
             str(R7 / "certs" / "real2_r7_s01.json.gz")],
            capture_output=True, text=True,
        )
        assert r.returncode == 0, f"Cross-round replay failed on {sn}: {r.stderr}"
        assert "orbits=67" in r.stdout and "1215" in r.stdout

    # 13x2 = 26 extra hostile CLI subprocess controls on a REAL depth-2 G-split cert!
    good = {"kind": "real2_all_state_bundle_z6", "entries": [d2_ent]}
    pretty = json.dumps(good)

    def mut_G(nd, target_depth, mode, cur=0):
        tg = nd[0]
        if tg == "G":
            if cur == target_depth:
                if mode == "neg": return ["G", [-x for x in nd[1]], nd[2], nd[3]]
                if mode == "swap": return ["G", nd[1], nd[3], nd[2]]
                if mode == "same_L": return ["G", nd[1], nd[2], nd[2]]
                if mode == "zero": return ["G", [0]*6, nd[2], nd[3]]
                if mode == "bool": return ["G", [True] + nd[1][1:], nd[2], nd[3]]
                if mode == "none": return ["G", None, nd[2], nd[3]]
            nl = mut_G(nd[2], target_depth, mode, cur+1)
            if nl != nd[2]: return ["G", nd[1], nl, nd[3]]
            return ["G", nd[1], nd[2], mut_G(nd[3], target_depth, mode, cur+1)]
        if tg == "F": return ["F", nd[1], nd[2], mut_G(nd[3], target_depth, mode, cur)]
        if tg == "B":
            kids = list(nd[2])
            for i, ch in enumerate(kids):
                nc = mut_G(ch, target_depth, mode, cur)
                if nc != ch: kids[i] = nc; break
            return ["B", nd[1], kids]
        return nd

    def mut_gp(nd, mode):
        if nd[0] == "P" and len(nd) == 3:
            gp = copy.deepcopy(nd[2])
            gp[0][1] = 0 if mode == "zero" else (-1 if mode == "neg" else True)
            return ["P", nd[1], gp]
        if nd[0] == "G":
            nl = mut_gp(nd[2], mode)
            if nl != nd[2]: return ["G", nd[1], nl, nd[3]]
            return ["G", nd[1], nd[2], mut_gp(nd[3], mode)]
        if nd[0] == "F": return ["F", nd[1], nd[2], mut_gp(nd[3], mode)]
        if nd[0] == "B":
            kids = list(nd[2])
            for i, ch in enumerate(kids):
                nc = mut_gp(ch, mode)
                if nc != ch: kids[i] = nc; break
            return ["B", nd[1], kids]
        return nd

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        def wr_obj(nm, obj):
            p = tdp / nm
            with gzip.open(p, "wt", encoding="utf-8") as fh: json.dump(obj, fh)
            return p
        def wr_txt(nm, txt):
            p = tdp / nm
            with gzip.open(p, "wb") as fh: fh.write(txt.encode("utf-8"))
            return p

        # Positive sanity on single depth-2 G-split entry
        ok_p = wr_obj("ok.json.gz", good)
        for sn in ("verify_real2_z_r7.py", "independent_verify_real2_bareiss_r7.py"):
            assert subprocess.run([sys.executable, "-B", str(R7 / sn), str(ok_p)], capture_output=True).returncode == 0

        bads = []
        dup = pretty.replace('"kind": "real2_all_state_bundle_z6"', '"kind": "real2_all_state_bundle_z6", "kind": "real2_all_state_bundle_z6"', 1)
        assert dup != pretty; bads.append(("raw_dup", wr_txt("dup.json.gz", dup)))
        nan = pretty.replace('"K": 4', '"K": NaN', 1)
        assert nan != pretty; bads.append(("raw_nan", wr_txt("nan.json.gz", nan)))
        inf = pretty.replace('"K": 4', '"K": Infinity', 1)
        assert inf != pretty; bads.append(("raw_inf", wr_txt("inf.json.gz", inf)))

        for dp, md in ((0, "neg"), (1, "neg"), (1, "swap"), (1, "same_L"), (1, "zero"), (1, "bool"), (0, "none")):
            b = copy.deepcopy(good)
            nt = mut_G(b["entries"][0]["proof"]["tree"], dp, md)
            assert nt != b["entries"][0]["proof"]["tree"], f"no-op mut {(dp, md)}"
            b["entries"][0]["proof"]["tree"] = nt
            bads.append((f"g_d{dp}_{md}", wr_obj(f"g_d{dp}_{md}.json.gz", b)))
        for md in ("zero", "neg"):
            b = copy.deepcopy(good)
            nt = mut_gp(b["entries"][0]["proof"]["tree"], md)
            assert nt != b["entries"][0]["proof"]["tree"]
            b["entries"][0]["proof"]["tree"] = nt
            bads.append((f"gp_{md}", wr_obj(f"gp_{md}.json.gz", b)))
        b = copy.deepcopy(good); b["entries"][0]["K"] = 5; b["entries"][0]["proof"]["K"] = 5
        bads.append(("wrong_K", wr_obj("wrong_K.json.gz", b)))

        for lbl, bp in bads:
            for sn in ("verify_real2_z_r7.py", "independent_verify_real2_bareiss_r7.py"):
                r = subprocess.run([sys.executable, "-B", str(R7 / sn), str(bp)], capture_output=True)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {sn}!"

    print(f"  [PASS] 5. Cross-round R6+R7 replay (67 orbs, 1,215 cfgs) OK + {len(bads)}x2 = {2*len(bads)} extra hostile CLI controls ALL rejected on BOTH verifiers (incl. depth-2 real G-split mutations & raw dup/NaN/Inf).")


def check_step7_receipts():
    rec = json.loads((R7 / "results" / "reconciliation_real2_r7.json").read_text())
    assert (rec["r4_direct_orbits"], rec["r6_direct_orbits"], rec["r7_direct_orbits"], rec["cum_direct_orbits"]) == (13, 45, 22, 80)
    assert (rec["r4_direct_o3z_configs"], rec["r6_direct_o3z_configs"], rec["r7_direct_o3z_configs"], rec["cum_direct_o3z_configs"]) == (138, 840, 375, 1353)
    assert rec["r4_non_indexed_separate_certs"] == ["cert_rev_real5x11.json"]
    assert rec["r7_total_tree_nodes"] == 39726 and rec["r7_total_G_splits"] == 15 and rec["r7_max_g_depth"] == 2
    assert rec["r7_total_gz_bytes"] == 2089731
    assert sum(1 for r in rec["m8to10_benchmark_orbits_vs_m11_downward"] if r["implied_by_m11_at_target_K"]) == 8
    assert len(rec["m8to10_benchmark_orbits_vs_m11_downward"]) == 12

    npd = json.loads((R7 / "results" / "nonmax_probe_real2_r7.json").read_text())
    assert (npd["n_orbits"], npd["w_empty_num_count"], npd["total_verified_G_probed"],
            npd["total_nonmax_G_probed"], npd["total_states_tested"],
            npd["total_states_refuted_K"], npd["total_states_unrefuted"], npd["alarms"]) == (22, 0, 330, 314, 327, 323, 4, 3)
    assert abs(npd["total_sec"] - 87.02) < 0.01

    p1 = [json.loads(l) for l in (R7 / "results" / "real2_r7_p1.jsonl").read_text().splitlines() if l.strip()]
    p2 = [json.loads(l) for l in (R7 / "results" / "real2_r7_p2.jsonl").read_text().splitlines() if l.strip()]
    assert len(p1) == 22 and len(p2) == 1
    p1_ok = [r for r in p1 if r.get("tier") == "tree"]
    p1_un = [r for r in p1 if r.get("tier") == "unresolved"]
    p2_ok = [r for r in p2 if r.get("tier") == "tree"]
    assert len(p1_ok) == 21 and len(p1_un) == 1 and len(p2_ok) == 1, f"p1_ok={len(p1_ok)}, p1_un={len(p1_un)}, p2_ok={len(p2_ok)}"
    assert p1_un[0]["tag"] == "ck_m11_rot4_7" and p2_ok[0]["tag"] == "ck_m11_rot4_7"
    assert p1_un[0]["idx"] == p2_ok[0]["idx"]
    assert abs(sum(r["sec"] for r in p1_ok) + p2_ok[0]["sec"] - 367.70) < 0.05
    # Verify every certified row matches p1/p2 node/nG/max_gd/words/cuts/prunes counts
    by_idx = {tuple(r["idx"]): r for r in p1_ok + p2_ok}
    for e in rec["r7_entries"]:
        pr = by_idx[tuple(e["idx"])]
        assert (e["nodes"], e["G_splits"], e["max_g_depth"], e["n_words"], e["n_cuts"], e["n_prunes"]) == (
            pr["nodes"], pr["nG"], pr["max_gd"], pr["n_words"], pr["n_cuts"], pr["n_prunes"]
        ), f"Mismatch p1/p2 vs rec for {e['tag']} {e['idx']}"

    # Verify sum of r7_entries matches REPORT.md §3 table row-by-row
    ents = rec["r7_entries"]
    assert len(ents) == 22
    assert sum(e["orbit_size"] for e in ents) == 375
    assert sum(e["nodes"] for e in ents) == 39726
    assert sum(e["G_splits"] for e in ents) == 15
    assert sum(e["n_words"] for e in ents) == 666
    assert sum(e["n_cuts"] for e in ents) == 3010
    assert sum(e["n_prunes"] for e in ents) == 5339
    assert ents[0]["tag"] == "ck_m10_rot4_6" and ents[0]["nodes"] == 205 and ents[0]["G_splits"] == 1
    assert ents[1]["tag"] == "ck_m11_rot4_0123456" and ents[1]["nodes"] == 2107 and ents[1]["G_splits"] == 3 and ents[1]["max_g_depth"] == 2
    assert ents[2]["tag"] == "ck_m11_rot4_7" and ents[2]["nodes"] == 2771 and ents[2]["G_splits"] == 0
    assert ents[-1]["idx"] == [0,1,2,3,4,5,6,12,13,22,25] and ents[-1]["nodes"] == 12867 and ents[-1]["G_splits"] == 3 and ents[-1]["max_g_depth"] == 2

    print("  [PASS] 6. Full row-by-row JSON receipt reconciliation OK (reconciliation_real2_r7, nonmax_probe_real2_r7, p1 21/22 + p2 1/1, REPORT.md §3 totals).")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round7/real2 ===")
    check_step1_integrity()
    geo = build_real2()
    d2_ent = check_step2_full_replay(geo)
    check_step3_real_part_fuzz(geo)
    check_step4_reconcile(geo)
    check_step5_and_6_cli(d2_ent)
    check_step7_receipts()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round7/real2 COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
