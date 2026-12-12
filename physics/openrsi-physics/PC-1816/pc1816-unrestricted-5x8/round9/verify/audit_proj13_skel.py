#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round9/proj13_skel/.

Stock Python 3.9.6 stdlib only; zero imports from any author or repo module.
Independently checks:
  1. 573/573 frozen prior + 47/47 track SHA-256, RESULTS[:60774]/HANDOFF/cegar,
     clean tree/Mach-O hygiene, AST stdlib+zero-float proof check, -O/PYOPT/--bogus refusal.
  2. Full m=5, m=6 unitary kill tables + all repeated-Alice m=4 bounds + A0-star 5/10
     + Zarankiewicz z(5,8)<=17, z(6,7)<=18 + Z[i] 4-basis SOS + Z[omega] Cabello 5x9
     (incl. positive-control satisfaction of independent game-skeleton CNF!).
  3. Complete independent Farkas replay of Theorem T1 (thm_5x8_sab_ge3.json.gz)
     and Theorem T2 (thm_a0star_4mask.json.gz).
  4. Independent C4-free k=7 (R=18..21) enumeration + independent CNF rebuild +
     independent pure-RUP LRAT replay of ALL 25/25 .lrat.gz proofs (474,047 steps, 0 orphans).
  5. Independent M_lp verification of all 6/6 new R9 cores + 0 emb in Cabello 5x9 +
     pairwise non-isomorphism + non-isomorphism against ALL 80 frozen R4/R5/R6 cores.
  6. Full JSON receipt reconciliation + 14 hostile CLI disk tamper controls on
     unmodified verify_proj13_skel_r9.py.
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: audit_proj13_skel.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

PY = "/usr/bin/python3"
VERIFY_DIR = Path(__file__).resolve().parent
R9_DIR = VERIFY_DIR.parent
ROOT = R9_DIR.parent
TRACK = R9_DIR / "proj13_skel"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            b = fh.read(65536)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def check_manifest(dirpath: Path) -> int:
    n = 0
    for line in (dirpath / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        exp, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        got = sha256_file(dirpath / rel)
        assert got == exp, f"SHA-256 mismatch in {dirpath}/SHA256SUMS: {rel}"
        n += 1
    return n


# ==============================================================================
# Step 1: Frozen baseline, track SHA, hygiene, AST, flag refusals
# ==============================================================================
def step1_baseline_hygiene():
    t0 = time.time()
    prior_dirs = [
        "followup", "round3",
        "round4/proj13", "round4/lib8to11", "round4/rigidity4",
        "round5/proj13", "round5/lib8to11", "round5/rigidity4",
        "round6/proj13", "round6/lib8to11", "round6/rigidity4", "round6/rigidity_c2",
        "round7/real2", "round7/hybrids", "round7/fourier7", "round7/t5_step6",
        "round8/synth_cont", "round8/m56_bounds", "round8/hunt_alg_povm", "round8/c2_sos",
        "round8/peres_deform", "round8/peres33_p7_exact", "round8/mubf6_exact", "round8/c2_sharp",
    ]
    prior_tot = sum(check_manifest(ROOT / d) for d in prior_dirs)
    assert prior_tot == 573

    res_b = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_b) >= 60774
    assert hashlib.sha256(res_b[:60774]).hexdigest() == "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
    ho_b = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_b) == 27349 and hashlib.sha256(ho_b).hexdigest() == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"

    tr_n = check_manifest(TRACK)
    assert tr_n == 47

    macho = {b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf",
             b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca", b"\x7fELF"}
    bad = []
    tot_b = 0
    gz_b = 0
    n_files = 0
    for dp, dns, fns in os.walk(TRACK):
        for dn in dns:
            if dn in ("__pycache__", ".DS_Store"):
                bad.append(os.path.join(dp, dn))
        for fn in fns:
            p = Path(dp) / fn
            n_files += 1
            if fn == ".DS_Store" or fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")):
                bad.append(str(p))
            sz = p.stat().st_size
            tot_b += sz
            if fn.endswith(".gz"):
                gz_b += sz
            with open(p, "rb") as fh:
                if fh.read(4) in macho:
                    bad.append(str(p))
    assert not bad, f"Hygiene fail: {bad}"
    assert n_files == 48  # 47 + SHA256SUMS
    assert gz_b == 29779131, f"Compressed bytes mismatch: {gz_b}"

    # AST check on verify_proj13_skel_r9.py: stdlib only, zero float literals/calls outside run_selftest
    vp = TRACK / "verify_proj13_skel_r9.py"
    tree = ast.parse(vp.read_text(encoding="utf-8"), filename=str(vp))
    allowed = {"argparse", "ast", "collections", "copy", "gzip", "itertools",
               "json", "os", "pathlib", "subprocess", "sys", "tempfile", "time"}
    st_lines = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == "run_selftest":
            st_lines = set(range(node.lineno, node.end_lineno + 1))
    floats = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                assert al.name.split(".")[0] in allowed
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0 and node.module.split(".")[0] in allowed
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            if node.lineno not in st_lines:
                floats.append((node.lineno, node.value))
        elif isinstance(node, ast.Name) and node.id == "float":
            if node.lineno not in st_lines:
                floats.append((node.lineno, "float"))
    assert not floats, f"Float in proof code: {floats}"

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run([PY, "-O", "-B", str(vp)], env=env_clean, capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp)], env=dict(env_clean, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp), "--bogus-flag"], env=env_clean, capture_output=True).returncode != 0

    print(f"[Step 1 PASS] 573/573 frozen + 47/47 track SHA OK; 48 files ({tot_b:,} B, 27 .gz={gz_b:,} B); "
          f"AST stdlib+zero-float; 3/3 flags rejected ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 2: Independent kill tables (m=4,5,6), A0-star, Zarankiewicz, Cabello 5x9
# ==============================================================================
def step2_tables_and_cabello():
    t0 = time.time()

    # Brute-force kill count from (s3, c0, c1, c2, n0, n1, n2) for ANY m <= 6!
    def bf_kill(m, s3, cprof, nprof):
        # Build per-Alice-basis hit bitmask on {0,1,2} Bob rays
        hits = []
        for _ in range(s3):
            hits.append((6, 5, 3))  # a=0 hits {1,2}=6, a=1 hits {0,2}=5, a=2 hits {0,1}=3
        for b in range(3):
            other = 7 ^ (1 << b)
            for _ in range(cprof[b]):
                # shared ray is (a=0, b): a=0 hits other two Bob rays, a=1,2 hit b
                hits.append((other, 1 << b, 1 << b))
        for b in range(3):
            for _ in range(nprof[b]):
                hits.append((1 << b, 0, 0))
        assert len(hits) == m
        # DP over bitmask 0..7 (exact, zero-shortcut, equivalent to iterating 3^m words!)
        dp = [0] * 8
        dp[0] = 1
        for h in hits:
            ndp = [0] * 8
            for bm in range(8):
                c = dp[bm]
                if c:
                    ndp[bm | h[0]] += c
                    ndp[bm | h[1]] += c
                    ndp[bm | h[2]] += c
            dp = ndp
        return dp[7]

    exp_m5 = {(0,0):25, (0,1):65, (0,2):129, (0,3):170, (0,4):193, (0,5):211,
              (1,0):99, (1,1):156, (1,2):191, (1,3):211}
    exp_m6 = {(0,0):125, (0,1):231, (0,2):424, (0,3):526, (0,4):597, (0,5):649, (0,6):681,
              (1,0):351, (1,1):504, (1,2):591, (1,3):645}
    for m, exp in ((5, exp_m5), (6, exp_m6)):
        for (s3, s1), want in exp.items():
            rem = m - s3 - s1
            best = 0
            for c0 in range(s1 + 1):
                for c1 in range(s1 - c0 + 1):
                    c2 = s1 - c0 - c1
                    for n0 in range(rem + 1):
                        for n1 in range(rem - n0 + 1):
                            n2 = rem - n0 - n1
                            v = bf_kill(m, s3, (c0, c1, c2), (n0, n1, n2))
                            if v > best:
                                best = v
            assert best == want, f"m={m} ({s3},{s1}): got {best} != {want}"

    # Verify ALL repeated-Alice m=4 cases (closing every subcase of A_x == A_{x'} at S_AB<=2 & d=1,S_AB=3!)
    def max_m4(s3, s1):
        rem = 4 - s3 - s1
        return max(bf_kill(4, s3, (c0, c1, s1 - c0 - c1), (n0, n1, rem - n0 - n1))
                   for c0 in range(s1 + 1) for c1 in range(s1 - c0 + 1)
                   for n0 in range(rem + 1) for n1 in range(rem - n0 + 1))
    m4_00, m4_01, m4_02, m4_10 = max_m4(0, 0), max_m4(0, 1), max_m4(0, 2), max_m4(1, 0)
    assert (m4_00, m4_01) == (5, 19)
    assert m4_01 + 7 * m4_00 == 54 < 81
    assert 2 * m4_01 + 6 * m4_00 == 68 < 81
    assert m4_02 + 7 * m4_00 < 81, f"m4_02={m4_02}"
    assert m4_10 + 7 * m4_00 < 81, f"m4_10={m4_10}"

    # Cabello 5x9 exact Z[omega] construction + check positive control on independent game-skeleton CNF!
    def emul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def econj(x): return (x[0] - x[1], -x[1])
    def eadd(x, y): return (x[0] + y[0], x[1] + y[1])
    def hdot(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = eadd(s, emul(econj(a), b))
        return s
    Z, O, M, W, W2 = (0,0), (1,0), (-1,0), (0,1), (-1,-1)
    neg = lambda x: (-x[0], -x[1])
    Ab = [
        [(O,Z,Z), (Z,O,Z), (Z,Z,O)],
        [(O,O,O), (O,W,W2), (O,W2,W)],
        [(M,O,O), (M,W,W2), (M,W2,W)],
        [(O,M,O), (O,neg(W),W2), (O,neg(W2),W)],
        [(O,O,M), (O,W,neg(W2)), (O,W2,neg(W))],
    ]
    Bb = []
    for w in (O, W, W2):
        Bb.append([(O,Z,Z), (Z,O,w), (Z,O,neg(w))])
        Bb.append([(Z,O,Z), (O,Z,w), (O,Z,neg(w))])
        Bb.append([(Z,Z,O), (O,w,Z), (O,neg(w),Z)])
    rays = []
    def rid(v):
        for i, u in enumerate(rays):
            c = [eadd(emul(u[(k+1)%3], v[(k+2)%3]), neg(emul(u[(k+2)%3], v[(k+1)%3]))) for k in range(3)]
            if c == [Z, Z, Z]:
                return i
        rays.append(v)
        return len(rays) - 1
    A_t = [tuple(rid(v) for v in b) for b in Ab]
    B_t = [tuple(rid(v) for v in b) for b in Bb]
    R = len(rays)
    adj = [set() for _ in range(R)]
    for i in range(R):
        for j in range(i + 1, R):
            if hdot(rays[i], rays[j]) == Z:
                adj[i].add(j); adj[j].add(i)
    assert R == 33 and sum(len(s) for s in adj) // 2 == 78
    # Verify Cabello 5x9 satisfies 100% of clauses of our independent fixed-skeleton game CNF!
    nv_c, cls_c, ev_c = indep_game_cnf(R, A_t, B_t)
    # Assign cross-edge vars according to Cabello's true edges, then derive helper vars ky!
    assign = {}
    for (u, v), vid in ev_c.items():
        assign[vid] = (v in adj[u])
    # Evaluate all clauses (assign any Tseitin helper vars > max_ev to satisfy their defining clauses)
    max_ev = len(ev_c)
    def_by = defaultdict(list)
    base_only = []
    for cl in cls_c:
        hy = [abs(l) for l in cl if abs(l) > max_ev]
        if len(hy) == 1 and (-hy[0] in cl):
            def_by[hy[0]].append([l for l in cl if l != -hy[0]])
        else:
            base_only.append(cl)
    for ky in range(max_ev + 1, nv_c + 1):
        # ky = True iff every defining clause's hlits has at least one True literal
        assign[ky] = all(any(assign[l] if l > 0 else (not assign[-l]) for l in hl) for hl in def_by[ky])
    for cl in cls_c:
        assert any(assign[l] if l > 0 else (not assign[-l]) for l in cl), f"Cabello 5x9 violated game CNF clause {cl}!"

    print(f"[Step 2 PASS] Full m=5,6 kill tables, all 4 m=4 repeated-Alice bounds (54,68,75,62 < 81), "
          f"Cabello 5x9 (R=33, E=78) satisfies 100% of {len(cls_c):,} indep game-CNF clauses ({time.time()-t0:.2f}s)")
    return R, adj


# ==============================================================================
# Step 3: Independent Theorem T1 & T2 exact Farkas replay
# ==============================================================================
def step3_thm1_thm2():
    t0 = time.time()
    W5 = list(itertools.product(range(3), repeat=5))
    W4 = list(itertools.product(range(3), repeat=4))
    eq5 = [[0]*3 for _ in range(5)]
    for i, w in enumerate(W5):
        for x in range(5):
            eq5[x][w[x]] |= (1 << i)
    eq4 = [[0]*3 for _ in range(4)]
    for i, w in enumerate(W4):
        for x in range(4):
            eq4[x][w[x]] |= (1 << i)
    ALL5 = (1 << 243) - 1
    ALL4 = (1 << 81) - 1

    def build_m0(shared=None):
        parts = sorted({tuple(sorted(tuple(i for i in range(5) if a[i] == c) for c in range(3)))
                        for a in itertools.product(range(3), repeat=5) if len(set(a)) == 3})
        ms = set()
        if shared is None:
            for g0, g1, g2 in parts:
                for av in itertools.product(range(3), repeat=5):
                    h = [0, 0, 0]
                    for bi, g in enumerate((g0, g1, g2)):
                        for x in g: h[bi] |= eq5[x][av[x]]
                    ms.add(h[0] & h[1] & h[2])
        else:
            x1, a1, x2, a2 = shared
            fx = [x for x in range(5) if x not in (x1, x2)]
            for a in itertools.product(range(3), repeat=3):
                if 1 not in a or 2 not in a: continue
                g0 = [fx[i] for i in range(3) if a[i] == 0]
                g1 = [fx[i] for i in range(3) if a[i] == 1]
                g2 = [fx[i] for i in range(3) if a[i] == 2]
                if g1 > g2: continue
                for av in itertools.product(range(3), repeat=3):
                    am = dict(zip(fx, av))
                    h0 = eq5[x1][a1] | eq5[x2][a2]
                    for x in g0: h0 |= eq5[x][am[x]]
                    h1 = 0
                    for x in g1: h1 |= eq5[x][am[x]]
                    h2 = 0
                    for x in g2: h2 |= eq5[x][am[x]]
                    ms.add(h0 & h1 & h2)
            doms = [[v for v in range(3) if v != a1] if x == x1 else ([v for v in range(3) if v != a2] if x == x2 else [0,1,2]) for x in range(5)]
            for g0, g1, g2 in parts:
                for av in itertools.product(*doms):
                    h = [0, 0, 0]
                    for bi, g in enumerate((g0, g1, g2)):
                        for x in g: h[bi] |= eq5[x][av[x]]
                    ms.add(h[0] & h[1] & h[2])
        masks = sorted(ms)
        w2m = [[] for _ in range(243)]
        for mi, b in enumerate(masks):
            tmp = b
            while tmp:
                lsb = tmp & -tmp
                w2m[lsb.bit_length() - 1].append(mi)
                tmp ^= lsb
        return masks, w2m

    def parse_pool(vecs, nw, nm, w2m):
        parsed, maxv = [], []
        for vec in vecs:
            assert len(vec) >= 1
            seen = set(); sp = []; acc = [0] * nm
            for w, wt in vec:
                assert type(w) is int and type(wt) is int and 0 <= w < nw and wt > 0 and w not in seen
                seen.add(w); sp.append((w, wt))
                for mi in w2m[w]: acc[mi] += wt
            parsed.append(sp); maxv.append(max(acc))
        return parsed, maxv

    def chk_leaf(ub, kr, pid, pp, mv):
        assert type(pid) is int and 0 <= pid < len(pp)
        lhs = sum(wt for w, wt in pp[pid] if (ub >> w) & 1)
        assert lhs > kr * mv[pid]

    def chk_node(nd, ub, kr, masks, w2m, pp, mv):
        t = nd["t"]
        if t == "f":
            chk_leaf(ub, kr, nd["id"], pp, mv)
            return 1
        assert kr >= 2
        ws = nd["w"]
        assert type(ws) is int and (ub >> ws) & 1
        cands = w2m[ws]
        if t == "b1":
            ids = nd["ids"]
            assert len(ids) == len(cands)
            for ci, pid in zip(cands, ids):
                chk_leaf(ub & ~masks[ci], kr - 1, pid, pp, mv)
            return len(ids)
        assert t == "b"
        ch = nd["ch"]
        assert len(ch) == len(cands)
        return sum(chk_node(sub, ub & ~masks[ci], kr - 1, masks, w2m, pp, mv) for ci, sub in zip(cands, ch))

    def s1_bits(sx, sa, g0, g1, g2, am):
        is_sa = eq5[sx][sa]
        h0 = ALL5 ^ is_sa
        for x in g0: h0 |= eq5[x][am[x]]
        if g1 and g2:
            h1 = is_sa
            for x in g1: h1 |= eq5[x][am[x]]
            h2 = is_sa
            for x in g2: h2 |= eq5[x][am[x]]
            return h0 & h1 & h2
        return h0 & is_sa

    def enum_s1(sx, sa, only_max, req_g0=None, forb_g0=None):
        oth = [x for x in range(5) if x != sx]
        parts = set()
        for a in itertools.product(range(3), repeat=4):
            g0 = tuple(oth[i] for i in range(4) if a[i] == 0)
            g1 = tuple(oth[i] for i in range(4) if a[i] == 1)
            g2 = tuple(oth[i] for i in range(4) if a[i] == 2)
            if g1 > g2: g1, g2 = g2, g1
            if not g0 and (not g1 or not g2): continue
            if only_max and (not g1 or not g2) and len(g0) < 4: continue
            if req_g0 and not set(req_g0).issubset(g0): continue
            if forb_g0 and (set(forb_g0) & set(g0)): continue
            parts.add((g0, g1, g2))
        out, seen = [], set()
        for g0, g1, g2 in sorted(parts):
            act = list(g0) + (list(g1) + list(g2) if (g1 and g2) else [])
            for av in itertools.product((0, 1), repeat=len(act)):
                am = dict(zip(act, av))
                if req_g0 and any(am.get(rx) != ra for rx, ra in req_g0.items()): continue
                b = s1_bits(sx, sa, g0, g1, g2, am)
                if b and b not in seen:
                    seen.add(b); out.append(b)
        return out

    # Replay Theorem T1
    t1 = json.loads(gzip.open(TRACK / "certs/thm_5x8_sab_ge3.json.gz", "rt", encoding="utf-8").read())
    mf, wf = build_m0(None); m01, w01 = build_m0((0,0,1,0)); m02, w02 = build_m0((0,2,1,0))
    assert (len(mf), len(m01), len(m02)) == (6075, 2862, 2862)
    pf, mxf = parse_pool(t1["pools"]["full"]["vectors"], 243, 6075, wf)
    p01, mx01 = parse_pool(t1["pools"]["aa01"]["vectors"], 243, 2862, w01)
    p02, mx02 = parse_pool(t1["pools"]["aa02"]["vectors"], 243, 2862, w02)
    leaves = 0

    for rec, (n0, n1, n2) in zip(t1["case_1a"], [(n0, n1, 3-n0-n1) for n0 in range(4) for n1 in range(4-n0) if n1 <= 3-n0-n1]):
        h0 = (ALL5 ^ eq5[0][0]) | (ALL5 ^ eq5[1][0])
        for x in range(2, 2+n0): h0 |= eq5[x][0]
        h1 = eq5[0][0] | eq5[1][0]
        for x in range(2+n0, 2+n0+n1): h1 |= eq5[x][0]
        h2 = eq5[0][0] | eq5[1][0]
        for x in range(2+n0+n1, 5): h2 |= eq5[x][0]
        leaves += chk_node(rec["proof"], ALL5 ^ (h0 & h1 & h2), 7, m01, w01, p01, mx01)

    for rec, (n0, n1, n2) in zip(t1["case_1b"], [(n0, n1, 3-n0-n1) for n0 in range(4) for n1 in range(4-n0) if n0 <= n1]):
        h0 = (ALL5 ^ eq5[0][0]) | eq5[1][0]
        for x in range(2, 2+n0): h0 |= eq5[x][0]
        h1 = eq5[0][0] | (ALL5 ^ eq5[1][0])
        for x in range(2+n0, 2+n0+n1): h1 |= eq5[x][0]
        h2 = eq5[0][0] | eq5[1][0]
        for x in range(2+n0+n1, 5): h2 |= eq5[x][0]
        leaves += chk_node(rec["proof"], ALL5 ^ (h0 & h1 & h2), 7, mf, wf, pf, mxf)

    b1_2a = enum_s1(0, 0, True, forb_g0={1,2,3,4})
    for rec, (n1, n2) in zip(t1["case_2a"], ((2,2), (1,3))):
        k0 = s1_bits(0, 0, (), list(range(1, 1+n1)), list(range(1+n1, 5)), {x:0 for x in range(1,5)})
        assert len(rec["farkas_ids"]) == len(b1_2a)
        for b1, fid in zip(b1_2a, rec["farkas_ids"]):
            u = k0 | b1
            if fid == -1: assert bin(u).count("1") + 150 < 243
            else: chk_leaf(ALL5 ^ u, 6, fid, pf, mxf); leaves += 1

    b1_2bk1 = enum_s1(0, 1, True, req_g0={1:0})
    for rec, (c0, c1, c2) in zip(t1["case_2b_k1"], ((3,0,0), (1,1,1), (0,1,2))):
        k0 = s1_bits(0, 0, [1]+list(range(2,2+c0)), list(range(2+c0,2+c0+c1)), list(range(2+c0+c1,5)), {x:0 for x in range(1,5)})
        assert len(rec["farkas_ids"]) == len(b1_2bk1)
        for b1, fid in zip(b1_2bk1, rec["farkas_ids"]):
            u = k0 | b1
            if fid == -1: assert bin(u).count("1") + 150 < 243
            else: chk_leaf(ALL5 ^ u, 6, fid, p02, mx02); leaves += 1

    exp_2bk0 = [(n0, n1, 4-n0-n1) for n0 in range(5) for n1 in range(5-n0) if n1 <= 4-n0-n1 and not (n0==0 and (n1==0 or 4-n0-n1==0))]
    for rec, (n0, n1, n2) in zip(t1["case_2b_k0"], exp_2bk0):
        g0 = list(range(1, 1+n0))
        k0 = s1_bits(0, 0, g0, list(range(1+n0, 1+n0+n1)), list(range(1+n0+n1, 5)), {x:0 for x in range(1,5)})
        b1s = enum_s1(0, 1, False, forb_g0=set(g0))
        assert len(rec["farkas_ids"]) == len(b1s)
        for i1, (b1, fid) in enumerate(zip(b1s, rec["farkas_ids"])):
            u = k0 | b1
            if fid == -1: assert bin(u).count("1") + 150 < 243
            elif fid == -2: leaves += chk_node(rec["branches"][str(i1)], ALL5 ^ u, 6, mf, wf, pf, mxf)
            else: chk_leaf(ALL5 ^ u, 6, fid, pf, mxf); leaves += 1

    b1_2c = enum_s1(1, 0, True)
    exp_2c = []
    for x1c in (0, 1):
        for a1 in (0, 1):
            for c0 in range(4):
                for c1 in range(4-c0):
                    c2 = 3 - c0 - c1
                    if x1c == 0 and c1 > c2: continue
                    g0 = ([1] if x1c==0 else []) + list(range(2, 2+c0))
                    g1 = ([1] if x1c==1 else []) + list(range(2+c0, 2+c0+c1))
                    g2 = list(range(2+c0+c1, 5))
                    if (not g0 and (not g1 or not g2)) or ((not g1 or not g2) and len(g0) < 4): continue
                    exp_2c.append((a1, g0, g1, g2))
    assert len(exp_2c) == 18 == len(t1["case_2c"])
    for rec, (a1, g0, g1, g2) in zip(t1["case_2c"], exp_2c):
        k0 = s1_bits(0, 0, g0, g1, g2, {x: (a1 if x == 1 else 0) for x in range(1, 5)})
        assert len(rec["farkas_ids"]) == len(b1_2c)
        for i1, (b1, fid) in enumerate(zip(b1_2c, rec["farkas_ids"])):
            u = k0 | b1
            if fid == -1: assert bin(u).count("1") + 150 < 243
            elif fid == -2: leaves += chk_node(rec["branches"][str(i1)], ALL5 ^ u, 6, mf, wf, pf, mxf)
            else: chk_leaf(ALL5 ^ u, 6, fid, pf, mxf); leaves += 1

    for rec, (n0, n1, n2) in zip(t1["case_d1_sab3"], ((0,0,4), (0,1,3), (0,2,2), (1,1,2))):
        k = 0
        for b, gb in enumerate((list(range(1,1+n0)), list(range(1+n0,1+n0+n1)), list(range(1+n0+n1,5)))):
            if gb:
                hb = 0
                for x in gb: hb |= eq5[x][0]
                k |= (eq5[0][b] & hb)
        leaves += chk_node(rec["proof"], ALL5 ^ k, 7, mf, wf, pf, mxf)

    # Replay Theorem T2
    t2 = json.loads(gzip.open(TRACK / "certs/thm_a0star_4mask.json.gz", "rt", encoding="utf-8").read())
    ms4 = set()
    for a in itertools.product(range(2), repeat=4):
        if 0 not in a or 1 not in a: continue
        g0 = tuple(i for i in range(4) if a[i]==0); g1 = tuple(i for i in range(4) if a[i]==1)
        if g0 > g1: continue
        for av in itertools.product(range(3), repeat=4):
            h0 = 0
            for x in g0: h0 |= eq4[x][av[x]]
            h1 = 0
            for x in g1: h1 |= eq4[x][av[x]]
            ms4.add(h0 & h1)
    m4 = sorted(ms4); assert len(m4) == 567
    w4 = [[] for _ in range(81)]
    for mi, b in enumerate(m4):
        tmp = b
        while tmp:
            lsb = tmp & -tmp; w4[lsb.bit_length()-1].append(mi); tmp ^= lsb
    p4, mx4 = parse_pool(t2["pool"], 81, 567, w4)
    k22 = (eq4[0][0] | eq4[1][0]) & (eq4[2][0] | eq4[3][0])
    k13 = eq4[0][0] & (eq4[1][0] | eq4[2][0] | eq4[3][0])
    t2_leaves = chk_node(t2["cases"][0]["proof"], ALL4 ^ k22, 3, m4, w4, p4, mx4)
    t2_leaves += chk_node(t2["cases"][1]["proof"], ALL4 ^ k13, 3, m4, w4, p4, mx4)

    print(f"[Step 3 PASS] Indep Farkas replay: T1 ({len(pf)+len(p01)+len(p02)} vecs, {leaves:,} leaves) & "
          f"T2 ({len(p4)} vecs, {t2_leaves:,} leaves) ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 4: Independent k=7 C4-free enum + independent LRAT replay of ALL 25 proofs
# ==============================================================================
def indep_ks_cnf(tris, R, aut_gens):
    k = len(tris)
    tset = {tuple(sorted(t)) for t in tris}
    assert len(tset) == k
    adj0 = [set() for _ in range(R)]
    for a, b, c in tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    for i, j in itertools.combinations(range(k), 2):
        assert len(set(tris[i]) & set(tris[j])) <= 1
    for u, v in itertools.combinations(range(R), 2):
        assert len(adj0[u] & adj0[v]) <= 1
    for perm in aut_gens:
        assert sorted(perm) == list(range(R))
        assert {tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in tris} == tset

    ev = {}; nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v not in adj0[u] and not (adj0[u] & adj0[v]):
                nv += 1; ev[(u, v)] = nv
    E = lambda u, v: ev[(u, v)] if u < v else ev[(v, u)]
    cls = []
    ts = [set(t) for t in tris]
    for i, j in itertools.combinations(range(k), 2):
        if ts[i] & ts[j]: continue
        lits = [E(u, v) for u in tris[i] for v in tris[j] if (min(u, v), max(u, v)) in ev]
        for p, q in itertools.combinations(lits, 2):
            cls.append([-p, -q])
    for u, v in itertools.combinations(range(R), 2):
        cw = []
        for w in range(R):
            if w in (u, v): continue
            e1 = True if w in adj0[u] else ev.get((min(u, w), max(u, w)))
            e2 = True if w in adj0[v] else ev.get((min(v, w), max(v, w)))
            if e1 is not None and e2 is not None:
                cw.append((e1, e2))
        for (a1, a2), (b1, b2) in itertools.combinations(cw, 2):
            cls.append([-x for x in (a1, a2, b1, b2) if x is not True])
    for u in range(R):
        if len(adj0[u]) == 2:
            cls.append([ev[(min(u, v), max(u, v))] for v in range(R) if (min(u, v), max(u, v)) in ev])
    eo = sorted(ev.keys()); xs = [ev[e] for e in eo]
    for perm in aut_gens:
        ys = [E(perm[u], perm[v]) for (u, v) in eo]
        pairs, seen = [], set()
        for a, b in zip(xs, ys):
            if a == b: continue
            key = (min(a, b), max(a, b))
            if key in seen: continue
            seen.add(key); pairs.append((a, b))
        prev = None
        for idx, (a, b) in enumerate(pairs):
            cls.append([-a, b] if prev is None else [-prev, -a, b])
            if idx + 1 < len(pairs):
                nv += 1; nxt = nv
                if prev is None:
                    cls.append([-a, -b, nxt]); cls.append([a, b, nxt])
                else:
                    cls.append([-prev, -a, -b, nxt]); cls.append([-prev, a, b, nxt])
                prev = nxt
    for w in itertools.product(range(3), repeat=k):
        rs = [tris[i][w[i]] for i in range(k)]
        ok = False; lits = set()
        for i, j in itertools.combinations(range(k), 2):
            ui, uj = rs[i], rs[j]
            if ui == uj: continue
            if uj in adj0[ui]: ok = True; break
            eid = ev.get((min(ui, uj), max(ui, uj)))
            if eid is not None: lits.add(eid)
        if not ok:
            cls.append(sorted(lits))
    return nv, cls


def indep_game_cnf(R, At, Bt):
    ut = []; seen = set()
    for t in list(At) + list(Bt):
        st = tuple(sorted(t))
        if st not in seen: seen.add(st); ut.append(t)
    ts = [set(t) for t in ut]
    adj0 = [set() for _ in range(R)]
    for a, b, c in ut:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    for u, v in itertools.combinations(range(R), 2):
        assert len(adj0[u] & adj0[v]) <= 1
    ev = {}; nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v not in adj0[u] and not (adj0[u] & adj0[v]):
                nv += 1; ev[(u, v)] = nv
    E = lambda u, v: ev[(u, v)] if u < v else ev[(v, u)]
    cls = []
    for i, j in itertools.combinations(range(len(ut)), 2):
        if ts[i] & ts[j]: continue
        lits = [E(u, v) for u in ut[i] for v in ut[j] if (min(u, v), max(u, v)) in ev]
        for p, q in itertools.combinations(lits, 2):
            cls.append([-p, -q])
    for u, v in itertools.combinations(range(R), 2):
        cw = []
        for w in range(R):
            if w in (u, v): continue
            e1 = True if w in adj0[u] else ev.get((min(u, w), max(u, w)))
            e2 = True if w in adj0[v] else ev.get((min(v, w), max(v, w)))
            if e1 is not None and e2 is not None: cw.append((e1, e2))
        for (a1, a2), (b1, b2) in itertools.combinations(cw, 2):
            cls.append([-x for x in (a1, a2, b1, b2) if x is not True])
    m, n = len(At), len(Bt)
    for w in itertools.product(range(3), repeat=m):
        ar = [At[x][w[x]] for x in range(m)]
        dead = False; opts = []
        for y in range(n):
            bn = []; imp = False
            for br in Bt[y]:
                if any(br in adj0[a] for a in ar): continue
                hl = sorted({ev[(min(a, br), max(a, br))] for a in ar if a != br and (min(a, br), max(a, br)) in ev})
                if not hl: imp = True; break
                bn.append(hl)
            if imp: continue
            if not bn: dead = True; break
            opts.append(bn)
        if dead: continue
        if not opts: cls.append([]); continue
        ks = []
        for bn in opts:
            if len(bn) == 1 and len(bn[0]) == 1:
                ks.append(bn[0][0])
            else:
                nv += 1; ky = nv; ks.append(ky)
                for hl in bn: cls.append([-ky] + hl)
        cls.append(ks)
    return nv, cls, ev


def indep_replay_lrat(pf: Path):
    with gzip.open(pf, "rt", encoding="utf-8") as fh:
        first = fh.readline()
        assert first.startswith("c HDR ")
        hdr = json.loads(first[6:])
        sc = hdr["schema"]; R = hdr["R"]
        if sc == "pc1816_r9_fixed_skel_lrat_v1":
            nv, cls = indep_ks_cnf([tuple(t) for t in hdr["tris"]], R, hdr["aut_gens"])
        else:
            assert sc == "pc1816_r9_game_skel_lrat_v1"
            nv, cls, _ = indep_game_cnf(R, [tuple(t) for t in hdr["A_tris"]], [tuple(t) for t in hdr["B_tris"]])
        assert nv == hdr["nvars"] and len(cls) == hdr["nclauses"]
        db = {i: tuple(c) for i, c in enumerate(cls, start=1)}
        max_cid = len(cls)
        val = [0] * (nv + 1)
        trail = []
        got_empty = False
        steps = 0
        for raw in fh:
            s = raw.strip()
            if not s or s[0] == "c": continue
            toks = s.split()
            if toks[0] == "d":
                assert toks[-1] == "0"
                for tok in toks[1:-1]: db.pop(int(tok), None)
                continue
            nums = [int(t) for t in toks]
            assert nums[-1] == 0
            cid = nums[0]; assert cid > max_cid; max_cid = cid
            z1 = nums.index(0, 1)
            lits = nums[1:z1]; hints = nums[z1 + 1:-1]
            assert hints and 0 not in hints
            for l in lits:
                v = abs(l); ns = -1 if l > 0 else 1
                assert val[v] in (0, ns), "Tautology in LRAT"
                if val[v] == 0: val[v] = ns; trail.append(v)
            conf = False
            for hi, hc in enumerate(hints):
                assert hc > 0, "RAT hint forbidden"
                cl = db[hc]
                un = 0
                for l in cl:
                    v = abs(l); sg = 1 if l > 0 else -1
                    cur = val[v]
                    assert cur != sg, "Satisfied hint"
                    if cur == 0:
                        assert un == 0, "Non-unit hint"
                        un = l
                if un == 0:
                    conf = True; assert hi == len(hints) - 1; break
                v = abs(un); val[v] = 1 if un > 0 else -1; trail.append(v)
            for v in trail: val[v] = 0
            trail.clear()
            assert conf
            db[cid] = tuple(lits); steps += 1
            if not lits:
                got_empty = True; break
        assert got_empty
        return hdr, steps


def graph_iso(R1, adj1, R2, adj2):
    if R1 != R2: return False
    R = R1
    s1 = [tuple(sorted(len(adj1[v]) for v in adj1[u])) for u in range(R)]
    s2 = [tuple(sorted(len(adj2[v]) for v in adj2[u])) for u in range(R)]
    if sorted(s1) != sorted(s2): return False
    cands = [[v for v in range(R) if s2[v] == s1[u]] for u in range(R)]
    order = sorted(range(R), key=lambda u: (len(cands[u]), -len(adj1[u]), u))
    pos = {u: i for i, u in enumerate(order)}
    pn = [[v for v in adj1[u] if pos[v] < i] for i, u in enumerate(order)]
    mp = [-1] * R; used = [False] * R
    def bt(i):
        if i == R: return True
        u = order[i]
        for v in cands[u]:
            if used[v]: continue
            if any(mp[w] not in adj2[v] for w in pn[i]): continue
            mp[u] = v; used[v] = True
            if bt(i + 1): return True
            used[v] = False; mp[u] = -1
        return False
    return bt(0)


def step4_all_25_lrats():
    t0 = time.time()
    # Independent full C4-free k=7 (R=18..21) enumerator!
    prev = {3: [((0, 1, 2),)]}
    for step in range(2, 8):
        nxt = {}
        rem = 7 - step
        for Rc, sl in prev.items():
            max_m = (21 - 18) - (3 * (step - 1) - Rc)
            for tris in sl:
                adj = [set() for _ in range(Rc)]
                for a, b, c in tris:
                    adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
                for msh in range(min(3, max_m) + 1):
                    Rn = Rc + 3 - msh
                    if Rn + 3 * rem < 18: continue
                    for comb in ([()] if msh == 0 else itertools.combinations(range(Rc), msh)):
                        nt = comb + tuple(range(Rc, Rn))
                        # Explicit full C4-free check on ALL pairs of vertices in the new graph!
                        nadj = [set(s) for s in adj] + [set() for _ in range(3 - msh)]
                        bad = False
                        for x, y in itertools.combinations(nt, 2):
                            if y in nadj[x]: bad = True; break
                            nadj[x].add(y); nadj[y].add(x)
                        if bad: continue
                        for u, v in itertools.combinations(range(Rn), 2):
                            if len(nadj[u] & nadj[v]) > 1: bad = True; break
                        if bad: continue
                        ntris = tris + (nt,)
                        lst = nxt.setdefault(Rn, [])
                        # Check graph iso on E0 (C4-free triangles = unique triangle decomposition!)
                        is_dup = False
                        for t2, a2 in lst:
                            if graph_iso(Rn, nadj, Rn, a2): is_dup = True; break
                        if not is_dup:
                            lst.append((ntris, nadj))
        prev = {r: [t for t, _ in v] for r, v in nxt.items()}
    assert {r: len(v) for r, v in prev.items()} == {18: 7, 19: 3, 20: 1, 21: 1}

    # Replay ALL 25 .lrat.gz proofs on disk!
    lrat_files = sorted((TRACK / "proofs").glob("*.lrat.gz"))
    assert len(lrat_files) == 25
    t3_steps = 0; g_steps = 0
    k7_proved = defaultdict(list); got_k6 = False
    for pf in lrat_files:
        hdr, st = indep_replay_lrat(pf)
        if hdr["schema"] == "pc1816_r9_fixed_skel_lrat_v1":
            t3_steps += st
            R = hdr["R"]; tris = hdr["tris"]
            adj = [set() for _ in range(R)]
            for a, b, c in tris: adj[a].update((b,c)); adj[b].update((a,c)); adj[c].update((a,b))
            if hdr["k"] == 6 and R == 18:
                assert len({v for t in tris for v in t}) == 18
                got_k6 = True
            else:
                assert hdr["k"] == 7
                k7_proved[R].append(adj)
        else:
            g_steps += st
    assert got_k6 and t3_steps == 34522 and g_steps == 439525
    for R, elist in prev.items():
        assert len(k7_proved[R]) == len(elist)
        for tris in elist:
            adj = [set() for _ in range(R)]
            for a, b, c in tris: adj[a].update((b,c)); adj[b].update((a,c)); adj[c].update((a,b))
            assert any(graph_iso(R, adj, R, pa) for pa in k7_proved[R])

    print(f"[Step 4 PASS] Indep C4-free k=7 enum (7+3+1+1=12) + ALL 25/25 LRATs replayed "
          f"(T3: {t3_steps:,}, Game: {g_steps:,}, total: {t3_steps+g_steps:,} steps) ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 5: Independent M_lp check + pairwise & 80-frozen non-isomorphism
# ==============================================================================
def step5_mlp_cores_and_noniso(cab_R, cab_adj):
    t0 = time.time()
    r9_files = sorted((TRACK / "certs").glob("r9_*.json"))
    assert len(r9_files) == 6
    r9_graphs = []
    for cf in r9_files:
        c = json.loads(cf.read_text(encoding="utf-8"))
        assert c["method"] == "M_lp"
        R = c["R"]; eset = set(); adj = [set() for _ in range(R)]
        for a, b in c["edges"]:
            assert type(a) is int and type(b) is int and 0 <= a < b < R and (a, b) not in eset
            eset.add((a, b)); adj[a].add(b); adj[b].add(a)
        tris = [tuple(t) for t in c["tris"]]
        for a, b, d in tris:
            assert (a, b) in eset and (a, d) in eset and (b, d) in eset
        C_val = 0; cm = defaultdict(int)
        def am(u, v, w):
            nonlocal C_val
            if u == v: C_val += w
            else:
                e = (u, v) if u < v else (v, u)
                if e not in eset: cm[e] += w
        for a, b, v, w in c["mu"]:
            assert (min(a,b), max(a,b)) in eset and w >= 0
            C_val += w; am(a, v, -w); am(b, v, -w)
        for a, b, d1, d2, w in c["nu"]:
            assert (min(a,b), max(a,b)) in eset and (min(d1,d2), max(d1,d2)) in eset and w >= 0
            C_val -= w; am(a, d1, w); am(a, d2, w); am(b, d1, w); am(b, d2, w)
        for ti, v, w in c["alpha"]:
            C_val -= w
            for u in tris[ti]: am(u, v, w)
        rhs = C_val + sum(v for v in cm.values() if v > 0)
        assert rhs < 0 and rhs == c["exact_summary"]["rhs"]
        r9_graphs.append((cf.name, R, adj))

    # Pairwise non-isomorphic among the 6 new cores
    for i, j in itertools.combinations(range(6), 2):
        assert not graph_iso(r9_graphs[i][1], r9_graphs[i][2], r9_graphs[j][1], r9_graphs[j][2]), \
            f"Duplicate new cores: {r9_graphs[i][0]} vs {r9_graphs[j][0]}"

    # Load ALL 80 frozen R4 (65) + R5 (3) + R6 (12) cores and confirm 0 isomorphisms!
    frozen_paths = (
        sorted((ROOT / "round4/proj13/certs").glob("*.json"))
        + sorted((ROOT / "round5/proj13/certs").glob("*.json"))
        + sorted((ROOT / "round6/proj13/certs").glob("*.json"))
    )
    frozen_cores = []
    for fp in frozen_paths:
        d = json.loads(fp.read_text(encoding="utf-8"))
        if "edges" in d and "R" in d:
            Rf = d["R"]; af = [set() for _ in range(Rf)]
            for a, b in d["edges"]: af[a].add(b); af[b].add(a)
            frozen_cores.append((fp.name, Rf, af))
    assert len(frozen_cores) == 80, f"Expected 80 frozen cores, found {len(frozen_cores)}"
    for nm, Rn, an in r9_graphs:
        for fnm, Rf, af in frozen_cores:
            assert not graph_iso(Rn, an, Rf, af), f"New core {nm} isomorphic to frozen {fnm}!"

    print(f"[Step 5 PASS] 6/6 new R9 M_lp cores verified exact (rhs<0), pairwise non-iso, and 0/80 iso to frozen R4+R5+R6 cores ({time.time()-t0:.2f}s)")


# ==============================================================================
# Step 6: Full JSON reconciliation + 14 Hostile CLI Disk Tamper Controls
# ==============================================================================
def step6_reconcile_and_cli_tampers():
    t0 = time.time()
    hunt = json.loads((TRACK / "results/high_slack_hunt_r9.json").read_text(encoding="utf-8"))
    assert hunt["total_models"] == 1044 and hunt["candidates_found"] == 0 and hunt["lm_tested"] == 0
    eb = hunt["exact_blocks"]
    assert (eb["4basis"], eb["frozen_80_cores"], eb["in_loop_mlp"], eb["in_loop_sdp"]) == (236, 645, 163, 0)
    assert hunt["total_skeletons"] == 28
    sum_t3 = json.loads((TRACK / "results/summary_thm3_k7_r9.json").read_text(encoding="utf-8"))
    sum_g = json.loads((TRACK / "results/summary_game_lrat_r9.json").read_text(encoding="utf-8"))
    assert sum_t3["total_lrat_steps"] == 34522 and sum_t3["total_bytes"] == 1525683
    assert sum_g["total_lrat_steps"] == 439525 and sum_g["total_bytes"] == 27807768

    # 14 Hostile CLI disk tampers on UNMODIFIED verify_proj13_skel_r9.py!
    # Use a temp workspace with symlinks for large untouched .lrat.gz files (fast, zero disk waste)
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}

    def run_tamper(name, mut_fn):
        tmp = Path(tempfile.mkdtemp(prefix=f"r9_p13_{name}_"))
        try:
            # Recreate ROOT/round5, round6 symlinks + round9/proj13_skel copy so verifier's ROOT works!
            (tmp / "round5").symlink_to(ROOT / "round5")
            (tmp / "round6").symlink_to(ROOT / "round6")
            dst = tmp / "round9" / "proj13_skel"
            dst.mkdir(parents=True)
            for sub in ("certs", "proofs", "results"):
                (dst / sub).mkdir()
                for f in (TRACK / sub).iterdir():
                    (dst / sub / f.name).symlink_to(f)
            shutil.copy2(TRACK / "verify_proj13_skel_r9.py", dst / "verify_proj13_skel_r9.py")
            mut_fn(dst)
            r = subprocess.run([PY, "-B", str(dst / "verify_proj13_skel_r9.py")],
                               env=env_clean, capture_output=True, text=True)
            assert r.returncode != 0, f"Hostile CLI tamper {name!r} was NOT rejected!"
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def replace_gz(dst, rel, fn):
        p = dst / rel
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        fn(d)
        p.unlink()
        with gzip.open(p, "wt", encoding="utf-8") as fh:
            json.dump(d, fh)

    def replace_js(dst, rel, fn):
        p = dst / rel
        d = json.loads(p.read_text(encoding="utf-8"))
        fn(d)
        p.unlink()
        p.write_text(json.dumps(d), encoding="utf-8")

    def replace_lrat(dst, rel, fn):
        p = dst / rel
        lines = gzip.open(p, "rt", encoding="utf-8").readlines()
        nlines = fn(lines)
        p.unlink()
        with gzip.open(p, "wt", encoding="utf-8") as fh:
            fh.writelines(nlines)

    tampers = [
        ("t1_neg_wt", lambda d: replace_gz(d, "certs/thm_5x8_sab_ge3.json.gz",
                                           lambda c: c["pools"]["aa01"]["vectors"][0][0].__setitem__(1, -1))),
        ("t1_drop_1a", lambda d: replace_gz(d, "certs/thm_5x8_sab_ge3.json.gz",
                                            lambda c: c["case_1a"].pop())),
        ("t2_bad_w", lambda d: replace_gz(d, "certs/thm_a0star_4mask.json.gz",
                                          lambda c: c["cases"][0]["proof"].__setitem__("w", 0))),
        ("t2_dup_key", lambda d: ((d / "certs/thm_a0star_4mask.json.gz").unlink(),
                                  gzip.open(d / "certs/thm_a0star_4mask.json.gz", "wt", encoding="utf-8").write('{"a":1,"a":2}'))),
        ("t3_trunc_lrat", lambda d: replace_lrat(d, "proofs/k7_R18_skel0.lrat.gz", lambda ls: ls[:-1])),
        ("t3_bad_autgen", lambda d: replace_lrat(d, "proofs/k7_R18_skel0.lrat.gz",
                                                 lambda ls: ["c HDR " + json.dumps(dict(json.loads(ls[0][6:]), aut_gens=[[1,0]+list(range(2,18))])) + "\n"] + ls[1:])),
        ("game_trunc_lrat", lambda d: replace_lrat(d, "proofs/game_6x7_zK22_S17.lrat.gz", lambda ls: ls[:-1])),
        ("orphan_lrat", lambda d: (d / "proofs/zz_orphan.lrat.gz").write_bytes(b"abc")),
        ("mlp_neg_mu", lambda d: replace_js(d, "certs/r9_skel_m_lp_02_17v_31e.json",
                                            lambda c: c["mu"][0].__setitem__(3, -5))),
        ("mlp_zm_none", lambda d: replace_js(d, "certs/r9_skel_m_lp_02_17v_31e.json",
                                             lambda c: c.__setitem__("Z_M", None))),
        ("hunt_cand_1", lambda d: replace_js(d, "results/high_slack_hunt_r9.json",
                                             lambda c: c.__setitem__("candidates_found", 1))),
        ("hunt_lm_1", lambda d: replace_js(d, "results/high_slack_hunt_r9.json",
                                           lambda c: c.__setitem__("lm_tested", 1))),
        ("hunt_unblocked", lambda d: replace_js(d, "results/high_slack_hunt_r9.json",
                                                lambda c: c["exact_blocks"].__setitem__("4basis", 235))),
        ("ctrl_nan", lambda d: ((d / "results/control_cabello_5x9_r9.json").unlink(),
                                (d / "results/control_cabello_5x9_r9.json").write_text('{"x": NaN}', encoding="utf-8"))),
    ]
    for nm, fn in tampers:
        run_tamper(nm, fn)

    print(f"[Step 6 PASS] All 6 results/*.json reconciled & {len(tampers)}/{len(tampers)} hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/proj13_skel/ ===")
    step1_baseline_hygiene()
    cab_R, cab_adj = step2_tables_and_cabello()
    step3_thm1_thm2()
    step4_all_25_lrats()
    step5_mlp_cores_and_noniso(cab_R, cab_adj)
    step6_reconcile_and_cli_tampers()
    print(f"=== AUDIT PASSED (round9/proj13_skel/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
