#!/usr/bin/env python3
"""Independent Hostile Skeptic Audit for round10/proj13_complete/.

Zero shared/repo imports; stock macOS Python 3.9 stdlib only.
Checks:
  1. Frozen R1-R9 baseline (699/699 SHA-256 across 31 manifests, RESULTS.md 69,770 B,
     HANDOFF.md 27,349 B, cegar_{B8,P4B11}_state.json), track SHA256SUMS (113/113),
     tree/Mach-O hygiene, AST stdlib-only + 0-float, and -O / PYTHONOPTIMIZE / --bogus guards.
  2. Independent exact Z[omega] Cabello 5x9=45 positive control (both A_0-star 9,952 cls &
     E-matrix 72,790 cls 100% SAT), independent canonical K_{2,2}-free E-matrix universe census
     (5x8 = 21,238, 6x7 = 25,327), and zero-float audit of all 78 harvested R10 M_lp cores
     (+ referenced frozen pure-orth cores with reverse-Fraction LDL^T for any SPD block).
  3. Independent full CNF rebuild + lazy core slot-homomorphism verification + pure-RUP
     forward-trail LRAT replay of ALL 26/26 proof bundles (700,871 LRAT steps, 847 lazy core lemmas):
     10/10 unconditional 5x8 A_0-star + 24/24 complete-stratum E-matrix bundles (191 matrices).
  4. Full JSON receipt reconciliation (a0star_r10, complete_strata_r10, frontier_sweep 86/988/0)
     + 14 hostile CLI disk tampers against unmodified verify_proj13_complete_r10.py.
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
from fractions import Fraction
from pathlib import Path

assert __debug__, "Do not run audit with -O"

ROOT = Path(__file__).resolve().parents[2]
TRACK = ROOT / "round10" / "proj13_complete"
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
        expected, rel = s.split(None, 1)
        fp = base / rel.lstrip("*").strip()
        assert fp.is_file(), f"missing {fp}"
        assert sha256_file(fp) == expected, f"SHA mismatch {fp}"
        cnt += 1
    return cnt


def check_hygiene(root_dir: Path):
    for p in root_dir.rglob("*"):
        assert "__pycache__" not in p.parts, f"__pycache__: {p}"
        assert not p.name.endswith((".pyc", ".pyo", ".tmp", ".so", ".dylib")), f"forbidden file: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with open(p, "rb") as f:
                mag = f.read(4)
            assert mag not in (b"\xfe\xed\xfa\xce", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe",
                               b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\x7fELF"), f"binary: {p}"


def step1_integrity_and_ast():
    t0 = time.time()
    baseline_roots = ["followup"] + [f"round{i}" for i in range(1, 10)]
    manifests = sorted(p for name in baseline_roots for p in (ROOT / name).rglob("SHA256SUMS"))
    assert len(manifests) == 31, f"expected 31 frozen manifests, got {len(manifests)}"
    frozen_cnt = sum(verify_manifest(m) for m in manifests)
    assert frozen_cnt == 699, f"expected 699 frozen SHA entries, got {frozen_cnt}"

    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= PIN_RESULTS_LEN
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_LEN]).hexdigest() == PIN_RESULTS_SHA
    assert hashlib.sha256(res_bytes[:PIN_RESULTS_PFX_LEN]).hexdigest() == PIN_RESULTS_PFX_SHA
    assert sha256_file(ROOT / "HANDOFF.md") == PIN_HANDOFF_SHA
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == PIN_CEGAR_B8
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == PIN_CEGAR_P4B11

    track_cnt = verify_manifest(TRACK / "SHA256SUMS")
    assert track_cnt == 113, f"expected 113 track SHA entries, got {track_cnt}"
    check_hygiene(TRACK)

    tot_bytes = sum(p.stat().st_size for p in TRACK.rglob("*") if p.is_file())
    proof_bytes = sum(p.stat().st_size for p in (TRACK / "proofs").rglob("*") if p.is_file())

    vp = TRACK / "verify_proj13_complete_r10.py"
    tree = ast.parse(vp.read_text(encoding="utf-8"), filename=str(vp))
    allowed = {"argparse", "ast", "collections", "copy", "gzip", "itertools", "json", "os", "pathlib", "subprocess", "sys", "time"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                assert al.name.split(".")[0] in allowed, f"disallowed import {al.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module and node.module.split(".")[0] in allowed, f"disallowed from {node.module}"
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float constant {node.value} at L{node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            # Only allowed in check_ast_source_hygiene (isinstance(node.value, float))
            assert 89 <= node.lineno <= 104, f"float builtin outside AST checker at L{node.lineno}"

    assert subprocess.run([PY, "-O", "-B", str(vp)], capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp)], env=dict(os.environ, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp), "--bogus"], capture_output=True).returncode != 0

    print(f"[Step 1 PASS] {frozen_cnt}/699 frozen + {track_cnt}/113 track SHA OK; "
          f"tot={tot_bytes:,} B (proofs={proof_bytes:,} B); AST stdlib+0-float; 3/3 guards rejected ({time.time()-t0:.2f}s)")


# ==================== INDEPENDENT EXACT Z[omega] CABELLO + CORE AUDIT ====================

def zw_conj(z): return (z[0] - z[1], -z[1])
def zw_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])
def zw_orth(u, v):
    s0 = s1 = 0
    for ui, vi in zip(u, v):
        p = zw_mul(zw_conj(ui), vi)
        s0 += p[0]; s1 += p[1]
    return s0 == 0 and s1 == 0


def build_cabello():
    z0, z1, zm1, zw, zmw, zw2, zmw2 = (0,0), (1,0), (-1,0), (0,1), (0,-1), (-1,-1), (1,1)
    rays = [
        (z1,z0,z0), (z0,z1,z0), (z0,z0,z1),
        (z1,z1,z1), (z1,zw,zw2), (z1,zw2,zw),
        (zm1,z1,z1), (zm1,zw,zw2), (zm1,zw2,zw),
        (z1,zm1,z1), (z1,zmw,zw2), (z1,zmw2,zw),
        (z1,z1,zm1), (z1,zw,zmw2), (z1,zw2,zmw),
    ]
    A = [(0,1,2), (3,4,5), (6,7,8), (9,10,11), (12,13,14)]
    B = []
    for p in range(3):
        for ph, mph in ((z1, zm1), (zw, zmw), (zw2, zmw2)):
            if p == 0: r1, r2 = (z0, z1, ph), (z0, z1, mph)
            elif p == 1: r1, r2 = (z1, z0, ph), (z1, z0, mph)
            else: r1, r2 = (z1, ph, z0), (z1, mph, z0)
            i1 = len(rays); rays.append(r1)
            i2 = len(rays); rays.append(r2)
            B.append((p, i1, i2))
    assert len(rays) == 33
    adj = [set() for _ in range(33)]
    edges = set()
    for i in range(33):
        for j in range(i + 1, 33):
            if zw_orth(rays[i], rays[j]):
                adj[i].add(j); adj[j].add(i); edges.add((i, j))
    assert len(edges) == 78
    # Exhaustive 243-word game check (full + drop B_0)
    def surv(blist):
        c = 0
        for w in itertools.product(range(3), repeat=5):
            ar = [A[x][w[x]] for x in range(5)]
            if not any(all(any(bt[b] in adj[r] for r in ar) for b in range(3)) for bt in blist):
                c += 1
        return c
    assert surv(B) == 0 and surv(B[1:]) == 8
    return {"R": 33, "adj": adj, "edges": edges, "A": A, "B": B}


def hom_exists(cR, cadj, tR, tadj):
    order = []; placed = set()
    while len(order) < cR:
        v = max((v for v in range(cR) if v not in placed),
                key=lambda x: (sum(1 for u in cadj[x] if u in placed), len(cadj[x]), -x))
        order.append(v); placed.add(v)
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in cadj[v] if pos[u] < pos[v]] for v in order]
    all_t = list(range(tR))
    asg = [-1] * cR
    def bt(i):
        if i == cR: return True
        bn = back[i]
        cands = all_t if not bn else set.intersection(*(tadj[asg[u]] for u in bn))
        v = order[i]
        for t in cands:
            asg[v] = t
            if bt(i + 1): return True
        asg[v] = -1
        return False
    return bt(0)


def rev_ldlt_spd_frac(k, flat):
    """Independent reverse-pivoted exact Fraction LDL^T + full L D L^T == M reconstruction!"""
    assert len(flat) == k * (k + 1) // 2
    A = [[0] * k for _ in range(k)]
    pos = 0
    for i in range(k):
        for j in range(i, k):
            v = flat[pos]; assert type(v) is int
            A[i][j] = A[j][i] = v; pos += 1
    # Reverse permutation (k-1 .. 0)
    M = [[Fraction(A[k - 1 - i][k - 1 - j]) for j in range(k)] for i in range(k)]
    L = [[Fraction(1 if i == j else 0) for j in range(k)] for i in range(k)]
    D = [Fraction(0)] * k
    for j in range(k):
        s = M[j][j] - sum(D[r] * L[j][r] * L[j][r] for r in range(j))
        assert s > 0, f"rev LDL^T pivot {j} <= 0"
        D[j] = s
        for i in range(j + 1, k):
            L[i][j] = (M[i][j] - sum(D[r] * L[i][r] * L[j][r] for r in range(j))) / D[j]
    for i in range(k):
        for j in range(k):
            assert sum(D[r] * L[i][r] * L[j][r] for r in range(k)) == M[i][j]
    return A


def verify_pure_orth_core_indep(path: Path, cab):
    obj = json.loads(path.read_text(encoding="utf-8"))
    meth = obj["method"]
    assert meth in ("M_lp", "pole_4basis", "regamma_sdp"), f"non pure-orth core {meth}"
    R = obj["R"]; assert type(R) is int and R >= 3
    eset = set(); adj = [set() for _ in range(R)]
    for u, v in obj["edges"]:
        assert type(u) is int and type(v) is int and 0 <= u < R and 0 <= v < R and u != v
        a, b = (u, v) if u < v else (v, u)
        assert (a, b) not in eset
        eset.add((a, b)); adj[a].add(b); adj[b].add(a)

    if meth == "M_lp":
        tris = []
        for a, b, c in obj["tris"]:
            assert type(a) is int and type(b) is int and type(c) is int and 0 <= a < b < c < R
            assert (a, b) in eset and (a, c) in eset and (b, c) in eset
            tris.append((a, b, c))
        C = 0; cm = defaultdict(int)
        def addM(u, v, w):
            nonlocal C
            if u == v: C += w
            else:
                a, b = (u, v) if u < v else (v, u)
                if (a, b) not in eset: cm[(a, b)] += w
        for a, b, v, w in obj["mu"]:
            assert type(w) is int and w >= 0 and ((a, b) if a < b else (b, a)) in eset and 0 <= v < R
            C += w; addM(a, v, -w); addM(b, v, -w)
        for a, b, c, d, w in obj["nu"]:
            assert type(w) is int and w >= 0 and ((a, b) if a < b else (b, a)) in eset and ((c, d) if c < d else (d, c)) in eset
            C -= w; addM(a, c, w); addM(a, d, w); addM(b, c, w); addM(b, d, w)
        for ti, v, w in obj["alpha"]:
            assert type(w) is int and 0 <= ti < len(tris) and 0 <= v < R
            C -= w
            for u in tris[ti]: addM(u, v, w)
        rhs = C + sum(val for val in cm.values() if val > 0)
        assert rhs < 0, f"M_lp {path.name} rhs={rhs} >= 0"
        if "exact_summary" in obj:
            assert obj["exact_summary"]["rhs"] == rhs
    elif meth == "regamma_sdp":
        tris = [tuple(t) for t in obj["tris"]]
        for a, b, c in tris:
            for u, v in ((a, b), (a, c), (b, c)):
                assert ((u, v) if u < v else (v, u)) in eset
        C = 0; cm = defaultdict(int); ct = defaultdict(int)
        def addm(u, v, w):
            nonlocal C
            if w == 0: return
            if u == v: C += w; return
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in eset: cm[(a, b)] += w
        def addt(u, v, w, coef):
            if coef == 0: return
            u, v, w = sorted((u, v, w))
            if u == v: addm(u, w, coef); return
            if v == w: addm(u, v, coef); return
            if (u, v) in eset or (u, w) in eset or (v, w) in eset: return
            ct[(u, v, w)] += coef
        if obj.get("Z_M") is not None:
            ZM = rev_ldlt_spd_frac(R, obj["Z_M"])
            for i in range(R):
                if ZM[i][i]: C += 2 * ZM[i][i]
                for j in range(i + 1, R):
                    if ZM[i][j]:
                        w = 2 * ZM[i][j]; addm(i, j, 3 * w); C -= w
        for ent in obj.get("Z_u", []):
            u = ent["u"]; Su = ent["S"]
            Zu = rev_ldlt_spd_frac(len(Su), ent["upper"])
            for i in range(len(Su)):
                if Zu[i][i]: addt(u, Su[i], Su[i], Zu[i][i])
                for j in range(i + 1, len(Su)):
                    if Zu[i][j]: addt(u, Su[i], Su[j], 2 * Zu[i][j])
        for a, b, v, w in obj.get("mu", []):
            assert w >= 0 and ((a, b) if a < b else (b, a)) in eset
            C += w; addm(a, v, -w); addm(b, v, -w)
        for a, b, c, d, w in obj.get("nu", []):
            assert w >= 0 and ((a, b) if a < b else (b, a)) in eset and ((c, d) if c < d else (d, c)) in eset
            C -= w; addm(a, c, w); addm(a, d, w); addm(b, c, w); addm(b, d, w)
        for ti, v, w in obj.get("alpha", []):
            C -= w
            for u in tris[ti]: addm(u, v, w)
        for ti, u, w, val in obj.get("beta", []):
            t0, t1, t2 = tris[ti]
            addt(u, t0, w, val); addt(u, t1, w, val); addt(u, t2, w, val); addm(u, w, -val)
        rhs = C + sum(v for v in cm.values() if v > 0) + sum(abs(v) for v in ct.values())
        assert rhs < 0, f"regamma_sdp {path.name} rhs={rhs} >= 0"
    else:  # pole_4basis
        def replay_p4(nd, par):
            par = list(par)
            def find(x):
                while par[x] != x: x = par[x]
                return x
            def orth(u, v):
                ru, rv = find(u), find(v)
                return any((find(a) == ru and find(b) == rv) or (find(a) == rv and find(b) == ru) for a, b in eset)
            def merge(u, v):
                ru, rv = find(u), find(v)
                if ru != rv: par[max(ru, rv)] = min(ru, rv)
            for st in nd.get("steps", []):
                r = st["rule"]
                if r == "pole":
                    u, v, ww = st["tri"]; x, w = st["x"], st["w"]
                    assert orth(u, v) and orth(u, ww) and orth(v, ww) and find(ww) == find(w) and orth(x, u) and orth(x, v)
                    merge(x, w)
                else:
                    assert r == "4basis"
                    e0, e1, e2 = st["b0"]; u0, u1, e2p = st["b1"]; x, y, z = st["b2"]; xp, w, t = st["b3"]
                    for a, b, c in (st["b0"], st["b1"], st["b2"], st["b3"]):
                        assert orth(a, b) and orth(a, c) and orth(b, c)
                    assert find(e2) == find(e2p) and find(x) == find(xp)
                    assert orth(z, e0) and orth(y, u0) and orth(t, e1) and orth(w, u1)
                    merge(u0, e1); merge(u1, e0)
            k = nd["kind"]
            if k == "leaf":
                a, b = nd["contra_edge"]
                assert ((a, b) if a < b else (b, a)) in eset and find(a) == find(b)
            elif k == "split_c4":
                a, b = nd["pair1"]; c, d = nd["pair2"]
                assert orth(a, c) and orth(a, d) and orth(b, c) and orth(b, d)
                p1 = list(par); p1[max(find(a), find(b))] = min(find(a), find(b))
                p2 = list(par); p2[max(find(c), find(d))] = min(find(c), find(d))
                replay_p4(nd["left"], p1); replay_p4(nd["right"], p2)
            else:
                assert k == "split_2zero"
                t1, t2 = nd["t1"], nd["t2"]; x1, y1 = nd["e1"]; x2, y2 = nd["e2"]
                assert x1 in t1 and x2 in t1 and x1 != x2 and y1 in t2 and y2 in t2 and y1 != y2 and orth(x1, y1) and orth(x2, y2)
                p1 = list(par); p1[max(find(x2), find(y1))] = min(find(x2), find(y1))
                p2 = list(par); p2[max(find(x1), find(y2))] = min(find(x1), find(y2))
                replay_p4(nd["left"], p1); replay_p4(nd["right"], p2)
        replay_p4(obj["proof"], range(R))

    assert not hom_exists(R, adj, cab["R"], cab["adj"]), f"core {path.name} embeds into Cabello 5x9!"
    return {"R": R, "edges": sorted(eset), "adj": adj, "method": meth}


# ==================== INDEPENDENT CANONICAL CENSUS, CNF REBUILD & PURE-RUP LRAT ====================

def enum_k22_canonical_indep(m, n, d):
    """Independent canonical enumeration of A-A-disjoint K_{2,2}-free E in {0,1,3}^{m x n}."""
    n_non = n - d
    perms = [p1 + p2 for p1 in itertools.permutations(range(d)) for p2 in itertools.permutations(range(d, m))]
    def canon(cols):
        return min(tuple(sorted(tuple(sorted(p[x] for x in c)) for c in cols)) for p in perms)
    tris = list(itertools.combinations(range(m), 3))
    pairs = list(itertools.combinations(range(m), 2))
    tri_sets = set()
    def bt3(i, ue, cur):
        c = canon(cur)
        if c in tri_sets: return
        tri_sets.add(c)
        if len(cur) == n_non: return
        for j in range(i, len(tris)):
            t = tris[j]; te = {(t[0], t[1]), (t[0], t[2]), (t[1], t[2])}
            if not (ue & te): bt3(j + 1, ue | te, cur + (t,))
    bt3(0, set(), ())
    w23 = set()
    for tp in sorted(tri_sets):
        ue = {e for t in tp for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
        rem_e = [e for e in pairs if e not in ue]
        cap = n_non - len(tp)
        def bt2(i, cur):
            c = canon(tp + cur)
            if c in w23: return
            w23.add(c)
            if len(cur) == cap: return
            for j in range(i, len(rem_e)): bt2(j + 1, cur + (rem_e[j],))
        bt2(0, ())
    tail_opts = [()] + [(x,) for x in range(m)]
    out = []
    for p in sorted(w23):
        rem = n_non - len(p)
        stab = [pm for pm in perms if tuple(sorted(tuple(sorted(pm[x] for x in c)) for c in p)) == p]
        seen = set()
        for tl in itertools.combinations_with_replacement(tail_opts, rem):
            b = min(tuple(sorted(tuple(pm[x] for x in c) for c in tl)) for pm in stab)
            if b not in seen:
                seen.add(b)
                nc = list(p) + list(b)
                E = [[0] * n for _ in range(m)]
                for i in range(d): E[i][i] = 3
                for j, col in enumerate(nc):
                    for x in col: E[x][d + j] = 1
                sab = 3 * d + sum(len(col) for col in nc)
                out.append({"idx": len(out), "S_AB": sab, "non_cols": [list(c) for c in nc], "E": E})
    return out


def build_a0star_cnf_indep(n_bob, part):
    c0, c1, c2 = part
    p_of_y = [0] * c0 + [1] * c1 + [2] * c2
    nv = 0
    Z = {}; AA0 = {}
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                for b in range(3):
                    nv += 1; Z[(x, a, y, b)] = nv
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                nv += 1; AA0[(x, a, p)] = nv
    cls = []
    for x in range(1, 5):
        for a in range(3):
            for y in range(n_bob):
                p = p_of_y[y]
                cls.append([-Z[(x, a, y, 0)], AA0[(x, a, p)]])
                cls.append([Z[(x, a, y, 0)], -AA0[(x, a, p)]])
    zps = [p for p in range(3) if part[p] == 0]
    for x in range(1, 5):
        if zps:
            sh = []
            for a0 in range(3):
                for ps in zps:
                    nv += 1; sv = nv; sh.append(sv)
                    for a in range(3):
                        for p in range(3):
                            cls.append([-sv, AA0[(x, a, p)] if (a == a0 and p != ps) else -AA0[(x, a, p)]])
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9): cls.append(sh + [-lits[i], -lits[j]])
        else:
            lits = [AA0[(x, a, p)] for a in range(3) for p in range(3)]
            for i in range(9):
                for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
    for x in range(1, 5):
        for y in range(n_bob):
            lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
            for i in range(9):
                for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                ys = [y for y in range(n_bob) if p_of_y[y] == p]
                gl = [Z[(x, a, y, b)] for y in ys for b in (1, 2)]
                for i in range(len(gl)):
                    for j in range(i + 1, len(gl)): cls.append([-gl[i], -gl[j]])
    waux = []
    for w in itertools.product(range(3), repeat=5):
        w0 = w[0]; ks = []
        for y in range(n_bob):
            p = p_of_y[y]; nv += 1; ky = nv; ks.append(ky)
            if w0 == p:
                c1l = [Z[(x, w[x], y, 0)] for x in range(1, 5)]
                cls.append([-ky] + c1l); waux.append((ky, [c1l]))
            else:
                c1l = [Z[(x, w[x], y, 1)] for x in range(1, 5)]
                c2l = [Z[(x, w[x], y, 2)] for x in range(1, 5)]
                cls.append([-ky] + c1l); cls.append([-ky] + c2l); waux.append((ky, [c1l, c2l]))
        cls.append(ks)
    eq_aux = []
    def add_lex(fn):
        nonlocal nv
        ps = [(Z[(x, a, y, b)], Z[fn(x, a, y, b)])
              for y in range(n_bob) for b in range(3) for x in range(1, 5) for a in range(3)
              if Z[(x, a, y, b)] != Z[fn(x, a, y, b)]][:60]
        if not ps: return
        pe = None
        for idx, (u, v) in enumerate(ps):
            cls.append([-u, v] if pe is None else [-pe, -u, v])
            if idx + 1 < len(ps):
                nv += 1; ne = nv
                if pe is None: cls.append([-u, -v, ne]); cls.append([u, v, ne])
                else: cls.append([-pe, -u, -v, ne]); cls.append([-pe, u, v, ne])
                eq_aux.append((ne, pe, u, v)); pe = ne
    for x0 in range(1, 4):
        add_lex(lambda x, a, y, b, x0=x0: (x0 + 1 if x == x0 else (x0 if x == x0 + 1 else x), a, y, b))
    for x0 in range(1, 5):
        for a0 in (0, 1):
            add_lex(lambda x, a, y, b, x0=x0, a0=a0: (x, (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a, y, b))
    off = 0
    for gs in (c0, c1, c2):
        for i in range(gs - 1):
            y0 = off + i
            add_lex(lambda x, a, y, b, y0=y0: (x, a, y0 + 1 if y == y0 else (y0 if y == y0 + 1 else y), b))
        off += gs
    if c0 == c1 and c0 > 0:
        add_lex(lambda x, a, y, b, c0=c0: (x, a, y + c0 if y < c0 else (y - c0 if y < 2 * c0 else y), b))
    if c1 == c2 and c1 > 0:
        add_lex(lambda x, a, y, b, c0=c0, c1=c1: (x, a, y + c1 if c0 <= y < c0 + c1 else (y - c1 if c0 + c1 <= y < n_bob else y), b))
    for y0 in range(n_bob):
        add_lex(lambda x, a, y, b, y0=y0: (x, a, y, (3 - b if b in (1, 2) else b) if y == y0 else b))
    return {"nv": nv, "cls": cls, "Z": Z, "AA0": AA0, "p_of_y": p_of_y, "word_aux": waux, "eq_aux": eq_aux}


def build_ematrix_cnf_indep(m, n, d, E_mat, lex_lim=80):
    nv = 0; Z = {}; S = {}; AA = {}
    for x in range(m):
        for a in range(3):
            for y in range(n):
                for b in range(3): nv += 1; Z[(x, a, y, b)] = nv
    for x in range(m):
        for y in range(n):
            if E_mat[x][y] == 1:
                for a in range(3):
                    for b in range(3): nv += 1; S[(x, a, y, b)] = nv
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3): nv += 1; AA[(x1, a1, x2, a2)] = nv
    def gAA(x1, a1, x2, a2): return AA[(x1, a1, x2, a2)] if x1 < x2 else AA[(x2, a2, x1, a1)]
    cls = []
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            lits = [AA[(x1, a1, x2, a2)] for a1 in range(3) for a2 in range(3)]
            for i in range(9):
                for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
    ar = [(x, a) for x in range(m) for a in range(3)]
    for i in range(len(ar)):
        x1, a1 = ar[i]
        for j in range(i + 1, len(ar)):
            x2, a2 = ar[j]
            cw = [(True if ar[k][0] == x1 else gAA(x1, a1, ar[k][0], ar[k][1]),
                   True if ar[k][0] == x2 else gAA(x2, a2, ar[k][0], ar[k][1]))
                  for k in range(len(ar)) if k != i and k != j]
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    cls.append([-v for v in (cw[p][0], cw[p][1], cw[q][0], cw[q][1]) if v is not True])
    oby = {}
    for y in range(n):
        ox = [x for x in range(m) if E_mat[x][y] == 1]; oby[y] = ox
        for x in range(m):
            e = E_mat[x][y]
            if e == 3:
                for a in range(3):
                    for b in range(3): cls.append([Z[(x, a, y, b)] if a != b else -Z[(x, a, y, b)]])
                for x2 in range(m):
                    if x2 == x: continue
                    for a2 in range(3):
                        for b in range(3):
                            av = gAA(x2, a2, x, b)
                            cls.append([-Z[(x2, a2, y, b)], av]); cls.append([Z[(x2, a2, y, b)], -av])
            elif e == 0:
                lits = [Z[(x, a, y, b)] for a in range(3) for b in range(3)]
                for i in range(9):
                    for j in range(i + 1, 9): cls.append([-lits[i], -lits[j]])
            elif e == 1:
                bf = ox.index(x)
                for a in range(3):
                    for b in range(3):
                        if b != bf: cls.append([-S[(x, a, y, b)]])
                opts = [S[(x, a0, y, bf)] for a0 in range(3)]; cls.append(opts)
                for i in range(3):
                    for j in range(i + 1, 3): cls.append([-opts[i], -opts[j]])
                for a0 in range(3):
                    sv = S[(x, a0, y, bf)]
                    for a in range(3):
                        for b in range(3):
                            cls.append([-sv, Z[(x, a, y, b)] if ((a == a0) ^ (b == bf)) else -Z[(x, a, y, b)]])
                    for x2 in range(m):
                        if x2 == x: continue
                        for a2 in range(3):
                            av = gAA(x2, a2, x, a0)
                            cls.append([-sv, -Z[(x2, a2, y, bf)], av]); cls.append([-sv, Z[(x2, a2, y, bf)], -av])
        for i in range(len(ox)):
            for j in range(i + 1, len(ox)):
                x1, x2 = ox[i], ox[j]
                for a1 in range(3):
                    for a2 in range(3):
                        cls.append([-S[(x1, a1, y, i)], -S[(x2, a2, y, j)], gAA(x1, a1, x2, a2)])
    for x in range(m):
        shy = [y for y in range(d, n) if E_mat[x][y] == 1]
        for a0 in range(3):
            if x < d:
                for y2 in shy:
                    b2 = oby[y2].index(x); sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == a0: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            for x2 in range(m):
                                if x2 == x: continue
                                for a2 in range(3):
                                    cls.append([-sv2, -gAA(x2, a2, x, b1p), -Z[(x2, a2, y2, b2p)]])
            for i in range(len(shy)):
                y1 = shy[i]; b1 = oby[y1].index(x); sv1 = S[(x, a0, y1, b1)]
                for j in range(i + 1, len(shy)):
                    y2 = shy[j]; b2 = oby[y2].index(x); sv2 = S[(x, a0, y2, b2)]
                    for b1p in range(3):
                        if b1p == b1: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            for x2 in range(m):
                                if x2 == x: continue
                                for a2 in range(3):
                                    cls.append([-sv1, -sv2, -Z[(x2, a2, y1, b1p)], -Z[(x2, a2, y2, b2p)]])
    for x in range(m):
        for a in range(3):
            for y in range(d, n):
                for b in range(3):
                    gd = [S[(x, a, y, b)]] if E_mat[x][y] == 1 else []
                    wl = [(xw, aw) for xw in range(m) for aw in range(3) if (xw, aw) != (x, a)]
                    for p in range(len(wl)):
                        x1, a1 = wl[p]; e1 = True if x1 == x else gAA(x, a, x1, a1); z1 = Z[(x1, a1, y, b)]
                        for q in range(p + 1, len(wl)):
                            x2, a2 = wl[q]; e2 = True if x2 == x else gAA(x, a, x2, a2); z2 = Z[(x2, a2, y, b)]
                            c = [-z1, -z2] + gd
                            if e1 is not True: c.append(-e1)
                            if e2 is not True: c.append(-e2)
                            cls.append(c)
    eq_aux = []
    okeys = (
        [("S", x, a, y, oby[y].index(x)) for y in range(d, n) for x in oby[y] for a in range(3)]
        + [("AA", x1, a1, x2, a2) for x1 in range(m) for x2 in range(x1 + 1, m) for a1 in range(3) for a2 in range(3)]
        + [("Z", x, a, y, b) for y in range(d, n) for x in range(m) for a in range(3) for b in range(3)]
    )
    def k2v(k): return S[k[1:]] if k[0] == "S" else (gAA(*k[1:]) if k[0] == "AA" else Z[k[1:]])
    def add_lex(mk):
        nonlocal nv
        ps = [(k2v(k), k2v(mk(k))) for k in okeys if k2v(k) != k2v(mk(k))][:lex_lim]
        if not ps: return
        pe = None
        for idx, (u, v) in enumerate(ps):
            cls.append([-u, v] if pe is None else [-pe, -u, v])
            if idx + 1 < len(ps):
                nv += 1; ne = nv
                if pe is None: cls.append([-u, -v, ne]); cls.append([u, v, ne])
                else: cls.append([-pe, -u, -v, ne]); cls.append([-pe, u, v, ne])
                eq_aux.append((ne, pe, u, v)); pe = ne
    for x0 in range(m):
        for a0 in (0, 1):
            def mk1(k, x0=x0, a0=a0):
                sw = lambda x, a: (a0 + 1 if a == a0 else (a0 if a == a0 + 1 else a)) if x == x0 else a
                if k[0] == "S": return ("S", k[1], sw(k[1], k[2]), k[3], k[4])
                if k[0] == "AA": return ("AA", k[1], sw(k[1], k[2]), k[3], sw(k[3], k[4]))
                return ("Z", k[1], sw(k[1], k[2]), k[3], k[4])
            add_lex(mk1)
    for y0 in range(d, n):
        for b0 in range(len(oby[y0]), 2):
            def mk2(k, y0=y0, b0=b0):
                if k[0] == "Z" and k[3] == y0:
                    b = k[4]; return ("Z", k[1], k[2], k[3], b0 + 1 if b == b0 else (b0 if b == b0 + 1 else b))
                return k
            add_lex(mk2)
    for grp in (range(d), range(d, m)):
        gl = list(grp)
        for i in range(len(gl)):
            for j in range(i + 1, len(gl)):
                x1, x2 = gl[i], gl[j]
                if all(E_mat[x1][y] == E_mat[x2][y] for y in range(d, n)):
                    bs = {y: (oby[y].index(x1), oby[y].index(x2)) for y in range(d, n) if E_mat[x1][y] == 1}
                    def mk3(k, x1=x1, x2=x2, bs=bs):
                        rx = lambda x: x2 if x == x1 else (x1 if x == x2 else x)
                        if k[0] == "AA": return ("AA", rx(k[1]), k[2], rx(k[3]), k[4])
                        x, a, y, b = k[1:]
                        if y in bs:
                            i1, i2 = bs[y]; b = i2 if b == i1 else (i1 if b == i2 else b)
                        return (k[0], rx(x), a, y, b)
                    add_lex(mk3)
    for y1 in range(d, n):
        for y2 in range(y1 + 1, n):
            if all(E_mat[x][y1] == E_mat[x][y2] for x in range(m)):
                def mk4(k, y1=y1, y2=y2):
                    if k[0] in ("S", "Z"):
                        y = k[3]; return (k[0], k[1], k[2], y2 if y == y1 else (y1 if y == y2 else y), k[4])
                    return k
                add_lex(mk4)
    waux = []
    for w in itertools.product(range(3), repeat=m):
        ks = []
        for y in range(n):
            nv += 1; ky = nv; ks.append(ky); bls = []
            for b in range(3):
                bl = [Z[(x, w[x], y, b)] for x in range(m)]
                cls.append([-ky] + bl); bls.append(bl)
            waux.append((ky, bls))
        cls.append(ks)
    pslot = {}; nxt = 3 * m
    for y in range(d, n):
        for b in range(len(oby[y]), 3): pslot[(y, b)] = nxt; nxt += 1
    return {"nv": nv, "cls": cls, "Z": Z, "S": S, "AA": AA, "oby": oby, "pslot": pslot,
            "n_slots": nxt, "m": m, "n": n, "d": d, "word_aux": waux, "eq_aux": eq_aux}


def e2l_a0star(enc):
    Z, AA0, py = enc["Z"], enc["AA0"], enc["p_of_y"]
    e2l = {}
    for x in range(5):
        for i in range(3):
            for j in range(i + 1, 3): e2l[(3 * x + i, 3 * x + j)] = True
    for y in range(8):
        rs = [py[y], 15 + 2 * y, 15 + 2 * y + 1]
        for i in range(3):
            for j in range(i + 1, 3):
                a, b = (rs[i], rs[j]) if rs[i] < rs[j] else (rs[j], rs[i])
                e2l[(a, b)] = True
    for x in range(1, 5):
        for a in range(3):
            for p in range(3): e2l[(p, 3 * x + a)] = AA0[(x, a, p)]
            for y in range(8):
                for b in (1, 2): e2l[(3 * x + a, 15 + 2 * y + b - 1)] = Z[(x, a, y, b)]
    return e2l


def e2l_ematrix(enc):
    m, d, n, Z, AA, oby, pslot = enc["m"], enc["d"], enc["n"], enc["Z"], enc["AA"], enc["oby"], enc["pslot"]
    e2l = {}
    for x in range(m):
        for i in range(3):
            for j in range(i + 1, 3): e2l[(3 * x + i, 3 * x + j)] = True
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3): e2l[(3 * x1 + a1, 3 * x2 + a2)] = AA[(x1, a1, x2, a2)]
    for y in range(d, n):
        ps = [pslot[(y, b)] for b in range(len(oby[y]), 3)]
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)): e2l[(ps[i], ps[j])] = True
        for b in range(len(oby[y]), 3):
            vs = pslot[(y, b)]
            for x in range(m):
                for a in range(3): e2l[(3 * x + a, vs)] = Z[(x, a, y, b)]
    return e2l


def replay_pure_rup_lrat(nv, clauses, text):
    db = {i: tuple(c) for i, c in enumerate(clauses, 1)}
    max_cid = len(clauses)
    asg = [0] * (nv + 1)
    done = False; n_lines = 0
    for raw in text.splitlines():
        s = raw.strip()
        if not s: continue
        n_lines += 1
        toks = s.split()
        if toks[0] == "d" or toks[1] == "d":
            assert toks[-1] == "0"
            for h in (toks[1:-1] if toks[0] == "d" else toks[2:-1]):
                cid = int(h); assert cid in db; del db[cid]
            continue
        assert not done
        cid = int(toks[0]); assert cid > max_cid and toks[-1] == "0"
        zp = toks.index("0", 1)
        new_cl = [int(t) for t in toks[1:zp]]
        hints = [int(t) for t in toks[zp + 1:-1]]
        assert all(l != 0 and abs(l) <= nv for l in new_cl)
        assert all(h > 0 for h in hints)  # pure-RUP only!
        trail = []; conflict = False
        for lit in new_cl:
            v = abs(lit); nv_val = -1 if lit > 0 else 1
            if asg[v] == 0: asg[v] = nv_val; trail.append(v)
            elif asg[v] != nv_val: conflict = True; break
        if not conflict:
            for h in hints:
                cl = db[h]; ul = 0; sat = False; nu = 0
                for lit in cl:
                    av = asg[abs(lit)]
                    if av == 0:
                        ul = lit; nu += 1
                        if nu > 1: break
                    elif (lit > 0 and av == 1) or (lit < 0 and av == -1):
                        sat = True; break
                if sat: continue
                if nu == 0: conflict = True; break
                assert nu == 1
                asg[abs(ul)] = 1 if ul > 0 else -1; trail.append(abs(ul))
        for v in trail: asg[v] = 0
        assert conflict, f"RUP fail at cid={cid}"
        db[cid] = tuple(new_cl); max_cid = cid
        if not new_cl: done = True
    assert done
    return n_lines


def step2_and_step3_exact():
    t0 = time.time()
    cab = build_cabello()
    # Positive control Cabello 5x9 on BOTH encoders
    ctrl = json.loads((TRACK / "results/control_cabello_r10.json").read_text(encoding="utf-8"))
    def is_o(r1, r2): return ((r1, r2) if r1 < r2 else (r2, r1)) in cab["edges"]
    ac = ctrl["a0star_control"]
    A0, B0 = ac["A_ord"], ac["B_ord"]
    assert sorted(tuple(sorted(x)) for x in A0) == sorted(tuple(sorted(x)) for x in cab["A"])
    assert sorted(tuple(sorted(x)) for x in B0) == sorted(tuple(sorted(x)) for x in cab["B"])
    enc0 = build_a0star_cnf_indep(9, (3, 3, 3))
    assert enc0["nv"] == ac["n_vars"] and len(enc0["cls"]) == ac["n_clauses"] == 9952
    v0 = {}
    for x in range(1, 5):
        for a in range(3):
            for p in range(3): v0[enc0["AA0"][(x, a, p)]] = is_o(A0[x][a], A0[0][p])
            for y in range(9):
                for b in range(3): v0[enc0["Z"][(x, a, y, b)]] = is_o(A0[x][a], B0[y][b])
    for ky, grps in enc0["word_aux"]: v0[ky] = all(any(v0[v] for v in g) for g in grps)
    for ne, pe, u, v in enc0["eq_aux"]: v0[ne] = (True if pe is None else v0[pe]) and (v0[u] == v0[v])
    assert all(any(v0[abs(l)] if l > 0 else not v0[abs(l)] for l in c) for c in enc0["cls"])

    ec = ctrl["ematrix_control"]
    E_cab = [[1] * 9] + [[0] * 9 for _ in range(4)]
    A1, B1 = ec["A_ord"], ec["B_ord"]
    assert sorted(tuple(sorted(x)) for x in A1) == sorted(tuple(sorted(x)) for x in cab["A"])
    assert sorted(tuple(sorted(x)) for x in B1) == sorted(tuple(sorted(x)) for x in cab["B"])
    enc1 = build_ematrix_cnf_indep(5, 9, 0, E_cab, 80)
    assert enc1["nv"] == ec["n_vars"] and len(enc1["cls"]) == ec["n_clauses"] == 72790
    v1 = {}
    for x in range(5):
        for a in range(3):
            for y in range(9):
                for b in range(3): v1[enc1["Z"][(x, a, y, b)]] = is_o(A1[x][a], B1[y][b])
    for y in range(9):
        for a in range(3):
            for b in range(3): v1[enc1["S"][(0, a, y, b)]] = (b == 0 and A1[0][a] == B1[y][0])
    for x1 in range(5):
        for x2 in range(x1 + 1, 5):
            for a1 in range(3):
                for a2 in range(3): v1[enc1["AA"][(x1, a1, x2, a2)]] = is_o(A1[x1][a1], A1[x2][a2])
    for ne, pe, u, v in enc1["eq_aux"]: v1[ne] = (True if pe is None else v1[pe]) and (v1[u] == v1[v])
    for ky, bls in enc1["word_aux"]: v1[ky] = all(any(v1[v] for v in bl) for bl in bls)
    assert all(any(v1[abs(l)] if l > 0 else not v1[abs(l)] for l in c) for c in enc1["cls"])

    # Independent canonical E-matrix census
    mats = {}
    exp_d58 = {0: 3789, 1: 7904, 2: 6460, 3: 2535, 4: 500, 5: 50}
    exp_d67 = {0: 5962, 1: 10235, 2: 6666, 3: 2072, 4: 349, 5: 39, 6: 4}
    for d, exp in exp_d58.items():
        mats[(5, 8, d)] = enum_k22_canonical_indep(5, 8, d)
        assert len(mats[(5, 8, d)]) == exp
    for d, exp in exp_d67.items():
        mats[(6, 7, d)] = enum_k22_canonical_indep(6, 7, d)
        assert len(mats[(6, 7, d)]) == exp

    # All 78 harvested R10 M_lp cores
    cert_files = sorted((TRACK / "certs").glob("*.json"))
    assert len(cert_files) == 78
    core_cache = {}
    for fp in cert_files:
        cid = f"round10/proj13_complete/certs/{fp.name}"
        core_cache[cid] = verify_pure_orth_core_indep(fp, cab)
    print(f"[Step 2 PASS] Cabello 5x9 (9,952 + 72,790 cls SAT), census (5x8=21,238, 6x7=25,327), "
          f"78/78 R10 M_lp cores exact (0 Cabello homs) ({time.time()-t0:.2f}s)")

    # Step 3: Replay ALL 26/26 proof bundles!
    t1 = time.time()
    def get_core(cid):
        if cid not in core_cache:
            core_cache[cid] = verify_pure_orth_core_indep(ROOT / cid, cab)
        return core_cache[cid]

    def build_lazy(cinfo, phi, n_slots, e2l):
        assert len(phi) == cinfo["R"] and all(type(v) is int and 0 <= v < n_slots for v in phi)
        lits = set()
        for u, v in cinfo["edges"]:
            tu, tv = phi[u], phi[v]; assert tu != tv
            a, b = (tu, tv) if tu < tv else (tv, tu)
            lv = e2l[(a, b)]
            if lv is not True: lits.add(-lv)
        return sorted(lits)

    # 3a: A_0-star 9 pure + (3,3,2)
    b9 = json.loads(gzip.open(TRACK / "proofs/a0star_9pure.bundle.json.gz", "rt", encoding="utf-8").read())
    parts9 = set(); steps9 = 0
    for rec in b9["proofs"]:
        pt = tuple(rec["part"]); assert pt not in parts9; parts9.add(pt)
        enc = build_a0star_cnf_indep(8, pt)
        assert enc["nv"] == rec["n_vars"] and len(enc["cls"]) == rec["n_clauses"]
        st = replay_pure_rup_lrat(enc["nv"], enc["cls"], rec["lrat_text"])
        assert st == rec["lrat_steps"]; steps9 += st
    assert len(parts9) == 9 and (3, 3, 2) not in parts9 and steps9 == 58782

    b332 = json.loads(gzip.open(TRACK / "proofs/a0star_332_uncond.bundle.json.gz", "rt", encoding="utf-8").read())
    enc3 = build_a0star_cnf_indep(8, (3, 3, 2))
    e2l3 = e2l_a0star(enc3)
    cls3 = list(enc3["cls"])
    for rec in b332["lazy_lemmas"]:
        cls3.append(build_lazy(get_core(rec["core_id"]), rec["phi"], 31, e2l3))
    s332 = replay_pure_rup_lrat(enc3["nv"], cls3, b332["lrat_text"])
    assert len(b332["lazy_lemmas"]) == 103 and s332 == 126525

    # 3b: All 24 complete-stratum E-matrix bundles
    pfiles = sorted((TRACK / "proofs").iterdir())
    assert len(pfiles) == 26
    sfiles = [p for p in pfiles if p.name.startswith("stratum_")]
    assert len(sfiles) == 24
    tot_mats = tot_steps = tot_lazy = 0
    verified = {}
    for fp in sfiles:
        bd = json.loads(gzip.open(fp, "rt", encoding="utf-8").read())
        m, n, d, sab, ll = bd["m"], bd["n"], bd["d"], bd["S_AB"], bd["lex_limit"]
        exp_items = {it["idx"]: it for it in mats[(m, n, d)] if it["S_AB"] == sab}
        assert len(exp_items) == bd["n_expected"] == len(bd["proofs"])
        seen = set(); st_steps = st_lazy = 0
        for rec in bd["proofs"]:
            mi = rec["mat_idx"]; assert mi in exp_items and mi not in seen; seen.add(mi)
            it = exp_items[mi]; assert rec["non_cols"] == it["non_cols"]
            enc = build_ematrix_cnf_indep(m, n, d, it["E"], ll)
            assert enc["nv"] == rec["n_vars"] and len(enc["cls"]) == rec["n_base_clauses"]
            allc = list(enc["cls"])
            if rec["lazy_lemmas"]:
                e2l = e2l_ematrix(enc)
                for lrec in rec["lazy_lemmas"]:
                    allc.append(build_lazy(get_core(lrec["core_id"]), lrec["phi"], enc["n_slots"], e2l))
            st = replay_pure_rup_lrat(enc["nv"], allc, rec["lrat_text"])
            assert st == rec["lrat_steps"]
            st_steps += st; st_lazy += len(rec["lazy_lemmas"])
        assert seen == set(exp_items.keys())
        verified[(m, n, d, sab)] = (len(seen), st_steps, st_lazy)
        tot_mats += len(seen); tot_steps += st_steps; tot_lazy += st_lazy

    assert tot_mats == 191 and tot_lazy == 744 and tot_steps == 515564
    assert steps9 + s332 + tot_steps == 700871 and 103 + tot_lazy == 847

    # Deep reconciliation of frontier_sweep & stratum_table
    cs = json.loads((TRACK / "results/complete_strata_r10.json").read_text(encoding="utf-8"))
    assert cs["survivor_alerts"] == []
    fst = cs["frontier_sweep_totals"]; fsd = cs["frontier_sweep_details"]
    assert len(fsd) == fst["matrices_sampled"] == 86 and fst["survived"] == 0
    assert sum(r["mods"] for r in fsd) == fst["models"] == 988
    assert sum(r["b_co"] for r in fsd) == fst["killed_core"] == 563
    assert sum(r["b_lp"] for r in fsd) == fst["killed_mlp"] == 425
    assert sum(r["b_sdp"] for r in fsd) == fst["killed_sdp"] == 0
    assert sum(r["surv"] for r in fsd) == 0
    print(f"[Step 3 PASS] 26/26 LRAT bundles replayed (10/10 A_0-star + 24/24 strata = 191 mats; "
          f"700,871 pure-RUP steps, 847 lazy core lemmas, {len(core_cache)} total cores verified); "
          f"frontier 86/988/0 reconciled ({time.time()-t1:.2f}s)")


def step4_cli_tampers():
    t0 = time.time()
    # Lightweight temp mirror: symlink frozen rounds + unmodified proof bundles, replace only the single tampered file!
    def run_tamper(name, rel_to_copy, mutate_fn):
        with tempfile.TemporaryDirectory(prefix=f"audit_r10_p13_{name}_") as td:
            r_root = Path(td) / "repo"
            r_root.mkdir()
            for d in ROOT.iterdir():
                if d.name != "round10":
                    (r_root / d.name).symlink_to(d)
            r10 = r_root / "round10"; r10.mkdir()
            tr = r10 / "proj13_complete"; tr.mkdir()
            for item in TRACK.iterdir():
                if item.name == "verify_proj13_complete_r10.py":
                    shutil.copy2(item, tr / item.name)
                elif item.is_dir():
                    sub = tr / item.name; sub.mkdir()
                    for f in item.iterdir():
                        (sub / f.name).symlink_to(f)
                else:
                    (tr / item.name).symlink_to(item)
            # Materialize target file so we mutate ONLY the copy
            tgt = tr / rel_to_copy
            src_real = TRACK / rel_to_copy
            tgt.unlink()
            shutil.copy2(src_real, tgt)
            mutate_fn(tgt)
            res = subprocess.run([PY, "-B", str(tr / "verify_proj13_complete_r10.py")], capture_output=True, text=True)
            assert res.returncode != 0, f"HOSTILE TAMPER NOT REJECTED: {name}"

    def load_gz(p): return json.loads(gzip.open(p, "rt", encoding="utf-8").read())
    def save_gz(p, obj):
        with gzip.open(p, "wt", encoding="utf-8") as f: json.dump(obj, f)

    def assert_ne(a, b):
        assert a != b, "tamper mutator was a no-op!"

    c0_rel = "certs/r10_a0star_mlp_01_27v57e.json"
    tampers = [
        ("ctrl_bad_E", "results/control_cabello_r10.json",
         lambda p: p.write_text(json.dumps({**json.loads(p.read_text()), "cabello_E": 77}))),
        ("ctrl_bad_Aord", "results/control_cabello_r10.json",
         lambda p: (lambda d: (d["a0star_control"]["A_ord"][1].__setitem__(0, d["a0star_control"]["A_ord"][2][0]), p.write_text(json.dumps(d))))(json.loads(p.read_text()))),
        ("mlp_corrupt_alpha", c0_rel,
         lambda p: (lambda d: (d["alpha"][0].__setitem__(2, -d["alpha"][0][2] * 999), p.write_text(json.dumps(d))))(json.loads(p.read_text()))),
        ("mlp_float", c0_rel,
         lambda p: (lambda s: (lambda s2: (assert_ne(s, s2), p.write_text(s2)))(s.replace('"R":27', '"R":27.0', 1) if '"R":27' in s else s.replace('"R": 27', '"R": 27.0', 1)))(p.read_text())),
        ("mlp_neg_mu", c0_rel,
         lambda p: (lambda d: (d["mu"].append([d["edges"][0][0], d["edges"][0][1], 0, -1]), p.write_text(json.dumps(d))))(json.loads(p.read_text()))),
        ("a0_9pure_drop", "proofs/a0star_9pure.bundle.json.gz",
         lambda p: (lambda d: (d["proofs"].pop(), save_gz(p, d)))(load_gz(p))),
        ("a0_9pure_bad_lrat", "proofs/a0star_9pure.bundle.json.gz",
         lambda p: (lambda d: (d["proofs"][0].__setitem__("lrat_text", "999999 0 1 0\n"), save_gz(p, d)))(load_gz(p))),
        ("a0_9pure_rat_hint", "proofs/a0star_9pure.bundle.json.gz",
         lambda p: (lambda d: (lambda s: (lambda s2: (assert_ne(s, s2), d["proofs"][0].__setitem__("lrat_text", s2), save_gz(p, d)))(s.replace(" 0\n", " -1 0\n", 1)))(d["proofs"][0]["lrat_text"]))(load_gz(p))),
        ("a0_332_selfloop_phi", "proofs/a0star_332_uncond.bundle.json.gz",
         lambda p: (lambda d: (d["lazy_lemmas"][0].__setitem__("phi", [0] * len(d["lazy_lemmas"][0]["phi"])), save_gz(p, d)))(load_gz(p))),
        ("a0_332_drop_lazy", "proofs/a0star_332_uncond.bundle.json.gz",
         lambda p: (lambda d: (d["lazy_lemmas"].pop(), save_gz(p, d)))(load_gz(p))),
        ("stratum_drop_mat", "proofs/stratum_5x8_d5_S23.bundle.json.gz",
         lambda p: (lambda d: (d["proofs"].pop(), save_gz(p, d)))(load_gz(p))),
        ("stratum_bad_cols", "proofs/stratum_5x8_d5_S23.bundle.json.gz",
         lambda p: (lambda d: (d["proofs"][0].__setitem__("non_cols", [[0], [0], [0]]), save_gz(p, d)))(load_gz(p))),
        ("res_survivor_alert", "results/complete_strata_r10.json",
         lambda p: (lambda d: (d["survivor_alerts"].append("fake"), p.write_text(json.dumps(d))))(json.loads(p.read_text()))),
        ("res_fake_closed", "results/complete_strata_r10.json",
         lambda p: (lambda d: (d["totals_by_shape"]["5x8"].__setitem__("closed_exact_r10", 112), p.write_text(json.dumps(d))))(json.loads(p.read_text()))),
    ]
    for nm, rel, fn in tampers:
        run_tamper(nm, rel, fn)
    print(f"[Step 4 PASS] 14/14 hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round10/proj13_complete/ ===")
    step1_integrity_and_ast()
    step2_and_step3_exact()
    step4_cli_tampers()
    print(f"=== AUDIT PASSED (round10/proj13_complete/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
