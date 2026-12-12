#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round11/proj13_pilot/.

Runs under stock /usr/bin/python3 -B (Python 3.9+ stdlib only, assertions
enabled, zero repo imports, zero float literals in exact verification paths).
"""
import ast
from collections import defaultdict
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit("ERROR: Python optimization (-O) is forbidden.")
if os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: PYTHONOPTIMIZE must be unset or 0.")

REPO = Path(__file__).resolve().parents[2]
TRACK = REPO / "round11" / "proj13_pilot"
VPY = TRACK / "verify_proj13_pilot_r11.py"

RESULTS_PIN_BYTES = 80910
RESULTS_PIN_SHA = "0b136384d42f05ec5e49d21f112daac3b7adfd1a777554f456c044800eb99151"
RESULTS_PRE69770_SHA = "b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e"
RESULTS_PRE60774_SHA = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
HANDOFF_BYTES = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_PINS = {
    "nonmax/results/cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "nonmax/results/cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
FROZEN_ROOTS = ("followup", "round3", "round4", "round5", "round6", "round7", "round8", "round9", "round10")
BIN_MAGICS = (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe")
STDLIB_OK = {
    "argparse", "ast", "collections", "copy", "gzip", "itertools",
    "json", "os", "pathlib", "random", "subprocess", "sys", "time",
}


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 16)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_manifest(mpath):
    out = []
    for raw in mpath.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        p = line.split(None, 1)
        assert len(p) == 2 and len(p[0]) == 64
        out.append((p[0], p[1].strip()))
    return out


def check_no_floats(obj, ctx="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float in exact JSON {ctx}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{ctx}[{i}]")


def step1_integrity_and_hygiene():
    rb = (REPO / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PIN_BYTES
    assert sha256_bytes(rb[:RESULTS_PIN_BYTES]) == RESULTS_PIN_SHA
    assert sha256_bytes(rb[:69770]) == RESULTS_PRE69770_SHA
    assert sha256_bytes(rb[:60774]) == RESULTS_PRE60774_SHA
    hb = (REPO / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_BYTES and sha256_bytes(hb) == HANDOFF_SHA
    for rel, exp in CEGAR_PINS.items():
        assert sha256_file(REPO / rel) == exp

    manifests = []
    for top in FROZEN_ROOTS:
        p = REPO / top
        if p.is_dir():
            manifests.extend(sorted(p.rglob("SHA256SUMS")))
    assert len(manifests) == 38
    tot_frozen = 0
    for mp in manifests:
        for d, rel in parse_manifest(mp):
            fp = mp.parent / rel
            assert fp.is_file() and sha256_file(fp) == d, f"Frozen mismatch: {fp}"
            tot_frozen += 1
    assert tot_frozen == 884

    t_entries = parse_manifest(TRACK / "SHA256SUMS")
    assert len(t_entries) == 69
    t_set = set()
    for d, rel in t_entries:
        fp = TRACK / rel
        assert fp.is_file() and sha256_file(fp) == d, f"Track SHA mismatch: {rel}"
        t_set.add(rel)
    disk = set()
    tot_b = 0
    for p in TRACK.rglob("*"):
        if p.is_dir():
            assert p.name != "__pycache__", f"Cache dir: {p}"
            continue
        assert p.suffix not in (".pyc", ".pyo", ".tmp") and p.name != ".DS_Store", f"Temp: {p}"
        head = p.read_bytes()[:4]
        assert not any(head.startswith(m) for m in BIN_MAGICS), f"Binary: {p}"
        tot_b += p.stat().st_size
        rel = p.relative_to(TRACK).as_posix()
        if rel != "SHA256SUMS":
            disk.add(rel)
    assert disk == t_set, f"Disk vs manifest diff: {disk ^ t_set}"
    return tot_b


def step2_ast_and_cli_guards():
    src = VPY.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(VPY))
    imps = set()
    top_defs = []
    refs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top_defs.append(node.name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imps.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0
            imps.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal in {VPY.name}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise AssertionError(f"float()/complex() call at L{node.lineno}")
        elif isinstance(node, ast.Name):
            refs.add(node.id)
        elif isinstance(node, ast.Attribute):
            refs.add(node.attr)
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise AssertionError("and False found")
    assert not (imps - STDLIB_OK), f"Disallowed imports: {imps - STDLIB_OK}"
    unused = [n for n in top_defs if n != "main" and n not in refs]
    assert not unused, f"Unused defs: {unused}"

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run(["/usr/bin/python3", "-OB", str(VPY)], env=env_clean, capture_output=True).returncode != 0
    assert subprocess.run(["/usr/bin/python3", "-B", str(VPY)], env=dict(env_clean, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    assert subprocess.run(["/usr/bin/python3", "-B", str(VPY), "--bogus"], env=env_clean, capture_output=True).returncode != 0
    r_ok = subprocess.run(["/usr/bin/python3", "-B", str(VPY), "--selftest"], env=env_clean, capture_output=True, text=True)
    assert r_ok.returncode == 0, f"Baseline failed:\n{r_ok.stdout}\n{r_ok.stderr}"
    assert "42/42 PASSED" in r_ok.stdout, f"Missing 42/42 in stdout:\n{r_ok.stdout}"
    return len(top_defs)


# Independent Z[omega] Cabello 5x9 + unbounded homomorphism check + independent M_lp Farkas check
def zw_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def zw_conj(a):
    return (a[0] - a[1], -a[1])


def build_cabello_adj():
    z0, z1, zw, zw2 = (0, 0), (1, 0), (0, 1), (-1, -1)
    zm1, zmw, zmw2 = (-1, 0), (0, -1), (1, 1)
    rays = [
        (z1, z0, z0), (z0, z1, z0), (z0, z0, z1),
        (z1, z1, z1), (z1, zw, zw2), (z1, zw2, zw),
        (zm1, z1, z1), (zm1, zw, zw2), (zm1, zw2, zw),
        (z1, zm1, z1), (z1, zmw, zw2), (z1, zmw2, zw),
        (z1, z1, zm1), (z1, zw, zmw2), (z1, zw2, zmw),
    ]
    for ph, mph in ((z1, zm1), (zw, zmw), (zw2, zmw2)):
        rays.extend([(z0, z1, ph), (z0, z1, mph)])
    for ph, mph in ((z1, zm1), (zw, zmw), (zw2, zmw2)):
        rays.extend([(z1, z0, ph), (z1, z0, mph)])
    for ph, mph in ((z1, zm1), (zw, zmw), (zw2, zmw2)):
        rays.extend([(z1, ph, z0), (z1, mph, z0)])
    R = len(rays)
    assert R == 33
    adj = [set() for _ in range(R)]
    n_e = 0
    for u in range(R):
        for v in range(u + 1, R):
            s0 = s1 = 0
            for k in range(3):
                p = zw_mul(zw_conj(rays[u][k]), rays[v][k])
                s0 += p[0]
                s1 += p[1]
            if s0 == 0 and s1 == 0:
                adj[u].add(v)
                adj[v].add(u)
                n_e += 1
    assert n_e == 78
    return adj


def has_hom_unbounded(core_R, core_adj, tgt_adj):
    order = []
    placed = set()
    while len(order) < core_R:
        v = max(
            (x for x in range(core_R) if x not in placed),
            key=lambda x: (sum(1 for nb in core_adj[x] if nb in placed), len(core_adj[x]), -x),
        )
        order.append(v)
        placed.add(v)
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in core_adj[v] if pos[u] < pos[v]] for v in order]
    tgt_all = list(range(len(tgt_adj)))
    assign = [-1] * core_R
    nodes = [0]

    def bt(i):
        if i == core_R:
            return True
        nodes[0] += 1
        v = order[i]
        bn = back[i]
        if not bn:
            cands = tgt_all
        else:
            cands = tgt_adj[assign[bn[0]]]
            for u in bn[1:]:
                cands = cands & tgt_adj[assign[u]]
                if not cands:
                    return False
        for t in cands:
            assign[v] = t
            if bt(i + 1):
                return True
        assign[v] = -1
        return False

    return bt(0), nodes[0]


def indep_verify_mlp(obj):
    for k in ("R", "edges", "tris", "mu", "nu", "alpha", "exact_summary", "scale", "orig_verts"):
        if k in obj:
            check_no_floats(obj[k], f"M_lp.{k}")
    assert obj["method"] == "M_lp"
    R = obj["R"]
    assert type(R) is int and R >= 3
    eset = set()
    adj = [set() for _ in range(R)]
    for u, v in obj["edges"]:
        assert type(u) is int and type(v) is int and 0 <= u < R and 0 <= v < R and u != v
        a, b = (u, v) if u < v else (v, u)
        assert (a, b) not in eset
        eset.add((a, b))
        adj[a].add(b)
        adj[b].add(a)
    tris = []
    for a, b, c in obj["tris"]:
        assert 0 <= a < b < c < R and (a, b) in eset and (a, c) in eset and (b, c) in eset
        tris.append((a, b, c))
    assert len(tris) >= 1
    C = 0
    cm = defaultdict(int)

    def addm(u, v, w):
        nonlocal C
        if u == v:
            C += w
        else:
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in eset:
                cm[(a, b)] += w

    for a, b, v, w in obj["mu"]:
        assert type(w) is int and w >= 0 and ((a, b) if a < b else (b, a)) in eset and 0 <= v < R
        C += w
        addm(a, v, -w)
        addm(b, v, -w)
    for a, b, c, d, w in obj["nu"]:
        assert type(w) is int and w >= 0
        assert ((a, b) if a < b else (b, a)) in eset and ((c, d) if c < d else (d, c)) in eset
        C -= w
        addm(a, c, w)
        addm(a, d, w)
        addm(b, c, w)
        addm(b, d, w)
    for ti, v, w in obj["alpha"]:
        assert type(w) is int and 0 <= ti < len(tris) and 0 <= v < R
        C -= w
        for u in tris[ti]:
            addm(u, v, w)
    rhs = C + sum(val for val in cm.values() if val > 0)
    assert rhs < 0, f"M_lp rhs={rhs} >= 0"
    return R, adj


def step3_independent_math_and_stats():
    cab_adj = build_cabello_adj()
    # 3a. Independently verify ALL 59 harvested R11 M_lp cores + UNBOUNDED Cabello hom test!
    cert_files = sorted((TRACK / "certs").glob("*.json"))
    assert len(cert_files) == 59
    max_hom_nodes = 0
    for fp in cert_files:
        obj = json.loads(fp.read_text(encoding="utf-8"))
        R, adj = indep_verify_mlp(obj)
        found, n_nodes = has_hom_unbounded(R, adj, cab_adj)
        assert not found, f"Core {fp.name} embeds into Cabello 5x9!"
        if n_nodes > max_hom_nodes:
            max_hom_nodes = n_nodes

    # 3b. Independently verify Theorem R11-B1 (exhaustive 7x7 bitmask check)
    for m1 in range(7):
        for m2 in range(7):
            if (m1 | m2) == 7:
                p1 = bin(m1).count("1")
                p2 = bin(m2).count("1")
                assert p1 == 2 or p2 == 2
                if p1 == 2:
                    assert (m2 & (7 ^ m1)) != 0
                if p2 == 2:
                    assert (m1 & (7 ^ m2)) != 0

    # 3c. Independent cross-check of Part B canonical Alice hypergraphs & small-slice brute-force orbit counts vs Burnside!
    def indep_enum_ha(m):
        perms = list(itertools.permutations(range(m)))
        sets = [c for sz in range(2, m + 1) for c in itertools.combinations(range(m), sz)]
        seen = {}

        def canon(fam):
            return min(tuple(sorted(tuple(sorted(p[x] for x in s)) for s in fam)) for p in perms)

        def ok_c4(fam):
            tris = [[] for _ in range(m)]
            for rid, s in enumerate(fam):
                for x in s:
                    tris[x].append(rid)
                    if len(tris[x]) > 3:
                        return False, 0
            nxt = len(fam)
            for x in range(m):
                while len(tris[x]) < 3:
                    tris[x].append(nxt)
                    nxt += 1
            adj = [set() for _ in range(nxt)]
            for a, b, c in tris:
                adj[a].update((b, c))
                adj[b].update((a, c))
                adj[c].update((a, b))
            for u in range(nxt):
                for v in range(u + 1, nxt):
                    if len(adj[u] & adj[v]) >= 2:
                        return False, 0
            return True, nxt

        def bt(i, deg, up, cur):
            c = canon(cur)
            if c in seen:
                return
            ok, ra = ok_c4(c)
            if not ok:
                return
            seen[c] = (3 * m - ra, ra)
            for j in range(i, len(sets)):
                s = sets[j]
                if any(deg[x] >= 3 for x in s):
                    continue
                ps = set(itertools.combinations(s, 2))
                if up & ps:
                    continue
                nd = list(deg)
                for x in s:
                    nd[x] += 1
                bt(j + 1, nd, up | ps, cur + (s,))

        bt(0, [0] * m, set(), ())
        return sorted(seen.items(), key=lambda kv: (kv[1][0], kv[0]))

    ha5 = indep_enum_ha(5)
    ha6 = indep_enum_ha(6)
    assert len(ha5) == 20 and len(ha6) == 50
    cen = json.loads((TRACK / "results" / "aa_sharing_census_r11.json").read_text(encoding="utf-8"))
    check_no_floats(cen, "aa_census")
    assert cen["shapes"]["5x8"]["total_k0"] == 21238
    assert cen["shapes"]["5x8"]["total_kge1"] == 8424193
    assert cen["shapes"]["5x8"]["killed_Thm_R11_B1_skeletons"] == 47875
    assert cen["shapes"]["6x7"]["total_k0"] == 25327
    assert cen["shapes"]["6x7"]["total_kge1"] == 87754296
    assert cen["shapes"]["6x7"]["killed_Thm_R11_B1_skeletons"] == 25978
    # Independent direct-enumeration check on a non-trivial k_AA=4 star (5x8 ha_idx=18, d=5: n_non=3!) vs Burnside JSON!
    # ha5[18] is ((0,1,2,3),) or similar max_deg=4 star; check direct multiset canonicalization on d=5 slice of ha5[18] & d=4 slice of ha5[18]!
    for idx_chk in (18, 19):
        fam, (k_aa, ra) = ha5[idx_chk]
        row = cen["shapes"]["5x8"]["hypergraphs"][idx_chk]
        assert row["k_AA"] == k_aa and row["R_A"] == ra
        # Direct orbit count for d=5 (I_set = all 5 Alice bases, n_non = 3 non-identical Bob columns)
        perms = list(itertools.permutations(range(5)))
        fset = set(fam)
        aut = [p for p in perms if all(tuple(sorted(p[x] for x in s)) in fset for s in fam)]
        deg = [0] * 5
        for s in fam:
            for x in s:
                deg[x] += 1
        pxs = [x for x in range(5) if deg[x] < 3]
        eb = [set(s) for s in fam] + [{x} for x in pxs]
        sh_p = {(a, b) for s in fam for a in s for b in s if a != b}
        ne = len(eb)
        compat = [[not (eb[i] & eb[j]) and not any((a, b) in sh_p for a in eb[i] for b in eb[j]) for j in range(ne)] for i in range(ne)]
        pk = {(i, j): frozenset((min(a, b), max(a, b)) for a in eb[i] for b in eb[j]) for i in range(ne) for j in range(i + 1, ne) if compat[i][j]}
        valid_cols = [()] + [(i,) for i in range(ne)]
        valid_cols += [(i, j) for i in range(ne) for j in range(i + 1, ne) if compat[i][j]]
        valid_cols += [(i, j, k) for i, j, k in itertools.combinations(range(ne), 3) if compat[i][j] and compat[i][k] and compat[j][k]]
        sh_idx = {s: i for i, s in enumerate(fam)}
        px_idx = {x: len(fam) + i for i, x in enumerate(pxs)}
        eps = [[sh_idx[tuple(sorted(p[x] for x in s))] for s in fam] + [px_idx[p[x]] for x in pxs] for p in aut]
        orbits_d5 = set()
        for c1, c2, c3 in itertools.combinations_with_replacement(valid_cols, 3):
            used = set()
            ok = True
            for c in (c1, c2, c3):
                for a, b in itertools.combinations(c, 2):
                    if pk[(a, b)] & used:
                        ok = False
                        break
                    used.update(pk[(a, b)])
                if not ok:
                    break
            if not ok:
                continue
            can = min(tuple(sorted(tuple(sorted(ep[e] for e in c)) for c in (c1, c2, c3))) for ep in eps)
            orbits_d5.add(can)
        assert len(orbits_d5) == row["by_d"]["5"], f"Brute-force vs Burnside mismatch on ha5[{idx_chk}] d=5"

    # 3d. Independent Horvitz-Thompson & Part B pilot verification
    pA = json.loads((TRACK / "results" / "pilot_partA_r11.json").read_text(encoding="utf-8"))
    pB = json.loads((TRACK / "results" / "aa_sharing_pilot_r11.json").read_text(encoding="utf-8"))
    assert pA["survivor_alerts"] == [] and pB["survivor_alerts"] == []
    assert len(pA["pilot_records"]) == 300 and len(pA["tail_subpilot_60s"]) == 20 and len(pB["records"]) == 60
    assert all(x["status_60s"] == "TIMEOUT" for x in pA["tail_subpilot_60s"])
    for sh, exp_N, exp_hr, exp_se, exp_to_pct in (("5x8", 21121, 6738, 187, 7111), ("6x7", 25243, 8187, 138, 7500)):
        recs = [r for r in pA["pilot_records"] if r["shape"] == sh]
        by_h = defaultdict(list)
        for r in recs:
            by_h[(r["d"], r["S_AB"])].append(r)
        tot_N = 0
        ht_to = 0
        ht_w = 0
        ht_v = 0
        for lst in by_h.values():
            Nh = lst[0]["stratum_N"]
            nh = len(lst)
            tot_N += Nh
            ht_to += Nh * (sum(1 for r in lst if r["status"] == "TIMEOUT") / nh)
            ws = [r["wall_s"] for r in lst]
            mw = sum(ws) / nh
            ht_w += Nh * mw
            if nh > 1:
                s2 = sum((w - mw) ** 2 for w in ws) / (nh - 1)
                ht_v += (Nh ** 2) * (1 - nh / Nh) * (s2 / nh)
        assert tot_N == exp_N
        assert abs(round(100 * ht_w / 3600) - exp_hr) <= 1
        assert abs(round(100 * math.sqrt(ht_v) / 3600) - exp_se) <= 1
        assert abs(round(10000 * ht_to / tot_N) - exp_to_pct) <= 1

    # 3e. Check proof bundle JSONs have zero floats & exact counts
    sub_b = json.loads(gzip.open(TRACK / "proofs" / "pilot_verified_subset.bundle.json.gz", "rt", encoding="utf-8").read())
    aa_b = json.loads(gzip.open(TRACK / "proofs" / "aa_sharing_boundary.bundle.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(sub_b, "pilot_subset")
    check_no_floats(aa_b, "aa_boundary")
    assert len(sub_b["proofs"]) == 20 and sum(r["lrat_steps"] for r in sub_b["proofs"]) == 65059
    assert sum(r["n_lazy_lemmas"] for r in sub_b["proofs"]) == 534
    assert len(aa_b["proofs"]) == 12 and sum(r["lrat_steps"] for r in aa_b["proofs"]) == 4798
    return max_hom_nodes


def step4_hostile_cli_disk_controls():
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    passed = []

    def run_case(name, expect_ok, mutator):
        with tempfile.TemporaryDirectory(prefix=f"r11_p13_{name}_") as td:
            troot = Path(td)
            # Symlink frozen dirs needed for core references & R10 complete_strata_r10.json
            for top in ("round4", "round5", "round6", "round9", "round10"):
                os.symlink(REPO / top, troot / top)
            r11 = troot / "round11"
            r11.mkdir()
            ttrack = r11 / "proj13_pilot"
            shutil.copytree(TRACK, ttrack)
            mutator(ttrack)
            proc = subprocess.run(
                ["/usr/bin/python3", "-B", str(ttrack / "verify_proj13_pilot_r11.py")],
                env=env_clean,
                capture_output=True,
                text=True,
            )
            if (proc.returncode == 0) != expect_ok:
                raise AssertionError(
                    f"CLI control {name!r} expected_ok={expect_ok}, got rc={proc.returncode}\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            passed.append(name)

    def mut_json(rel, fn):
        def _m(tdir):
            p = tdir / rel
            if p.suffix == ".gz":
                o = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
                fn(o)
                with gzip.open(p, "wt", encoding="utf-8") as fh:
                    fh.write(json.dumps(o))
            else:
                o = json.loads(p.read_text(encoding="utf-8"))
                fn(o)
                p.write_text(json.dumps(o), encoding="utf-8")
        return _m

    # 1 positive baseline + 10 hostile disk tampers
    run_case("pos_clean_disk", True, lambda d: None)
    run_case("tamper_cert_drop_edge", False, mut_json("certs/r11_pilot_mlp_001_15v25e.json", lambda o: o["edges"].pop()))
    run_case("tamper_cert_zero_dual", False, mut_json("certs/r11_pilot_mlp_001_15v25e.json", lambda o: (o.__setitem__("alpha", []), o.__setitem__("mu", []), o.__setitem__("nu", []))))
    run_case("tamper_cert_float_rhs", False, mut_json("certs/r11_pilot_mlp_001_15v25e.json", lambda o: o["alpha"][0].__setitem__(2, 1 / 1)))
    run_case("tamper_subset_lrat", False, mut_json("proofs/pilot_verified_subset.bundle.json.gz", lambda o: o["proofs"][0].__setitem__("lrat_text", "999999 0 1 0\n")))
    def mut_lz_phi(o):
        rec = next(r for r in o["proofs"] if r["lazy_lemmas"])
        rec["lazy_lemmas"][0]["phi"][0] = rec["lazy_lemmas"][0]["phi"][1]
    run_case("tamper_subset_lazy_phi", False, mut_json("proofs/pilot_verified_subset.bundle.json.gz", mut_lz_phi))
    run_case("tamper_aa_bundle_lrat", False, mut_json("proofs/aa_sharing_boundary.bundle.json.gz", lambda o: o["proofs"][0].__setitem__("lrat_text", "999999 0 1 0\n")))
    run_case("tamper_orphan_proof_file", False, lambda d: (d / "proofs" / "orphan.bundle.json.gz").write_bytes(b"x"))
    run_case("tamper_census_total", False, mut_json("results/aa_sharing_census_r11.json", lambda o: o["shapes"]["5x8"].__setitem__("total_kge1", 8424194)))
    run_case("tamper_pA_survivor", False, mut_json("results/pilot_partA_r11.json", lambda o: o.__setitem__("survivor_alerts", [{"fake": 1}])))
    run_case("tamper_pB_drop_rec", False, mut_json("results/aa_sharing_pilot_r11.json", lambda o: o["records"].pop()))
    return passed


def main(argv):
    if argv:
        raise SystemExit(f"ERROR: unexpected CLI arguments: {argv}")
    t0 = time.monotonic()
    tot_b = step1_integrity_and_hygiene()
    print(f"[1/4] Integrity OK: 884/884 frozen SHA-256 (38 manifests), RESULTS.md[:80910] & HANDOFF.md & CEGAR pins, 69/69 track SHA ({tot_b} B), clean hygiene.", flush=True)
    n_defs = step2_ast_and_cli_guards()
    print(f"[2/4] AST purity ({n_defs} defs, 0 unused, 0 floats, stdlib-only) + 3/3 CLI guards + --selftest baseline (42/42 built-in controls) OK.", flush=True)
    max_hn = step3_independent_math_and_stats()
    print(f"[3/4] Independent math & stats audit OK: 59/59 R11 M_lp cores (0 unbounded Cabello homs, max_nodes={max_hn}), Thm R11-B1, direct-vs-Burnside census cross-check, HT & Part B reconciled.", flush=True)
    ctrls = step4_hostile_cli_disk_controls()
    dt = time.monotonic() - t0
    print(f"[4/4] Hostile CLI disk controls OK: {len(ctrls)}/{len(ctrls)} (1 positive + 10 tampers).", flush=True)
    print(f"PASS audit_proj13_pilot.py in {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
