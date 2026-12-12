#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round11/clique_margin/.

Runs under stock /usr/bin/python3 -B (Python 3.9+ stdlib only, assertions
enabled, zero repo imports, zero float literals).
"""
import ast
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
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
TRACK = REPO / "round11" / "clique_margin"
VPY = TRACK / "verify_clique_margin_r11.py"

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
STDLIB_OK = {"copy", "decimal", "fractions", "gzip", "itertools", "json", "os", "sys"}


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
        raise AssertionError(f"Float literal in exact JSON at {ctx}: {obj!r}")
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
    assert len(t_entries) == 11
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
        elif isinstance(node, ast.Name):
            assert node.id not in ("float", "complex"), f"float/complex ref at L{node.lineno}"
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
    r_ok = subprocess.run(["/usr/bin/python3", "-B", str(VPY)], env=env_clean, capture_output=True, text=True)
    assert r_ok.returncode == 0, f"Baseline failed:\n{r_ok.stdout}\n{r_ok.stderr}"
    assert "32/32 hostile negative controls" in r_ok.stdout, f"Missing 32/32 in stdout:\n{r_ok.stdout}"
    return len(top_defs)


# Independent Eisenstein Z[omega] arithmetic: (u, v) = u + v*omega where omega = (-1 + sqrt(-3))/2!
# Conversion from Z[sqrt(-3)] (a, b) = a + b*sqrt(-3) = (a + b) + (2*b)*omega (exact integer embedding!)
def s3_to_zw(a, b):
    return (a + b, 2 * b)


def zw_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zw_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zw_conj(x):
    return (x[0] - x[1], -x[1])


def zw_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def zw_norm2(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def zw_dot(u, v):
    s = (0, 0)
    for uk, vk in zip(u, v):
        s = zw_add(s, zw_mul(zw_conj(uk), vk))
    return s


def zw_cross_conj(u, v):
    c0 = zw_sub(zw_mul(u[1], v[2]), zw_mul(u[2], v[1]))
    c1 = zw_sub(zw_mul(u[2], v[0]), zw_mul(u[0], v[2]))
    c2 = zw_sub(zw_mul(u[0], v[1]), zw_mul(u[1], v[0]))
    return (zw_conj(c0), zw_conj(c1), zw_conj(c2))


def zw_vec_zero(v):
    return v[0] == (0, 0) and v[1] == (0, 0) and v[2] == (0, 0)


def step3_independent_controls_and_logs():
    cert = json.loads(gzip.open(TRACK / "certs" / "exact_clique_controls_r11.json.gz", "rt", encoding="utf-8").read())
    check_no_floats(cert, "exact_clique_controls")
    all_words = list(itertools.product((0, 1, 2), repeat=5))
    w_to_i = {w: i for i, w in enumerate(all_words)}

    # Cross-check Real-5 alice_bases against frozen followup/real-analogue-game.json!
    rag = json.loads((REPO / "followup" / "real-analogue-game.json").read_text(encoding="utf-8"))
    def canon_z3(v):
        for c in v:
            if c != 0:
                return tuple(-x for x in v) if c < 0 else tuple(v)
        raise AssertionError("zero")
    rag_bases = {frozenset(canon_z3(e["vector"]) for e in b) for b in rag["alice"]}
    real_cert_bases = {frozenset(canon_z3([c[0] for c in v]) for v in b) for b in cert["real_5x11"]["alice_bases"]}
    assert rag_bases == real_cert_bases, "Real-5 cert bases differ from followup/real-analogue-game.json!"

    total_duals = 0
    for name, exp_om, is_real, exp_mu2 in (
        ("cabello_5x9", 9, False, Fraction(1, 1971)),
        ("real_5x11", 10, True, Fraction(2, 23875)),
        ("e57_omega15", 15, False, Fraction(8, 311913)),
    ):
        blk = cert[name]
        assert blk["omega_exact"] == exp_om
        # Convert all Alice bases to Z[omega]
        bases = []
        rays = []
        for raw_b in blk["alice_bases"]:
            b = []
            for rv in raw_b:
                if is_real:
                    vec = tuple(s3_to_zw(c[0], 0) for c in rv)
                else:
                    vec = tuple(s3_to_zw(c[0], c[1]) for c in rv)
                assert not zw_vec_zero(vec)
                b.append(vec)
            for i in range(3):
                for j in range(i + 1, 3):
                    assert zw_dot(b[i], b[j]) == (0, 0)
            bases.append(b)
            rays.extend(b)
        assert len(rays) == 15
        for i in range(15):
            for j in range(i + 1, 15):
                assert not zw_vec_zero(zw_cross_conj(rays[i], rays[j]))

        # Independently check all C(omega, 2) duals in Z[omega]
        clq = [tuple(w) for w in blk["clique_words"]]
        assert len(clq) == exp_om and len(set(clq)) == exp_om
        clq_set = set(clq)
        seen_p = set()
        min_mu2 = None
        for d in blk["clique_duals"]:
            u, v = tuple(d["u"]), tuple(d["v"])
            assert u in clq_set and v in clq_set and u != v
            pk = (u, v) if u < v else (v, u)
            assert pk not in seen_p
            seen_p.add(pk)
            if is_real:
                h6 = d["h6"]
                h9 = [h6[0], h6[1], h6[2], h6[3], 0, h6[4], 0, h6[5], 0]
            else:
                h9 = d["h9"]
            H = (
                (s3_to_zw(h9[0], 0), s3_to_zw(h9[3], h9[4]), s3_to_zw(h9[5], h9[6])),
                (s3_to_zw(h9[3], -h9[4]), s3_to_zw(h9[1], 0), s3_to_zw(h9[7], h9[8])),
                (s3_to_zw(h9[5], -h9[6]), s3_to_zw(h9[7], -h9[8]), s3_to_zw(h9[2], 0)),
            )
            tr = h9[0] + h9[1] + h9[2]
            assert tr < 0
            n2 = sum(zw_norm2(H[r][c]) for r in range(3) for c in range(3))
            assert n2 > 0

            def h_apply(vec):
                return tuple(
                    zw_add(zw_add(zw_mul(H[r][0], vec[0]), zw_mul(H[r][1], vec[1])), zw_mul(H[r][2], vec[2]))
                    for r in range(3)
                )

            def h_quad_real(vec):
                q = zw_dot(vec, h_apply(vec))
                assert q[1] == 0
                return q[0]

            # Shared planes
            for x in range(5):
                if u[x] == v[x]:
                    a = u[x]
                    e1, e2 = bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]
                    p00 = h_quad_real(e1)
                    p11 = h_quad_real(e2)
                    p01 = zw_dot(e1, h_apply(e2))
                    assert p00 >= 0 and p11 >= 0 and p00 * p11 >= zw_norm2(p01)
            # Cross lines
            for x in range(5):
                rx = bases[x][u[x]]
                for y in range(5):
                    sy = bases[y][v[y]]
                    ell = zw_cross_conj(rx, sy)
                    if not zw_vec_zero(ell):
                        assert zw_dot(rx, ell) == (0, 0) and zw_dot(sy, ell) == (0, 0)
                        assert h_quad_real(ell) >= 0
            mu2 = Fraction(tr * tr, 9 * n2)
            if min_mu2 is None or mu2 < min_mu2:
                min_mu2 = mu2
            total_duals += 1
        assert len(seen_p) == exp_om * (exp_om - 1) // 2 and min_mu2 == exp_mu2

        # Independently check upper bound in Z[omega]
        if blk["upper_bound_kind"] == "exact_povm_cover":
            p_vecs = []
            for raw_p in blk["bob_cover_povms"]:
                M = [[Fraction(0)] * 2 for _ in range(9)]
                vecs = []
                for eff in raw_p:
                    w = Fraction(eff["w"][0], eff["w"][1])
                    assert w > 0
                    vec = tuple(s3_to_zw(c[0], c[1]) for c in eff["v"])
                    assert not zw_vec_zero(vec)
                    vecs.append(vec)
                    for r in range(3):
                        for c in range(3):
                            el = zw_mul(vec[r], zw_conj(vec[c]))
                            M[3 * r + c][0] += w * el[0]
                            M[3 * r + c][1] += w * el[1]
                for r in range(3):
                    for c in range(3):
                        exp = [Fraction(1), Fraction(0)] if r == c else [Fraction(0), Fraction(0)]
                        assert M[3 * r + c] == exp, f"{name} POVM sum != I_3"
                p_vecs.append(vecs)
            assert len(p_vecs) == exp_om
            for w in all_words:
                assert any(all(any(zw_dot(bases[x][w[x]], v) == (0, 0) for x in range(5)) for v in vs) for vs in p_vecs)
        else:
            # Real-5 fractional 10-clique cover over Q
            assert name == "real_5x11"
            # Verify all 322 pos_pair_orbit_certs POVMs & 48 O(3,Z) auts independently
            raw_z = [[[c[0] for c in v] for v in b] for b in blk["alice_bases"]]
            rsets = [frozenset(canon_z3(v) for v in b) for b in raw_z]
            rlook = {rs: i for i, rs in enumerate(rsets)}
            ainb = [{canon_z3(raw_z[bi][a]): a for a in range(3)} for bi in range(5)]
            auts = []
            for perm in itertools.permutations((0, 1, 2)):
                for sgn in itertools.product((-1, 1), repeat=3):
                    bmap = []
                    ok = True
                    for bi in range(5):
                        imgs = [canon_z3([sgn[k] * raw_z[bi][a][perm[k]] for k in range(3)]) for a in range(3)]
                        fs = frozenset(imgs)
                        if fs not in rlook:
                            ok = False
                            break
                        db = rlook[fs]
                        bmap.append((db, [ainb[db][ir] for ir in imgs]))
                    if ok:
                        wp = [0] * 243
                        for wi, w in enumerate(all_words):
                            out = [0] * 5
                            for x in range(5):
                                db, am = bmap[x]
                                out[db] = am[w[x]]
                            wp[wi] = w_to_i[tuple(out)]
                        auts.append(wp)
            assert len(auts) == 48
            def cpair(ia, ib):
                return min((min(wp[ia], wp[ib]), max(wp[ia], wp[ib])) for wp in auts)
            pos_keys = set()
            for oc in blk["pos_pair_orbit_certs"]:
                wa, wb = tuple(oc["wa"]), tuple(oc["wb"])
                assert wa != wb
                M = [[Fraction(0)] * 3 for _ in range(3)]
                for eff in oc["povm"]:
                    w = Fraction(eff["w"][0], eff["w"][1])
                    v = eff["v"]
                    assert w > 0 and any(v)
                    assert any(sum(raw_z[x][wa[x]][k] * v[k] for k in range(3)) == 0 for x in range(5))
                    assert any(sum(raw_z[y][wb[y]][k] * v[k] for k in range(3)) == 0 for y in range(5))
                    for r in range(3):
                        for c in range(3):
                            M[r][c] += w * v[r] * v[c]
                assert all(M[r][c] == (1 if r == c else 0) for r in range(3) for c in range(3))
                pos_keys.add(cpair(w_to_i[wa], w_to_i[wb]))
            assert len(pos_keys) == 322
            denom = blk["cover_denom"]
            cov = [0] * 243
            wsum = 0
            for rep in blk["cover_orbit_reps"]:
                wt = rep["weight"]
                ws = [w_to_i[tuple(w)] for w in rep["words"]]
                assert wt > 0 and len(set(ws)) == len(ws)
                for i in range(len(ws)):
                    for j in range(i + 1, len(ws)):
                        assert cpair(ws[i], ws[j]) in pos_keys
                wsum += wt
                for wp in auts:
                    for wi in ws:
                        cov[wp[wi]] += wt
            assert wsum == 10 * denom and all(c >= 48 * denom for c in cov)

    # Independent Decimal reconciliation of Stage 1, 2, 3, Cabello local, and summary
    def load_dec(name):
        return json.loads((TRACK / "results" / name).read_text(encoding="utf-8"), parse_float=Decimal)
    s1 = load_dec("stage1_viable_pool_r11.json")
    s2 = load_dec("stage2_k10_gate_r11.json")
    s3 = load_dec("stage3_k9_5x8_r11.json")
    cl = load_dec("cabello_local_basin_r11.json")
    su = load_dec("summary_r11.json")
    assert len(s1["samples"]) == 211 and sum(f["attempted"] for f in s1["families"]) == 344
    assert len(s2["runs"]) == 124 and all("Cabello" not in r["family"] for r in s2["runs"])
    assert all(r["hit_om9"] == 0 and r["end_omega"] >= 22 for r in s2["runs"])
    assert su["stage2_k10_gate"]["gate_passed"] is False
    assert len(s3["runs"]) == 72 and all(r["hit_om8"] == 0 and r["end_omega"] >= 23 for r in s3["runs"])
    assert sum(p["trials"] for p in cl["probes"]) == 20 and sum(p["hits_om9"] for p in cl["probes"]) == 0
    return total_duals


def step4_hostile_cli_disk_controls():
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    passed = []

    def run_case(name, expect_ok, mutator):
        with tempfile.TemporaryDirectory(prefix=f"r11_cm_{name}_") as td:
            tdir = Path(td) / "clique_margin"
            shutil.copytree(TRACK, tdir)
            mutator(tdir)
            proc = subprocess.run(
                ["/usr/bin/python3", "-B", str(tdir / "verify_clique_margin_r11.py")],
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

    def mut_cert(fn):
        def _m(tdir):
            p = tdir / "certs" / "exact_clique_controls_r11.json.gz"
            o = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
            fn(o)
            with gzip.open(p, "wt", encoding="utf-8") as fh:
                fh.write(json.dumps(o))
        return _m

    def mut_json(rel, fn):
        def _m(tdir):
            p = tdir / rel
            o = json.loads(p.read_text(encoding="utf-8"))
            fn(o)
            p.write_text(json.dumps(o), encoding="utf-8")
        return _m

    # 1 positive baseline + 11 hostile disk tampers
    run_case("pos_clean_disk", True, lambda d: None)
    run_case("tamper_cert_float", False, mut_cert(lambda o: o["cabello_5x9"]["min_mu2_lb"].__setitem__(0, 1 / 1)))
    run_case("tamper_cab_dual_tr0", False, mut_cert(lambda o: o["cabello_5x9"]["clique_duals"][0]["h9"].__setitem__(0, -(o["cabello_5x9"]["clique_duals"][0]["h9"][1] + o["cabello_5x9"]["clique_duals"][0]["h9"][2]))))
    run_case("tamper_cab_min_mu2", False, mut_cert(lambda o: o["cabello_5x9"]["min_mu2_lb"].__setitem__(0, 2)))
    run_case("tamper_cab_drop_povm", False, mut_cert(lambda o: o["cabello_5x9"]["bob_cover_povms"].pop()))
    run_case("tamper_e57_bad_povm_w", False, mut_cert(lambda o: o["e57_omega15"]["bob_cover_povms"][10][0]["w"].__setitem__(0, 999)))
    run_case("tamper_real_bad_k2_povm", False, mut_cert(lambda o: o["real_5x11"]["pos_pair_orbit_certs"][0].__setitem__("povm", [{"w": [1, 1], "v": [1, 0, 0]}, {"w": [1, 1], "v": [0, 1, 0]}, {"w": [1, 1], "v": [0, 0, 1]}])))
    run_case("tamper_real_drop_pos_cert", False, mut_cert(lambda o: o["real_5x11"]["pos_pair_orbit_certs"].pop(0)))
    run_case("tamper_real_undercover", False, mut_cert(lambda o: o["real_5x11"]["cover_orbit_reps"][0]["words"].pop()))
    run_case("tamper_s2_hits", False, mut_json("results/summary_r11.json", lambda o: o["stage2_k10_gate"].__setitem__("hits_om9", 1)))
    run_case("tamper_s3_phi9", False, mut_json("results/summary_r11.json", lambda o: o["stage3_k9_5x8"].__setitem__("best_end_phi9", 0)))
    run_case("tamper_cab_local_hits", False, mut_json("results/summary_r11.json", lambda o: o["cabello_local_basin"].__setitem__("total_hits_om9", 1)))
    return passed


def main(argv):
    if argv:
        raise SystemExit(f"ERROR: unexpected CLI arguments: {argv}")
    t0 = time.monotonic()
    tot_b = step1_integrity_and_hygiene()
    print(f"[1/4] Integrity OK: 884/884 frozen SHA-256 (38 manifests), RESULTS.md[:80910] & HANDOFF.md & CEGAR pins, 11/11 track SHA ({tot_b} B), clean hygiene.", flush=True)
    n_defs = step2_ast_and_cli_guards()
    print(f"[2/4] AST purity ({n_defs} defs, 0 unused, 0 floats, stdlib-only) + 3/3 CLI guards + baseline (32/32 built-in controls) OK.", flush=True)
    n_duals = step3_independent_controls_and_logs()
    print(f"[3/4] Independent Eisenstein Z[omega] & O(3,Z) audit OK: 3 controls ({n_duals} duals, Cabello 9 ONBs, Real-5 matches followup + 322 K_2 POVMs / 48 auts, E57 15 POVMs), all 5 logs reconciled (0/124 Stage 2 gate, 0/72 Stage 3).", flush=True)
    ctrls = step4_hostile_cli_disk_controls()
    dt = time.monotonic() - t0
    print(f"[4/4] Hostile CLI disk controls OK: {len(ctrls)}/{len(ctrls)} (1 positive + 11 tampers).", flush=True)
    print(f"PASS audit_clique_margin.py in {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
