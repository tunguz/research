#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round11/lit_and_paper/.

Runs under stock /usr/bin/python3 -B (Python 3.9+ stdlib only, assertions
enabled, zero repo imports, zero float literals or float()/complex() calls).
"""
import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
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
TRACK = REPO / "round11" / "lit_and_paper"
VPY = TRACK / "verify_lit_and_paper_r11.py"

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
    "ast", "collections", "copy", "fractions", "hashlib", "json", "os",
    "pathlib", "re", "sys", "time", "typing",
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


def is_strict_int(v):
    return type(v) is int


def check_no_json_floats(obj, ctx="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float literal in JSON at {ctx}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_json_floats(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_json_floats(v, f"{ctx}[{i}]")


def parse_manifest(mpath):
    entries = []
    for raw in mpath.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        assert len(parts) == 2 and len(parts[0]) == 64, f"Bad manifest line in {mpath}: {line!r}"
        entries.append((parts[0], parts[1].strip()))
    return entries


def step1_frozen_and_track_integrity():
    # 1a. Preserved RESULTS.md prefix + HANDOFF.md + protected CEGAR pins
    rb = (REPO / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PIN_BYTES, f"RESULTS.md truncated: {len(rb)} < {RESULTS_PIN_BYTES}"
    assert sha256_bytes(rb[:RESULTS_PIN_BYTES]) == RESULTS_PIN_SHA, "RESULTS.md[:80910] SHA mismatch"
    assert sha256_bytes(rb[:69770]) == RESULTS_PRE69770_SHA, "RESULTS.md[:69770] SHA mismatch"
    assert sha256_bytes(rb[:60774]) == RESULTS_PRE60774_SHA, "RESULTS.md[:60774] SHA mismatch"
    hb = (REPO / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_BYTES and sha256_bytes(hb) == HANDOFF_SHA, "HANDOFF.md tampered"
    for rel, exp in CEGAR_PINS.items():
        assert sha256_file(REPO / rel) == exp, f"Protected {rel} tampered"

    # 1b. All 38 frozen prior SHA256SUMS manifests (884 entries)
    manifests = []
    for top in FROZEN_ROOTS:
        p = REPO / top
        if p.is_dir():
            manifests.extend(sorted(p.rglob("SHA256SUMS")))
    assert len(manifests) == 38, f"Expected 38 frozen manifests, got {len(manifests)}"
    frozen_index = {}
    total_frozen = 0
    for mp in manifests:
        mrel = mp.relative_to(REPO).as_posix()
        entries = parse_manifest(mp)
        for digest, rel in entries:
            fp = mp.parent / rel
            assert fp.is_file(), f"Missing frozen file {fp}"
            actual = sha256_file(fp)
            assert actual == digest, f"Frozen SHA mismatch for {fp}: {actual} != {digest}"
            frel = fp.relative_to(REPO).as_posix()
            frozen_index[frel] = (digest, fp.stat().st_size, mrel)
            total_frozen += 1
    assert total_frozen == 884, f"Expected 884 frozen entries, got {total_frozen}"

    # 1c. Track SHA256SUMS + hygiene + no compiled binaries
    track_manifest = TRACK / "SHA256SUMS"
    assert track_manifest.is_file(), "Missing round11/lit_and_paper/SHA256SUMS"
    t_entries = parse_manifest(track_manifest)
    t_set = set()
    for digest, rel in t_entries:
        fp = TRACK / rel
        assert fp.is_file(), f"Missing track file {rel}"
        assert sha256_file(fp) == digest, f"Track SHA mismatch: {rel}"
        t_set.add(rel)
    assert len(t_entries) == 9 and len(t_set) == 9, f"Expected 9 unique track entries, got {len(t_entries)}"

    total_bytes = 0
    actual_files = set()
    for p in TRACK.rglob("*"):
        if p.is_dir():
            assert p.name != "__pycache__", f"Hygiene violation: {p}"
            continue
        assert p.suffix not in (".pyc", ".pyo", ".tmp") and p.name != ".DS_Store", f"Hygiene violation: {p}"
        head = p.read_bytes()[:4]
        assert not any(head.startswith(m) for m in BIN_MAGICS), f"Compiled binary found: {p}"
        total_bytes += p.stat().st_size
        rel = p.relative_to(TRACK).as_posix()
        if rel != "SHA256SUMS":
            actual_files.add(rel)
    assert actual_files == t_set, f"Manifest vs disk mismatch: extra={actual_files - t_set}, missing={t_set - actual_files}"
    assert total_bytes <= 1 << 20, f"Track size {total_bytes} exceeds 1 MiB"
    return frozen_index, total_bytes


def step2_ast_and_cli_guards():
    src = VPY.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(VPY))
    imports = set()
    defined_funcs = {}
    called_or_ref = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imports.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0, "Relative import forbidden"
            imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal in {VPY.name}: {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            raise AssertionError(f"float()/complex() call in {VPY.name}")
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    raise AssertionError("Dead `and False` branch found")
        elif isinstance(node, ast.FunctionDef):
            defined_funcs[node.name] = node.lineno
        elif isinstance(node, ast.Name):
            called_or_ref.add(node.id)
    bad_imp = imports - STDLIB_OK
    assert not bad_imp, f"Unexpected imports in verifier: {bad_imp}"
    unused = [n for n in defined_funcs if n not in called_or_ref and n != "main"]
    assert not unused, f"Unused function defs in verifier: {unused}"

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    # Guard 1: -O refused
    r_opt = subprocess.run(["/usr/bin/python3", "-OB", str(VPY)], env=env_clean, capture_output=True, text=True)
    assert r_opt.returncode != 0, "Verifier accepted -O"
    # Guard 2: PYTHONOPTIMIZE=1 refused
    env_p1 = dict(env_clean, PYTHONOPTIMIZE="1")
    r_p1 = subprocess.run(["/usr/bin/python3", "-B", str(VPY)], env=env_p1, capture_output=True, text=True)
    assert r_p1.returncode != 0, "Verifier accepted PYTHONOPTIMIZE=1"
    # Guard 3: --bogus refused
    r_bog = subprocess.run(["/usr/bin/python3", "-B", str(VPY), "--bogus"], env=env_clean, capture_output=True, text=True)
    assert r_bog.returncode != 0, "Verifier accepted --bogus"
    # Positive baseline: --selftest passes
    r_ok = subprocess.run(["/usr/bin/python3", "-B", str(VPY), "--selftest"], env=env_clean, capture_output=True, text=True)
    assert r_ok.returncode == 0, f"Verifier --selftest failed:\n{r_ok.stdout}\n{r_ok.stderr}"
    assert "34/34" in r_ok.stdout or "35/35" in r_ok.stdout, f"Unexpected selftest stdout:\n{r_ok.stdout}"
    return len(defined_funcs)


def step3_independent_content_audit(frozen_index):
    reg_p = TRACK / "certs" / "theorem_registry_r11.json"
    lit_p = TRACK / "results" / "literature_refresh_r11.json"
    sum_p = TRACK / "results" / "lit_and_paper_summary_r11.json"
    ms_p = TRACK / "CONSOLIDATED_THEOREMS.md"
    lr_p = TRACK / "LITERATURE_REFRESH.md"

    reg = json.loads(reg_p.read_text(encoding="utf-8"))
    lit = json.loads(lit_p.read_text(encoding="utf-8"))
    summ = json.loads(sum_p.read_text(encoding="utf-8"))
    check_no_json_floats(reg, "registry")
    check_no_json_floats(lit, "literature")
    check_no_json_floats(summ, "summary")

    # 3a. Registry top pins & frozen manifest totals
    assert reg["frozen_manifest_count"] == 38
    assert reg["frozen_entry_count"] == 884
    assert len(reg["frozen_manifests"]) == 38
    assert sum(reg["frozen_manifests"].values()) == 884
    tp = reg["frozen_top_pins"]
    assert tp["RESULTS.md"]["bytes"] == RESULTS_PIN_BYTES
    assert tp["RESULTS.md"]["sha256"] == RESULTS_PIN_SHA
    assert tp["RESULTS.md"]["prefix_69770_sha256"] == RESULTS_PRE69770_SHA
    assert tp["RESULTS.md"]["prefix_60774_sha256"] == RESULTS_PRE60774_SHA
    assert tp["HANDOFF.md"]["bytes"] == HANDOFF_BYTES
    assert tp["HANDOFF.md"]["sha256"] == HANDOFF_SHA

    # 3b. All 35 theorems live-pinned against frozen_index + replay_cmd exists + exact math checks
    theorems = reg["theorems"]
    assert reg["theorem_count"] == 35 and len(theorems) == 35
    seen_ids = set()
    total_pins = 0
    bmap = {}
    tmap = {}
    for t in theorems:
        tid = t["id"]
        assert tid not in seen_ids, f"Duplicate theorem id {tid}"
        seen_ids.add(tid)
        tmap[tid] = t
        assert t["claim_label"] == "exact", f"Non-exact claim label in {tid}"
        # A composite entry runs several independent proof programs from the project root.
        rc = t["replay_cmd"]
        groups = rc[1:-1].split(") && (") if rc.startswith("(") and rc.endswith(")") else [rc]
        for command in groups:
            match = re.fullmatch(r"cd ([\w./-]+) && (?:bash |(?:/usr/bin/)?python3 -B )([\w./ -]+)", command)
            assert match is not None, f"Unexpected replay command in {tid}: {command}"
            directory = REPO / match.group(1)
            assert directory.is_dir(), f"Missing replay directory in {tid}: {directory}"
            for name in match.group(2).split():
                assert (directory / name).is_file(), f"Missing replay input in {tid}: {directory / name}"
        # pinned files live check
        pins = t["pinned_files"]
        assert len(pins) >= 1, f"No pinned files in {tid}"
        for pf in pins:
            rel = pf["path"]
            assert rel in frozen_index, f"Pinned file not in frozen manifests: {rel} ({tid})"
            f_sha, f_sz, f_man = frozen_index[rel]
            assert pf["sha256"] == f_sha, f"Pinned SHA mismatch {rel} ({tid})"
            assert is_strict_int(pf["bytes"]) and pf["bytes"] == f_sz, f"Pinned bytes mismatch {rel} ({tid})"
            assert pf["manifest"] == f_man, f"Pinned manifest mismatch {rel} ({tid})"
            total_pins += 1
        # rational bounds strict [int, int>0]
        rb = {}
        for k, v in t["rational_bounds"].items():
            assert isinstance(v, list) and len(v) == 2 and is_strict_int(v[0]) and is_strict_int(v[1]) and v[1] > 0, (
                f"Bad rational bound {tid}.{k}: {v!r}"
            )
            rb[k] = Fraction(v[0], v[1])
        bmap[tid] = rb
    assert total_pins >= 140, f"Unexpected pinned file ref count: {total_pins}"

    # 3c. Cross-theorem exact rational chains & identities
    tr_chain = [
        bmap["THM-U01"]["heron_trG2_strict_ub"],
        bmap["THM-U04"]["c2_trG2_strict_ub"],
        bmap["THM-U01"]["c2_cap_t5_k4_trG2_strict_ub"],
        bmap["THM-U05"]["a1_allcd_trG2_strict_ub"],
        bmap["THM-U05"]["a5_trG2_strict_ub"],
        bmap["THM-U06"]["w6a_trG2_strict_ub"],
        bmap["THM-U06"]["w6b_trG2_strict_ub"],
        bmap["THM-U06"]["w6c_trG2_strict_ub"],
    ]
    for i in range(len(tr_chain) - 1):
        assert tr_chain[i] > tr_chain[i + 1], f"Tr(G^2) chain failed at index {i}"
    for k in (4, 5, 6, 7):
        assert bmap["THM-U01"][f"inf_g3_k{k}"] == Fraction(2, 16 * k * k - 16 * k + 7)
    assert bmap["THM-R01"]["r4_unaligned_proj_radius"] < bmap["THM-R02"]["r5_unaligned_proj_radius"] < bmap["THM-R03"]["r6_unaligned_proj_radius"]
    assert bmap["THM-R02"]["r5_povm_cluster_radius_wmin0"] < bmap["THM-R03"]["r6_povm_cluster_radius_wmin0"]
    assert bmap["THM-R02"]["r5_b3_radius"] < bmap["THM-R03"]["r6_b3_radius"]
    n01 = bmap["THM-N01"]
    assert (
        n01["rec_m5_SO3_WR_dF2_exact"]
        < n01["rec_m5_SO3_dF2_exact"]
        < n01["e57_m5_dF2_exact"]
        < n01["rec_m5_U3_dF2_exact"]
        < n01["rec_m5_mix33334_dF2_exact"]
        < n01["e57_m6_dF2_exact"]
        < n01["rec_m6_SO3_dF2_exact"]
        < n01["rec_m6_U3_dF2_exact"]
    )
    assert bmap["THM-P04"]["total_c3_cores_r4_to_r10"] == Fraction(65 + 3 + 12 + 6 + 78, 1)
    assert bmap["THM-F03"]["o3_allstate_nonpruned_frac"] == Fraction(40480, 43903)

    # 3d. The Valentiner clique certificates use negative trace at I/3.
    l08_stmt = tmap["THM-L08"]["statement_summary"]
    l08_scope = tmap["THM-L08"]["state_scope"]
    ms_txt = ms_p.read_text(encoding="utf-8")
    assert "100% KS13 orbits" not in l08_stmt, "THM-L08 overstates KS13 m=6/7 coverage as unqualified '100% KS13 orbits'"
    assert "`100%` `KS13` orbits" not in ms_txt, "CONSOLIDATED_THEOREMS.md overstates KS13 m=6/7 coverage as unqualified '`100%` `KS13` orbits'"
    assert "I3_for_33tails" in l08_scope, "The 33 Valentiner tail cliques require the I/3 marginal"
    assert bmap["THM-L08"]["val_r9_tails_I3_min_lb"] == 5
    assert bmap["THM-L07"]["e57_8of9_I3_integer_optimum"] == 9
    assert bmap["THM-L07"]["e57_8of9_I3_fractional_optimum"] == 7

    # 3e. Manuscript 35/35 bijection & Literature 16/16 bijection
    ms_ids = set(re.findall(r"THM-[A-Z]\d{2}", ms_txt))
    assert ms_ids == seen_ids, f"Manuscript ID mismatch: {ms_ids ^ seen_ids}"

    assert lit["default_claim_label"] == "literature"
    hv = lit["headline_verdict"]
    assert hv["new_lt45_two_qutrit_game_found"] is False
    assert hv["new_exclusion_of_5x8_6x7_4x10_4x11_found"] is False
    assert hv["arxiv_2612_hits_in_index"] == 0
    lit_entries = lit["entries"]
    assert len(lit_entries) == 16
    lit_ids = set()
    for e in lit_entries:
        assert e["claim_label"] == "literature", f"Non-literature label on {e['ref_id']}"
        lit_ids.add(e["ref_id"])
    exp_lit = {f"LIT-{i:02d}" for i in range(1, 17)}
    assert lit_ids == exp_lit, f"Bad lit IDs: {lit_ids ^ exp_lit}"
    lr_txt = lr_p.read_text(encoding="utf-8")
    lr_ids = set(re.findall(r"LIT-\d{2}", lr_txt))
    assert lr_ids == exp_lit, f"LITERATURE_REFRESH.md ID mismatch: {lr_ids ^ exp_lit}"

    # 3f. Exact reconciliation of results/lit_and_paper_summary_r11.json
    assert summ["kind"] == "round11_lit_and_paper_verified_summary"
    assert summ["verifier"] == "verify_lit_and_paper_r11.py"
    assert summ["frozen_manifests"] == 38
    assert summ["frozen_entries"] == 884
    assert summ["registry_sha256"] == sha256_file(reg_p)
    assert summ["registry_bytes"] == reg_p.stat().st_size
    assert summ["theorem_count"] == 35
    assert summ["pinned_file_refs"] == total_pins
    assert summ["literature_sha256"] == sha256_file(lit_p)
    assert summ["literature_entries"] == 16
    assert is_strict_int(summ["negative_controls_passed"]) and summ["negative_controls_passed"] >= 34
    return total_pins


def build_mirror(tmp_root):
    # Symlink frozen top-level dirs; copy RESULTS.md, HANDOFF.md, and round11/lit_and_paper
    for name in FROZEN_ROOTS:
        src = REPO / name
        if src.exists():
            os.symlink(src, tmp_root / name)
    shutil.copy2(REPO / "RESULTS.md", tmp_root / "RESULTS.md")
    shutil.copy2(REPO / "HANDOFF.md", tmp_root / "HANDOFF.md")
    r11 = tmp_root / "round11"
    r11.mkdir()
    shutil.copytree(TRACK, r11 / "lit_and_paper")
    return r11 / "lit_and_paper" / "verify_lit_and_paper_r11.py"


def run_mirror_verifier(vpy_path):
    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    return subprocess.run(
        ["/usr/bin/python3", "-B", str(vpy_path)],
        env=env_clean,
        capture_output=True,
        text=True,
    )


def step4_hostile_cli_disk_controls():
    results = []
    # Positive controls (2) + hostile CLI tampers (12)
    def run_case(name, expect_ok, mutator):
        with tempfile.TemporaryDirectory(prefix=f"r11_lit_{name}_") as td:
            troot = Path(td)
            vpy = build_mirror(troot)
            mutator(troot)
            proc = run_mirror_verifier(vpy)
            ok = (proc.returncode == 0)
            if ok != expect_ok:
                raise AssertionError(
                    f"CLI control {name!r} expected_ok={expect_ok}, got rc={proc.returncode}\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            results.append(name)

    # 1. Positive clean mirror baseline
    run_case("pos_clean_mirror", True, lambda r: None)

    # 2. Positive append-only RESULTS.md §13 simulation (CRITICAL for Round 11 integration!)
    def mut_append_s13(r):
        p = r / "RESULTS.md"
        p.write_bytes(p.read_bytes() + b"\n## 13. Round 11 update (2026-12-09)\nAppended integration test.\n")
    run_case("pos_results_append_s13", True, mut_append_s13)

    # 3..14: 12 hostile disk tampers
    def flip_byte(p, idx):
        b = bytearray(p.read_bytes())
        b[idx] ^= 1
        p.write_bytes(bytes(b))

    run_case("tamper_results_prefix_byte", False, lambda r: flip_byte(r / "RESULTS.md", 1000))
    run_case("tamper_results_end_prefix_byte", False, lambda r: flip_byte(r / "RESULTS.md", RESULTS_PIN_BYTES - 5))
    run_case("tamper_results_truncated", False, lambda r: (r / "RESULTS.md").write_bytes((r / "RESULTS.md").read_bytes()[: RESULTS_PIN_BYTES - 1]))
    run_case("tamper_handoff_byte", False, lambda r: flip_byte(r / "HANDOFF.md", 500))

    def mut_reg(fn):
        def _m(r):
            p = r / "round11" / "lit_and_paper" / "certs" / "theorem_registry_r11.json"
            obj = json.loads(p.read_text(encoding="utf-8"))
            fn(obj)
            p.write_text(json.dumps(obj), encoding="utf-8")
        return _m

    run_case("tamper_reg_pinned_sha", False, mut_reg(lambda o: o["theorems"][0]["pinned_files"][0].__setitem__("sha256", "0" * 64)))
    run_case("tamper_reg_pinned_bytes", False, mut_reg(lambda o: o["theorems"][0]["pinned_files"][0].__setitem__("bytes", o["theorems"][0]["pinned_files"][0]["bytes"] + 1)))
    def inject_float(r):
        p = r / "round11/lit_and_paper/certs/theorem_registry_r11.json"
        old = p.read_text(encoding="utf-8")
        new = old.replace("80910", "80910.0", 1)
        assert new != old, "float injection no-op"
        p.write_text(new, encoding="utf-8")
    run_case("tamper_reg_float_inject", False, inject_float)
    def drop_thm(o):
        o["theorems"].pop()
        o["theorem_count"] -= 1
    run_case("tamper_reg_drop_theorem", False, mut_reg(drop_thm))
    def swap_w6(o):
        for t in o["theorems"]:
            if t["id"] == "THM-U06":
                t["rational_bounds"]["w6c_trG2_strict_ub"] = [1, 2]
    run_case("tamper_reg_bad_bound_order", False, mut_reg(swap_w6))
    run_case("tamper_ms_drop_id", False, lambda r: (r / "round11/lit_and_paper/CONSOLIDATED_THEOREMS.md").write_text(
        (r / "round11/lit_and_paper/CONSOLIDATED_THEOREMS.md").read_text(encoding="utf-8").replace("THM-U08", "THM-X99"), encoding="utf-8"
    ))
    def mut_lit_exact(r):
        p = r / "round11/lit_and_paper/results/literature_refresh_r11.json"
        o = json.loads(p.read_text(encoding="utf-8"))
        o["entries"][-1]["claim_label"] = "exact"
        p.write_text(json.dumps(o), encoding="utf-8")
    run_case("tamper_lit_exact_label", False, mut_lit_exact)
    run_case("tamper_lit_drop_md_id", False, lambda r: (r / "round11/lit_and_paper/LITERATURE_REFRESH.md").write_text(
        (r / "round11/lit_and_paper/LITERATURE_REFRESH.md").read_text(encoding="utf-8").replace("LIT-16", "LIT-99"), encoding="utf-8"
    ))
    return results


def main(argv):
    if argv:
        raise SystemExit(f"ERROR: unexpected CLI arguments: {argv}")
    t0 = time.monotonic()
    frozen_index, track_bytes = step1_frozen_and_track_integrity()
    print(f"[1/4] Integrity OK: 884/884 frozen SHA-256 (38 manifests), RESULTS.md[:80910] & HANDOFF.md & CEGAR pins, 9/9 track SHA ({track_bytes} B), clean hygiene.", flush=True)
    n_defs = step2_ast_and_cli_guards()
    print(f"[2/4] AST purity ({n_defs} defs, 0 unused, 0 floats, stdlib-only) + 3/3 CLI guards (-O/PYTHONOPTIMIZE/--bogus) + --selftest baseline OK.", flush=True)
    n_pins = step3_independent_content_audit(frozen_index)
    print(f"[3/4] Independent content audit OK: 35/35 theorems, {n_pins} live-pinned frozen refs, exact rational chains, 16/16 literature, summary reconciled.", flush=True)
    ctrls = step4_hostile_cli_disk_controls()
    dt = time.monotonic() - t0
    print(f"[4/4] Hostile CLI disk controls OK: {len(ctrls)}/{len(ctrls)} (2 positive incl. append-only RESULTS.md §13 + 12 tampers).", flush=True)
    print(f"PASS audit_lit_and_paper.py in {dt:.2f}s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
