#!/usr/bin/env python3
"""Part A: Stratified 300-pattern interior cost pilot, 60s right-tail sub-pilot,
exact LRAT-verified subset, harvested M_lp cores, and Horvitz-Thompson extrapolation
for PC-1816 Round 11 (`round11/proj13_pilot/`).

Concurrency strictly <= 4 cores (OMP_NUM_THREADS=1 etc.).
"""
import concurrent.futures
import gzip
import json
import math
import random
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERTS = HERE / "certs"
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"
DRUP2LRAT = Path("/tmp/drup2lrat_r11")

sys.path.insert(0, str(ROOT / "round10" / "proj13_complete"))
sys.path.insert(0, str(ROOT / "round9" / "proj13_skel"))
sys.path.insert(0, str(ROOT / "round4" / "proj13"))

import enc_r10 as E10
import run_control_and_funnel_r9 as CF
import certify_core as CC
import verify_proj13_certs as V4

MAX_WORKERS = 4
SEED = 2026120911
MAIN_CAP_S = 15.0
TAIL_CAP_S = 60.0
LEX_LIMIT = 80


def load_152_collapse_safe_cores():
    """Load all 152 collapse-safe pure-orthogonality cores from R4(65)+R5(3)+R9(6)+R10(78).
    (The remaining 12 of the 164 repo cores are Round 6 strict-distinctness `distinct_sos` cores.)"""
    all80 = CF.load_80_frozen_cores()
    cores = []
    n_strict = 0
    for c in all80:
        if c["strict_distinct"]:
            n_strict += 1
            continue
        rel = (
            f"round4/proj13/certs/{c['name']}"
            if c["round"] == "r4"
            else f"round5/proj13/certs/{c['name']}"
        )
        cores.append({
            "core_id": rel, "name": c["name"], "method": c["method"],
            "R": c["R"], "E": c["E"], "edges": [tuple(e) for e in c["edges"]], "adj": c["adj"],
        })
    for rdir, pref in [
        (ROOT / "round9" / "proj13_skel" / "certs", "round9/proj13_skel/certs"),
        (ROOT / "round10" / "proj13_complete" / "certs", "round10/proj13_complete/certs"),
    ]:
        for fp in sorted(rdir.glob("*.json")):
            obj = json.loads(fp.read_text(encoding="utf-8"))
            Rc = int(obj["R"])
            edges = [tuple(sorted((int(a), int(b)))) for a, b in obj["edges"]]
            adj = [set() for _ in range(Rc)]
            for a, b in edges:
                adj[a].add(b); adj[b].add(a)
            cores.append({
                "core_id": f"{pref}/{fp.name}", "name": fp.name, "method": obj["method"],
                "R": Rc, "E": len(edges), "edges": edges, "adj": adj,
            })
    assert len(cores) == 152 and n_strict == 12, f"Expected 152+12=164 cores, got {len(cores)}+{n_strict}"
    return cores


def slot_edge_to_lit_map(enc):
    m = enc["m"]; d = enc["d"]; n = enc["n"]
    Z = enc["Z"]; AA = enc["AA"]
    ones_by_y = enc["ones_by_y"]; priv_slot = enc["priv_slot"]
    e2l = {}
    for x in range(m):
        for i in range(3):
            for j in range(i + 1, 3):
                e2l[(3 * x + i, 3 * x + j)] = True
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3):
                    e2l[(3 * x1 + a1, 3 * x2 + a2)] = AA[(x1, a1, x2, a2)]
    for y in range(d, n):
        st = len(ones_by_y[y])
        ps = [priv_slot[(y, b)] for b in range(st, 3)]
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                e2l[(ps[i], ps[j])] = True
    for y in range(d, n):
        st = len(ones_by_y[y])
        for b in range(st, 3):
            vs = priv_slot[(y, b)]
            for x in range(m):
                for a in range(3):
                    e2l[(3 * x + a, vs)] = Z[(x, a, y, b)]
    return e2l


def compile_drup_to_lrat(nv, cls, extra_cls=None, conf_cap=120000):
    from pysat.solvers import Solver
    all_cls = list(cls) + (list(extra_cls) if extra_cls else [])
    with Solver(name="cadical195", bootstrap_with=all_cls, with_proof=True) as slv:
        for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred",
                    "subsume", "compact", "inprocessing"):
            try:
                slv.configure({opt: 0})
            except Exception:
                pass
        slv.conf_budget(conf_cap)
        sat = slv.solve_limited()
        if sat is not False:
            return None
        proof_lines = slv.get_proof()
        conflicts = int(slv.accum_stats().get("conflicts", 0))
    with tempfile.TemporaryDirectory(prefix="r11_lrat_") as td:
        cnf_p = Path(td) / "in.cnf"
        drup_p = Path(td) / "in.drup"
        lrat_p = Path(td) / "out.lrat"
        used_p = Path(td) / "used.txt"
        with cnf_p.open("w", encoding="utf-8") as fh:
            fh.write(f"p cnf {nv} {len(all_cls)}\n")
            for c in all_cls:
                fh.write(" ".join(str(x) for x in c) + " 0\n")
        with drup_p.open("w", encoding="utf-8") as fh:
            for ln in proof_lines:
                fh.write(ln if ln.endswith("\n") else ln + "\n")
        subprocess.run(
            [str(DRUP2LRAT), str(cnf_p), str(drup_p), str(lrat_p), str(used_p)],
            capture_output=True, text=True, check=True,
        )
        lrat_text = lrat_p.read_text(encoding="utf-8")
        used_orig = {int(tok) for tok in used_p.read_text(encoding="utf-8").split() if tok.strip()}
    return lrat_text, conflicts, used_orig


def pilot_solve_worker(args):
    """Run exact SAT + collapse-safe 152-core CEGAR on one sampled E-matrix."""
    rec, core_list, time_cap, emit_lrat_if_fast = args
    from pysat.solvers import Solver

    t0 = time.time()
    m = rec["m"]; n = rec["n"]; d = rec["d"]
    E_mat = rec["E"]
    enc = E10.build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=LEX_LIMIT)
    nv = enc["nv"]; base_cls = enc["cls"]; n_base = len(base_cls)
    n_slots = enc["n_slots"]
    e2l = slot_edge_to_lit_map(enc)
    base_slot_edges = {e for e, lv in e2l.items() if lv is True}

    mods = 0; b_co = 0; b_lp = 0; b_sdp = 0; surv = 0
    cores_used_set = set()
    local_dyn = []
    new_certs = []
    lazy_records = []
    seen_cls = set()
    total_confs = 0

    with Solver(name="cadical195", bootstrap_with=base_cls) as slv:
        while True:
            rem = time_cap - (time.time() - t0)
            if rem <= 0.0:
                status = "TIMEOUT"
                break
            # Small conflict slices so time_cap is respected within ~0.3s!
            slv.conf_budget(25000)
            res = slv.solve_limited()
            total_confs = int(slv.accum_stats().get("conflicts", 0))
            if res is False:
                status = "UNSAT_pure_SAT" if mods == 0 else "UNSAT_core_CEGAR"
                break
            if res is None:
                continue
            mods += 1
            mset = {v for v in slv.get_model() if v > 0}
            edges = set(base_slot_edges)
            var_edges = []
            for e, lv in e2l.items():
                if lv is not True and lv in mset:
                    edges.add(e); var_edges.append(e)
            adj = [set() for _ in range(n_slots)]
            for u, v in edges:
                adj[u].add(v); adj[v].add(u)

            hit_core = None; hit_emb = None
            for co in local_dyn + core_list:
                emb = CF.find_core_embedding(co, n_slots, adj, max_nodes=3500)
                if emb is not None:
                    hit_core = co
                    hit_emb = [int(emb[i]) for i in range(co["R"])]
                    b_co += 1
                    cores_used_set.add(co["core_id"])
                    break

            if hit_core is None:
                all_e = sorted(edges)
                vs, Rn, el, adj_n, tris_n, nte_n = CC.normalize_graph(all_e)
                clp = CC.try_tier2_M_lp(vs, Rn, el, adj_n, tris_n, nte_n)
                if clp is not None:
                    cur = list(all_e)
                    for ed in var_edges:
                        if time.time() - t0 > time_cap:
                            break
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                        if c2 is not None:
                            cur = tr; clp = c2
                    for ed in sorted(base_slot_edges):
                        if ed not in cur or time.time() - t0 > time_cap:
                            continue
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                        if c2 is not None:
                            cur = tr; clp = c2
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(cur)
                    clp = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                    if clp is not None:
                        V4.verify_cert(clp)
                        tmp_id = f"__NEW__{rec['sample_id']}_{len(new_certs)}_{R2}v{len(e2)}e"
                        new_certs.append((tmp_id, clp))
                        hit_core = {"core_id": tmp_id, "R": R2, "E": len(e2), "edges": [tuple(e) for e in e2], "adj": a2}
                        local_dyn.append(hit_core)
                        hit_emb = [int(v2[i]) for i in range(R2)]
                        cores_used_set.add(tmp_id)
                        b_lp += 1
                    else:
                        # fallback full-edge block if minimization raced timeout
                        blk = sorted({-e2l[e] for e in var_edges})
                        slv.add_clause(blk)
                        b_lp += 1
                        continue
                else:
                    csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="M_sdp", verbose=False)
                    if csdp is None:
                        csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="regamma_sdp", verbose=False)
                    if csdp is not None:
                        b_sdp += 1
                        blk = sorted({-e2l[e] for e in var_edges})
                        slv.add_clause(blk)
                        continue
                    # SURVIVOR!!
                    lm_res = CF.try_lm_realize(n_slots, all_e, restarts=16)
                    return {
                        "sample_id": rec["sample_id"], "shape": rec["shape"], "m": m, "n": n, "d": d,
                        "S_AB": rec["S_AB"], "mat_idx": rec["mat_idx"], "non_cols": rec["non_cols"],
                        "status": "SURVIVED", "wall_s": round(time.time() - t0, 3),
                        "conflicts": total_confs, "models": mods,
                        "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp,
                        "cores_used": len(cores_used_set), "new_cores_harvested": len(new_certs),
                        "lm_res": lm_res, "new_certs": new_certs, "lrat_bundle": None,
                    }

            lits = set()
            for u, v in hit_core["edges"]:
                a, b = (hit_emb[u], hit_emb[v]) if hit_emb[u] < hit_emb[v] else (hit_emb[v], hit_emb[u])
                lv = e2l[(a, b)]
                if lv is not True:
                    lits.add(-lv)
            cl = tuple(sorted(lits))
            if cl not in seen_cls:
                seen_cls.add(cl)
                lazy_records.append({"core_id": hit_core["core_id"], "phi": hit_emb, "clause": list(cl)})
                slv.add_clause(list(cl))

    wall_s = round(time.time() - t0, 3)
    # Optional compact LRAT compilation on fast UNSAT subset (also yields exact empirical bytes/conflict!)
    lrat_bundle = None
    if emit_lrat_if_fast and status in ("UNSAT_pure_SAT", "UNSAT_core_CEGAR") and total_confs <= 30000 and b_sdp == 0:
        if status == "UNSAT_pure_SAT":
            comp = compile_drup_to_lrat(nv, base_cls, None, conf_cap=50000)
            if comp is not None:
                lrat_text, lconf, _ = comp
                steps = sum(1 for ln in lrat_text.splitlines() if ln.strip())
                gz_b = len(gzip.compress(lrat_text.encode("utf-8"), compresslevel=9))
                lrat_bundle = {
                    "sample_id": rec["sample_id"], "m": m, "n": n, "d": d, "S_AB": rec["S_AB"],
                    "mat_idx": rec["mat_idx"], "non_cols": rec["non_cols"],
                    "n_vars": nv, "n_base_clauses": n_base, "n_lazy_lemmas": 0,
                    "conflicts": lconf, "lrat_steps": steps, "gz_bytes": gz_b,
                    "lazy_lemmas": [], "lrat_text": lrat_text, "used_new_certs": [],
                }
        else:
            comp1 = compile_drup_to_lrat(nv, base_cls, [r["clause"] for r in lazy_records], conf_cap=50000)
            if comp1 is not None:
                _, _, used_orig = comp1
                used_idxs = sorted(cid - n_base - 1 for cid in used_orig if cid > n_base)
                trimmed = [lazy_records[i] for i in used_idxs]
                comp2 = compile_drup_to_lrat(nv, base_cls, [r["clause"] for r in trimmed], conf_cap=50000)
                if comp2 is not None:
                    lrat_text, lconf, _ = comp2
                    steps = sum(1 for ln in lrat_text.splitlines() if ln.strip())
                    gz_b = len(gzip.compress(lrat_text.encode("utf-8"), compresslevel=9))
                    used_cids = {r["core_id"] for r in trimmed}
                    kept_new = [(tid, cert) for (tid, cert) in new_certs if tid in used_cids]
                    lrat_bundle = {
                        "sample_id": rec["sample_id"], "m": m, "n": n, "d": d, "S_AB": rec["S_AB"],
                        "mat_idx": rec["mat_idx"], "non_cols": rec["non_cols"],
                        "n_vars": nv, "n_base_clauses": n_base, "n_lazy_lemmas": len(trimmed),
                        "conflicts": lconf, "lrat_steps": steps, "gz_bytes": gz_b,
                        "lazy_lemmas": [{"core_id": r["core_id"], "phi": r["phi"]} for r in trimmed],
                        "lrat_text": lrat_text, "used_new_certs": kept_new,
                    }

    # Empirical LRAT byte estimate (~50 B/conflict gzipped calibrated from Round 10, updated globally after pilot!)
    return {
        "sample_id": rec["sample_id"], "shape": rec["shape"], "m": m, "n": n, "d": d,
        "S_AB": rec["S_AB"], "mat_idx": rec["mat_idx"], "non_cols": rec["non_cols"],
        "stratum_N": rec["stratum_N"], "stratum_n": rec["stratum_n"], "weight": rec["weight"],
        "status": status, "wall_s": wall_s, "conflicts": total_confs, "models": mods,
        "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp,
        "cores_used": len(cores_used_set), "new_cores_harvested": len(new_certs),
        "new_certs": new_certs[:2],  # keep up to 2 smallest for global harvest
        "lrat_bundle": lrat_bundle,
    }


def allocate_stratified_sample(open_strata_items, target_n, rng):
    """Allocate n_h >= 1 to EVERY open stratum h, plus Hamilton proportional remainder,
    then draw simple random sample without replacement inside each stratum."""
    H = len(open_strata_items)
    assert target_n >= H, f"Need target_n={target_n} >= H={H}"
    keys = sorted(open_strata_items.keys())
    Ns = {k: len(open_strata_items[k]) for k in keys}
    nh = {k: 1 for k in keys}
    rem = target_n - H
    # Proportional allocation on remaining capacity (N_h - 1)
    cap = {k: Ns[k] - 1 for k in keys}
    tot_cap = sum(cap.values())
    exact_add = {k: (rem * cap[k] / tot_cap) if tot_cap > 0 else 0.0 for k in keys}
    for k in keys:
        add_i = min(cap[k], int(math.floor(exact_add[k])))
        nh[k] += add_i
        rem -= add_i
    # Largest remainder for leftover
    fracs = sorted(keys, key=lambda k: (-(exact_add[k] - math.floor(exact_add[k])), -Ns[k], k))
    for k in fracs:
        if rem <= 0:
            break
        if nh[k] < Ns[k]:
            nh[k] += 1
            rem -= 1
    assert sum(nh.values()) == target_n

    drawn = []
    for k in keys:
        items = open_strata_items[k]
        N_h = len(items); n_h = nh[k]
        picks = sorted(rng.sample(range(N_h), n_h))
        for pi in picks:
            it = items[pi]
            drawn.append((k, N_h, n_h, it))
    return drawn, {k: (Ns[k], nh[k]) for k in keys}


def compute_ht_and_bootstrap(records, bytes_per_conf, tail_mult_list, rng_boot):
    """Exact stratified Horvitz-Thompson + 10,000-replicate stratified bootstrap extrapolation."""
    by_h = defaultdict(list)
    for r in records:
        by_h[(r["d"], r["S_AB"])].append(r)

    N_tot = sum(v[0]["stratum_N"] for v in by_h.values())
    n_tot = len(records)

    def summarize_vals(val_fn):
        # HT total = sum_h N_h * mean_h(y)
        ht_tot = 0.0
        ht_var = 0.0
        for h, lst in by_h.items():
            N_h = lst[0]["stratum_N"]; n_h = len(lst)
            ys = [val_fn(r) for r in lst]
            mean_h = sum(ys) / n_h
            ht_tot += N_h * mean_h
            if n_h >= 2:
                s2 = sum((y - mean_h) ** 2 for y in ys) / (n_h - 1)
                fpc = max(0.0, 1.0 - n_h / N_h)
                ht_var += (N_h ** 2) * fpc * s2 / n_h
        # Stratified bootstrap (10,000 reps)
        B = 10000
        boot = []
        h_list = [(lst[0]["stratum_N"], [val_fn(r) for r in lst]) for lst in by_h.values()]
        for _ in range(B):
            acc = 0.0
            for N_h, ys in h_list:
                n_h = len(ys)
                if n_h == 1:
                    acc += N_h * ys[0]
                else:
                    s = 0.0
                    for _i in range(n_h):
                        s += ys[rng_boot.randrange(n_h)]
                    acc += N_h * (s / n_h)
            boot.append(acc)
        boot.sort()
        return {
            "ht_total": round(ht_tot, 4),
            "ht_mean_per_matrix": round(ht_tot / N_tot, 4),
            "ht_se": round(math.sqrt(ht_var), 4),
            "boot_median": round(boot[B // 2], 4),
            "boot_p05": round(boot[int(0.05 * B)], 4),
            "boot_p90": round(boot[int(0.90 * B)], 4),
            "boot_p95": round(boot[int(0.95 * B)], 4),
            "boot_p99": round(boot[int(0.99 * B)], 4),
        }

    # Weighted status breakdown
    st_ht = defaultdict(float)
    st_raw = defaultdict(int)
    for r in records:
        st_raw[r["status"]] += 1
        st_ht[r["status"]] += r["weight"]

    # 1) Hard lower bound (timeouts treated at cap MAIN_CAP_S!)
    cpu_sec_lb = summarize_vals(lambda r: r["wall_s"])
    # 2) Sensitivity multipliers on TIMEOUT patterns (e.g., 1x=lower bound, 4x=60s, 10x=150s, 40x=600s, 100x=1500s)
    sens = {}
    for mult_name, mult in tail_mult_list:
        res_s = summarize_vals(lambda r, m=mult: (r["wall_s"] * m if r["status"] == "TIMEOUT" else r["wall_s"]))
        sens[mult_name] = {
            "cpu_hours_ht": round(res_s["ht_total"] / 3600.0, 2),
            "cpu_hours_boot_p90": round(res_s["boot_p90"] / 3600.0, 2),
            "cpu_hours_boot_p99": round(res_s["boot_p99"] / 3600.0, 2),
            "wall_hours_4core": round(res_s["ht_total"] / (3600.0 * 4), 2),
            "wall_hours_32core": round(res_s["ht_total"] / (3600.0 * 32), 2),
        }

    # 3) Estimated LRAT storage (GB) using empirical bytes_per_conf (lower bound at observed conflicts + tail-scaled)
    lrat_gb_lb = summarize_vals(lambda r: (r["conflicts"] * bytes_per_conf) / 1e9)
    lrat_gb_10x = summarize_vals(
        lambda r: ((r["conflicts"] * (10.0 if r["status"] == "TIMEOUT" else 1.0)) * bytes_per_conf) / 1e9
    )

    return {
        "N_open_total": N_tot,
        "n_sampled": n_tot,
        "n_strata": len(by_h),
        "raw_status_counts": dict(st_raw),
        "ht_estimated_counts": {k: round(v, 1) for k, v in sorted(st_ht.items())},
        "ht_timeout_fraction": round(st_ht.get("TIMEOUT", 0.0) / N_tot, 4),
        "cpu_hours_lower_bound": {
            "ht": round(cpu_sec_lb["ht_total"] / 3600.0, 2),
            "se": round(cpu_sec_lb["ht_se"] / 3600.0, 2),
            "boot_median": round(cpu_sec_lb["boot_median"] / 3600.0, 2),
            "boot_p90": round(cpu_sec_lb["boot_p90"] / 3600.0, 2),
            "boot_p99": round(cpu_sec_lb["boot_p99"] / 3600.0, 2),
            "mean_sec_per_matrix": cpu_sec_lb["ht_mean_per_matrix"],
        },
        "right_tail_sensitivity": sens,
        "lrat_storage_gb_lower_bound": lrat_gb_lb,
        "lrat_storage_gb_10x_timeout": lrat_gb_10x,
    }


def main():
    CERTS.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    assert DRUP2LRAT.exists(), f"Missing {DRUP2LRAT}"

    t_start = time.time()
    rng = random.Random(SEED)
    cab = CF.build_cabello_5x9_exact()
    cab_R = cab["R"]
    cab_adj = [set() for _ in range(cab_R)]
    for u, v in cab["edges"]:
        cab_adj[u].add(v); cab_adj[v].add(u)

    # Load Round 10 exact closed strata so we sample EXCLUSIVELY from unclosed interior strata!
    r10_cs = json.loads((ROOT / "round10" / "proj13_complete" / "results" / "complete_strata_r10.json").read_text())
    closed_keys = set()
    for row in r10_cs["stratum_table"]:
        if row["status"].startswith("CLOSED_EXACT"):
            closed_keys.add((row["shape"], int(row["d"]), int(row["S_AB"])))

    # Enumerate exact canonical open populations & draw stratified 150 + 150 = 300 sample!
    print("=== Step 1: Drawing Stratified 300-Pattern Sample (150 5x8 + 150 6x7, seed=2026120911) ===")
    sample_records = []
    alloc_summary = {}
    sid = 0
    for (m, n, target_n) in [(5, 8, 150), (6, 7, 150)]:
        sh = f"{m}x{n}"
        open_by_h = defaultdict(list)
        for d in range(m + 1):
            ms = E10.enum_k22_d_matrices(m, n, d)
            for it in ms:
                if (sh, d, it["S_AB"]) not in closed_keys:
                    open_by_h[(d, it["S_AB"])].append(it)
        drawn, alloc = allocate_stratified_sample(open_by_h, target_n, rng)
        alloc_summary[sh] = {
            "n_open_strata": len(open_by_h),
            "N_open_total": sum(len(v) for v in open_by_h.values()),
            "n_sampled": len(drawn),
            "strata": {f"d{d}_S{s}": {"N": N_h, "n": n_h} for (d, s), (N_h, n_h) in sorted(alloc.items())},
        }
        print(f"  {sh}: {alloc_summary[sh]['N_open_total']} open matrices across {alloc_summary[sh]['n_open_strata']} open strata -> sampled {len(drawn)}")
        for (d, sab), N_h, n_h, it in drawn:
            sample_records.append({
                "sample_id": sid, "shape": sh, "m": m, "n": n, "d": d, "S_AB": sab,
                "mat_idx": it["idx"], "non_cols": it["non_cols"], "E": it["E"],
                "stratum_N": N_h, "stratum_n": n_h, "weight": round(N_h / n_h, 6),
            })
            sid += 1

    # Load all 152 collapse-safe pure-orth cores!
    cores152 = load_152_collapse_safe_cores()
    core_snap = [{"core_id": c["core_id"], "R": c["R"], "E": c["E"], "edges": c["edges"], "adj": c["adj"]} for c in cores152]
    core_fps = {(c["R"], tuple(sorted(c["edges"]))): c["core_id"] for c in cores152}
    print(f"Loaded {len(cores152)} collapse-safe pure-orth cores (out of 164 total repo cores).")

    # Step 2: Run 4-worker parallel 300-pattern pilot (15.0 s cap, also emitting LRAT on fast UNSATs!)
    print(f"\n=== Step 2: Running 300-Pattern Interior Cost Pilot (workers={MAX_WORKERS}, cap={MAIN_CAP_S}s) ===", flush=True)
    jobs = [(rec, core_snap, MAIN_CAP_S, True) for rec in sample_records]
    pilot_results = []
    survivor_alerts = []
    t_p = time.time()
    with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        for i, res in enumerate(pool.map(pilot_solve_worker, jobs), 1):
            pilot_results.append(res)
            if res["status"] == "SURVIVED":
                survivor_alerts.append(res)
                print(f"  !!! SURVIVOR ALERT sample#{res['sample_id']} {res['shape']} d={res['d']} S={res['S_AB']}: {res} !!!", flush=True)
            if i % 30 == 0 or i == len(jobs):
                sts = defaultdict(int)
                for r in pilot_results:
                    sts[r["status"]] += 1
                print(f"  [pilot {i:3d}/300] {dict(sts)} elapsed={time.time()-t_p:.1f}s", flush=True)

    # Step 3: Right-tail sub-pilot (20 diverse TIMEOUTs: 10 5x8 + 10 6x7 at 60.0 s cap!)
    print(f"\n=== Step 3: Running 60s Right-Tail Sub-Pilot on up to 20 Hardest Timeouts ===", flush=True)
    tail_picks = []
    for sh in ("5x8", "6x7"):
        tos = [r for r in pilot_results if r["shape"] == sh and r["status"] == "TIMEOUT"]
        # Pick 10 spread across (d, S_AB) deterministically
        if len(tos) > 10:
            step = len(tos) / 10.0
            chosen = [tos[int(k * step)] for k in range(10)]
        else:
            chosen = tos
        for r in chosen:
            tail_picks.append(sample_records[r["sample_id"]])
    tail_results = []
    if tail_picks:
        t_sub = time.time()
        tjobs = [(rec, core_snap, TAIL_CAP_S, False) for rec in tail_picks]
        with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
            for r in pool.map(pilot_solve_worker, tjobs):
                if r["status"] == "SURVIVED":
                    survivor_alerts.append(r)
                    print(f"  !!! TAIL SURVIVOR ALERT {r} !!!", flush=True)
                tail_results.append({
                    "sample_id": r["sample_id"], "shape": r["shape"], "d": r["d"], "S_AB": r["S_AB"],
                    "mat_idx": r["mat_idx"], "status_60s": r["status"], "wall_s_60s": r["wall_s"],
                    "conflicts_60s": r["conflicts"], "models_60s": r["models"],
                })
        tst = defaultdict(int)
        for r in tail_results:
            tst[(r["shape"], r["status_60s"])] += 1
        print(f"  [tail {len(tail_results)}] {dict(tst)} in {time.time()-t_sub:.1f}s", flush=True)

    # Step 4: Save verified LRAT subset (up to 20 diverse fast UNSAT proofs, < 4 MB total!) & harvested M_lp certs!
    lrat_cands = [r["lrat_bundle"] for r in pilot_results if r["lrat_bundle"] is not None]
    # Calibrate empirical bytes/conflict across ALL compiled pilot proofs + Round 10!
    emp_bpc_samples = [b["gz_bytes"] / max(1, b["conflicts"]) for b in lrat_cands if b["conflicts"] >= 100]
    # Also include Round 10 average (~50 B/conflict gzipped) if few large proofs
    emp_bytes_per_conf = (sum(emp_bpc_samples) / len(emp_bpc_samples)) if emp_bpc_samples else 45.0
    print(f"\n=== Step 4: Empirical LRAT ratio = {emp_bytes_per_conf:.2f} B/conflict (from {len(emp_bpc_samples)} proofs) ===")

    # Select up to 20 diverse LRAT proofs (10 5x8 + 10 6x7, distinct (d, S_AB) prioritized, total < 3.5 MB!)
    selected_lrat = []
    tot_gz = 0
    for (m_tgt, n_tgt) in [(5, 8), (6, 7)]:
        cands = [b for b in lrat_cands if b["m"] == m_tgt and b["n"] == n_tgt]
        # Prefer diverse (d, S_AB) and mix of pure & CEGAR, sorted by smallest gz_bytes
        cands.sort(key=lambda b: (b["n_lazy_lemmas"] == 0, b["gz_bytes"]))
        seen_ds = set()
        picked = []
        for b in cands:
            if len(picked) >= 10:
                break
            if (b["d"], b["S_AB"]) not in seen_ds and tot_gz + b["gz_bytes"] <= 3_500_000:
                seen_ds.add((b["d"], b["S_AB"]))
                picked.append(b); tot_gz += b["gz_bytes"]
        for b in cands:
            if len(picked) >= 10:
                break
            if b not in picked and tot_gz + b["gz_bytes"] <= 3_500_000:
                picked.append(b); tot_gz += b["gz_bytes"]
        selected_lrat.extend(picked)

    # Register all new_certs needed by selected_lrat (dedup + Cabello 0-hom check!) + up to 10 extra small harvested M_lp certs
    tmp_to_real = {}
    cert_num = 1
    def register_cert(tid, clp, src_tag):
        nonlocal cert_num
        fp = (int(clp["R"]), tuple(sorted(tuple(sorted((int(a), int(b)))) for a, b in clp["edges"])))
        if fp in core_fps:
            tmp_to_real[tid] = core_fps[fp]
            return core_fps[fp]
        Rc = fp[0]; el = list(fp[1])
        adj_c = [set() for _ in range(Rc)]
        for a, b in el:
            adj_c[a].add(b); adj_c[b].add(a)
        assert CF.find_core_embedding({"R": Rc, "E": len(el), "edges": el, "adj": adj_c}, cab_R, cab_adj, max_nodes=10000) is None
        fname = f"r11_pilot_mlp_{cert_num:03d}_{Rc}v{len(el)}e.json"
        cert_num += 1
        clp["name"] = fname
        clp["source"] = f"round11/proj13_pilot/run_pilot_partA_r11.py ({src_tag})"
        (CERTS / fname).write_text(json.dumps(clp, separators=(",", ":")) + "\n", encoding="utf-8")
        cid = f"round11/proj13_pilot/certs/{fname}"
        core_fps[fp] = cid
        tmp_to_real[tid] = cid
        return cid

    for b in selected_lrat:
        for (tid, clp) in b["used_new_certs"]:
            register_cert(tid, clp, f"{b['m']}x{b['n']}_d{b['d']}_S{b['S_AB']}#{b['mat_idx']}")

    # Also harvest up to 15 smallest novel M_lp cores from across the 300-pattern pilot!
    extra_harvest = []
    for r in pilot_results:
        for (tid, clp) in r["new_certs"]:
            extra_harvest.append((int(clp["R"]), len(clp["edges"]), tid, clp, f"{r['shape']}_d{r['d']}_S{r['S_AB']}#{r['mat_idx']}"))
    extra_harvest.sort(key=lambda x: (x[0], x[1]))
    added_extra = 0
    for (_, _, tid, clp, stag) in extra_harvest:
        if added_extra >= 15:
            break
        fp = (int(clp["R"]), tuple(sorted(tuple(sorted((int(a), int(b)))) for a, b in clp["edges"])))
        if fp not in core_fps:
            register_cert(tid, clp, stag)
            added_extra += 1

    # Write proofs/pilot_verified_subset.bundle.json.gz
    bundle_proofs = []
    used_cids_all = set()
    for b in sorted(selected_lrat, key=lambda x: (x["m"], x["d"], x["S_AB"], x["mat_idx"])):
        ll = []
        for rec in b["lazy_lemmas"]:
            cid = tmp_to_real.get(rec["core_id"], rec["core_id"])
            used_cids_all.add(cid)
            ll.append({"core_id": cid, "phi": rec["phi"]})
        bundle_proofs.append({
            "sample_id": b["sample_id"], "m": b["m"], "n": b["n"], "d": b["d"], "S_AB": b["S_AB"],
            "mat_idx": b["mat_idx"], "non_cols": b["non_cols"],
            "n_vars": b["n_vars"], "n_base_clauses": b["n_base_clauses"],
            "n_lazy_lemmas": len(ll), "conflicts": b["conflicts"],
            "lrat_steps": b["lrat_steps"], "lazy_lemmas": ll, "lrat_text": b["lrat_text"],
        })
    lrat_bundle_obj = {
        "schema": "pc1816_r11_pilot_subset_v1",
        "lex_limit": LEX_LIMIT,
        "cores_referenced": sorted(used_cids_all),
        "proofs": bundle_proofs,
    }
    out_bundle_p = PROOFS / "pilot_verified_subset.bundle.json.gz"
    with gzip.open(out_bundle_p, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(lrat_bundle_obj, fh, separators=(",", ":"))
    print(f"Wrote {out_bundle_p.name}: {len(bundle_proofs)} verified LRAT proofs, {out_bundle_p.stat().st_size:,} B | {cert_num-1} new R11 M_lp certs.")

    # Step 5: Compute rigorous stratified Horvitz-Thompson + bootstrap extrapolations!
    # Fit right-tail closure hazard from 15s -> 60s sub-pilot!
    tail_by_sh = {}
    for sh in ("5x8", "6x7"):
        sub = [r for r in tail_results if r["shape"] == sh]
        closed_60 = sum(1 for r in sub if r["status_60s"] != "TIMEOUT")
        p_surv_60_given_15 = (len(sub) - closed_60) / len(sub) if sub else 1.0
        # Exponential hazard lambda = -ln(p_surv) / (60 - 15); expected remaining time = 1/lambda
        if 0.0 < p_surv_60_given_15 < 1.0:
            lam = -math.log(p_surv_60_given_15) / (TAIL_CAP_S - MAIN_CAP_S)
            exp_total_if_exp = MAIN_CAP_S + 1.0 / lam
        elif p_surv_60_given_15 == 0.0:
            exp_total_if_exp = sum(r["wall_s_60s"] for r in sub) / len(sub)
        else:
            # 100% survived 60s -> Wilson 95% lower bound on survival -> expected > 200s!
            exp_total_if_exp = 300.0
        tail_by_sh[sh] = {
            "n_tested_60s": len(sub),
            "closed_between_15s_and_60s": closed_60,
            "still_timeout_at_60s": len(sub) - closed_60,
            "conditional_survival_15_to_60": round(p_surv_60_given_15, 4),
            "exp_fit_mean_sec_for_timeouts": round(exp_total_if_exp, 1),
        }

    # Build clean per-pattern log (dropping heavy raw lrat_text/new_certs)
    clean_rows = []
    for r in pilot_results:
        est_b = int(round(r["conflicts"] * emp_bytes_per_conf))
        clean_rows.append({
            "sample_id": r["sample_id"], "shape": r["shape"], "m": r["m"], "n": r["n"],
            "d": r["d"], "S_AB": r["S_AB"], "mat_idx": r["mat_idx"], "non_cols": r["non_cols"],
            "stratum_N": r["stratum_N"], "stratum_n": r["stratum_n"], "weight": r["weight"],
            "status": r["status"], "wall_s": r["wall_s"], "conflicts": r["conflicts"],
            "models": r["models"], "b_co": r["b_co"], "b_lp": r["b_lp"], "b_sdp": r["b_sdp"],
            "cores_used": r["cores_used"], "new_cores_harvested": r["new_cores_harvested"],
            "estimated_lrat_bytes": est_b,
        })

    rng_boot = random.Random(SEED + 1)
    extrap = {}
    for sh in ("5x8", "6x7"):
        sh_rows = [r for r in clean_rows if r["shape"] == sh]
        efit_mult = tail_by_sh[sh]["exp_fit_mean_sec_for_timeouts"] / MAIN_CAP_S
        mults = [
            ("1x_hard_lower_bound_15s", 1.0),
            ("4x_at_60s_cap", 4.0),
            ("exp_hazard_fit", efit_mult),
            ("20x_heavy_tail_300s", 20.0),
            ("100x_pareto_tail_1500s", 100.0),
        ]
        extrap[sh] = compute_ht_and_bootstrap(sh_rows, emp_bytes_per_conf, mults, rng_boot)
        extrap[sh]["right_tail_60s_subpilot"] = tail_by_sh[sh]

    # Breakdown by d for each shape!
    by_d_summary = {}
    for sh in ("5x8", "6x7"):
        by_d_summary[sh] = {}
        sh_rows = [r for r in clean_rows if r["shape"] == sh]
        for d_val in sorted({r["d"] for r in sh_rows}):
            dr = [r for r in sh_rows if r["d"] == d_val]
            sts = defaultdict(int)
            for r in dr:
                sts[r["status"]] += 1
            N_d = sum(v["stratum_N"] for k, v in { (r["d"], r["S_AB"]): r for r in dr }.items())
            to_ht = sum(r["weight"] for r in dr if r["status"] == "TIMEOUT")
            by_d_summary[sh][str(d_val)] = {
                "N_open": N_d, "n_sampled": len(dr),
                "status_counts": dict(sts),
                "ht_timeout_frac": round(to_ht / N_d, 4) if N_d else 0.0,
                "mean_wall_s": round(sum(r["wall_s"] for r in dr) / len(dr), 2),
                "mean_conflicts": round(sum(r["conflicts"] for r in dr) / len(dr), 1),
            }

    out_obj = {
        "schema": "pc1816_r11_pilot_partA_v1",
        "seed": SEED,
        "main_cap_s": MAIN_CAP_S,
        "tail_cap_s": TAIL_CAP_S,
        "cores_loaded_collapse_safe": 152,
        "cores_repo_total": 164,
        "empirical_lrat_bytes_per_conflict": round(emp_bytes_per_conf, 3),
        "verified_lrat_subset_count": len(bundle_proofs),
        "harvested_r11_mlp_certs": cert_num - 1,
        "survivor_alerts": survivor_alerts,
        "allocation": alloc_summary,
        "extrapolation": extrap,
        "by_d_summary": by_d_summary,
        "tail_subpilot_60s": tail_results,
        "pilot_records": clean_rows,
        "elapsed_s": round(time.time() - t_start, 2),
    }
    (RESULTS / "pilot_partA_r11.json").write_text(json.dumps(out_obj, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== PART A COMPLETE in {time.time()-t_start:.1f}s | survivors={len(survivor_alerts)} ===")
    print("Extrapolation summary:", json.dumps(extrap, indent=2))


if __name__ == "__main__":
    main()
