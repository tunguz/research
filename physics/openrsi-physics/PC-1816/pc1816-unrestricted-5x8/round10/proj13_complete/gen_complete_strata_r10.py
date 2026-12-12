#!/usr/bin/env python3
"""4-worker parallel exact stratum closure + Goldilocks frontier sweep for PC-1816 Round 10.

Closes COMPLETE canonical (m, n, d, S_AB) strata of A-A-disjoint projective games
(allowing ALL ray assignments a_{x,y} in {0,1,2} AND ARBITRARY B-B sharing outside A!)
with self-contained pure-RUP LRAT + verified collapse-safe pure-orth core lemma bundles.

Concurrency strictly <= 4 CPU cores (OMP_NUM_THREADS=1 etc.).
Respects clean compressed proof size budget so round10/proj13_complete/ stays compact (< 38 MB)
and stdlib Python 3.9.6 replay stays fast (< 60 s).
"""
import concurrent.futures
import gzip
import itertools
import json
import os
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
DRUP2LRAT = Path("/tmp/drup2lrat_r10")

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "round9" / "proj13_skel"))
sys.path.insert(0, str(ROOT / "round4" / "proj13"))

import enc_r10 as E10
import run_control_and_funnel_r9 as CF
import certify_core as CC
import verify_proj13_certs as V4

MAX_WORKERS = 4
# Hard cap on additional compressed proof bytes added by this script (~22 MB on top of ~14 MB T1 = ~36 MB total)
MAX_NEW_PROOF_BYTES = 22 * 1024 * 1024


def load_all_pure_orth_cores():
    """Load all 74 frozen pure-orth cores + any already-verified Round 10 certs in certs/."""
    all80 = CF.load_80_frozen_cores()
    cores = []
    for c in all80:
        if c["strict_distinct"]:
            continue
        rel = (
            f"round4/proj13/certs/{c['name']}"
            if c["round"] == "r4"
            else f"round5/proj13/certs/{c['name']}"
        )
        cores.append({
            "core_id": rel,
            "name": c["name"],
            "method": c["method"],
            "R": c["R"],
            "E": c["E"],
            "edges": [tuple(e) for e in c["edges"]],
            "adj": c["adj"],
        })
    for fp in sorted((ROOT / "round9" / "proj13_skel" / "certs").glob("r9_*.json")):
        obj = json.loads(fp.read_text(encoding="utf-8"))
        Rc = int(obj["R"])
        edges = [tuple(sorted((int(a), int(b)))) for a, b in obj["edges"]]
        adj = [set() for _ in range(Rc)]
        for a, b in edges:
            adj[a].add(b); adj[b].add(a)
        cores.append({
            "core_id": f"round9/proj13_skel/certs/{fp.name}",
            "name": fp.name,
            "method": obj["method"],
            "R": Rc, "E": len(edges), "edges": edges, "adj": adj,
        })
    for fp in sorted(CERTS.glob("r10_*.json")):
        obj = json.loads(fp.read_text(encoding="utf-8"))
        Rc = int(obj["R"])
        edges = [tuple(sorted((int(a), int(b)))) for a, b in obj["edges"]]
        adj = [set() for _ in range(Rc)]
        for a, b in edges:
            adj[a].add(b); adj[b].add(a)
        cores.append({
            "core_id": f"round10/proj13_complete/certs/{fp.name}",
            "name": fp.name,
            "method": obj["method"],
            "R": Rc, "E": len(edges), "edges": edges, "adj": adj,
        })
    return cores


def compile_drup_to_lrat(nv, cls, extra_cls=None, conf_cap=300000):
    """Compile pure-RUP DRUP -> backward-trimmed LRAT. Returns None if conf_cap exceeded."""
    from pysat.solvers import Solver
    all_cls = list(cls) + (list(extra_cls) if extra_cls else [])
    with Solver(name="cadical195", bootstrap_with=all_cls, with_proof=True) as slv:
        for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred",
                    "subsume", "compact", "inprocessing"):
            try:
                slv.configure({opt: 0})
            except Exception:
                pass
        if conf_cap is not None:
            slv.conf_budget(conf_cap)
            sat = slv.solve_limited()
        else:
            sat = slv.solve()
        if sat is not False:
            return None
        proof_lines = slv.get_proof()
        conflicts = int(slv.accum_stats().get("conflicts", 0))
    with tempfile.TemporaryDirectory(prefix="r10_elrat_") as td:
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


def slot_edge_to_lit_map(enc):
    """Build exact deterministic mapping from unordered pairs (u < v) on V_slots(E)
    to either True (always orthogonal intra-basis) or a positive SAT variable ID (AA or Z)."""
    m = enc["m"]
    d = enc["d"]
    n = enc["n"]
    Z = enc["Z"]
    AA = enc["AA"]
    ones_by_y = enc["ones_by_y"]
    priv_slot = enc["priv_slot"]
    e2l = {}
    # Intra-Alice triangles
    for x in range(m):
        for i in range(3):
            for j in range(i + 1, 3):
                e2l[(3 * x + i, 3 * x + j)] = True
    # Alice-Alice pairs (distinct Alice bases)
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            for a1 in range(3):
                for a2 in range(3):
                    e2l[(3 * x1 + a1, 3 * x2 + a2)] = AA[(x1, a1, x2, a2)]
    # Intra-Bob private-slot edges (same y >= d)
    for y in range(d, n):
        st = len(ones_by_y[y])
        ps = [priv_slot[(y, b)] for b in range(st, 3)]
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                e2l[(ps[i], ps[j])] = True
    # Alice to Bob private-slot edges (y >= d, b >= st)
    for y in range(d, n):
        st = len(ones_by_y[y])
        for b in range(st, 3):
            vs = priv_slot[(y, b)]
            for x in range(m):
                for a in range(3):
                    e2l[(3 * x + a, vs)] = Z[(x, a, y, b)]
    return e2l


def solve_single_matrix_worker(args):
    """Worker: solve one canonical E-matrix (m, n, d, E_mat) to EXACT_UNSAT (pure-RUP or CEGAR+M_lp)
    and return compact proof dict + any newly harvested M_lp certs (not yet saved to disk)."""
    m, n, d, mat_item, core_list, time_cap, conf_cap_lrat, lex_limit = args
    from pysat.solvers import Solver

    t0 = time.time()
    E_mat = mat_item["E"]
    enc = E10.build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=lex_limit)
    nv = enc["nv"]
    base_cls = enc["cls"]
    n_base = len(base_cls)
    n_slots = enc["n_slots"]
    e2l = slot_edge_to_lit_map(enc)
    AA = enc["AA"]
    Z = enc["Z"]
    ones_by_y = enc["ones_by_y"]
    priv_slot = enc["priv_slot"]

    # Fast pure-SAT check first!
    with Solver(name="cadical195", bootstrap_with=base_cls) as slv:
        slv.conf_budget(250000)
        res = slv.solve_limited()
        if res is False:
            # Pure combinatorial UNSAT! Compile pure-RUP LRAT directly!
            comp = compile_drup_to_lrat(nv, base_cls, None, conf_cap=conf_cap_lrat)
            if comp is None:
                return {"status": "LRAT_CAP", "mat_idx": mat_item["idx"], "dt": round(time.time() - t0, 2)}
            lrat_text, conf, _ = comp
            steps = sum(1 for ln in lrat_text.splitlines() if ln.strip())
            return {
                "status": "PURE_UNSAT",
                "mat_idx": mat_item["idx"],
                "non_cols": mat_item["non_cols"],
                "n_vars": nv,
                "n_base_clauses": n_base,
                "n_lazy_lemmas": 0,
                "conflicts": conf,
                "lrat_steps": steps,
                "lazy_lemmas": [],
                "lrat_text": lrat_text,
                "new_certs": [],
                "models": 0,
                "dt": round(time.time() - t0, 2),
            }
        if res is None:
            return {"status": "PURE_CAP", "mat_idx": mat_item["idx"], "dt": round(time.time() - t0, 2)}

        # Combinatorially SAT -> run collapse-safe pure-orth CEGAR directly on V_slots(E)!
        # Notice: in every model, the orthogonality graph on V_slots(E) is simply all intra-basis edges
        # PLUS all AA=True edges PLUS all Z(x,a,y,b)=True edges for private slots (y, b)!
        # WAIT: every shared Bob ray B_y[b] (b < st) ALREADY coincides with its Alice ray A_x[a0],
        # whose edges to other shared rays of B_y are in AA (enforced by clause [-S,-S,AA]!)
        # and whose edges to private slots of B_y are in Z (enforced by [-S, Z]!)!
        # So the graph on V_slots(E) is 100% IDENTICAL to the quotient graph R_q!!
        base_slot_edges = {e for e, lv in e2l.items() if lv is True}
        local_dyn = []
        new_certs = []  # (temp_id, cert_dict)
        lazy_records = []
        seen_cls = set()
        mods = 0
        b_co = 0
        b_lp = 0
        surv = 0

        # Precompute S_3^m symmetry generators for quick orbit blocking? Actually we have S_3 on each A_x,
        # wait: blocking ONLY the found embedding (or S_3 per Alice basis only when small) keeps lazy_records tiny!
        while time.time() - t0 < time_cap:
            if mods > 0:
                slv.conf_budget(200000)
                res = slv.solve_limited()
                if res is False:
                    break
                if res is None:
                    continue
            mods += 1
            mset = {v for v in slv.get_model() if v > 0}
            edges = set(base_slot_edges)
            var_edges = []
            for e, lv in e2l.items():
                if lv is not True and lv in mset:
                    edges.add(e)
                    var_edges.append(e)
            adj = [set() for _ in range(n_slots)]
            for u, v in edges:
                adj[u].add(v); adj[v].add(u)

            hit_core = None
            hit_emb = None
            for co in local_dyn + core_list:
                emb = CF.find_core_embedding(co, n_slots, adj, max_nodes=4000)
                if emb is not None:
                    hit_core = co
                    hit_emb = [int(emb[i]) for i in range(co["R"])]
                    b_co += 1
                    break

            if hit_core is None:
                all_e = sorted(edges)
                vs, Rn, el, adj_n, tris_n, nte_n = CC.normalize_graph(all_e)
                clp = CC.try_tier2_M_lp(vs, Rn, el, adj_n, tris_n, nte_n)
                if clp is not None:
                    cur = list(all_e)
                    for ed in var_edges:
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                        if c2 is not None:
                            cur = tr
                            clp = c2
                    for ed in sorted(base_slot_edges):
                        if ed not in cur:
                            continue
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                        if c2 is not None:
                            cur = tr
                            clp = c2
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(cur)
                    clp = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                    assert clp is not None
                    V4.verify_cert(clp)
                    tmp_id = f"__NEW__{mat_item['idx']}_{len(new_certs)}_{R2}v{len(e2)}e"
                    new_certs.append((tmp_id, clp))
                    hit_core = {
                        "core_id": tmp_id,
                        "R": R2, "E": len(e2),
                        "edges": [tuple(e) for e in e2],
                        "adj": a2,
                    }
                    local_dyn.append(hit_core)
                    hit_emb = [int(v2[i]) for i in range(R2)]
                    b_lp += 1
                else:
                    # Check M_sdp and regamma_sdp before flagging survivor!
                    csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="M_sdp", verbose=False)
                    if csdp is None:
                        csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="regamma_sdp", verbose=False)
                    if csdp is not None:
                        return {
                            "status": "SDP_ONLY",
                            "mat_idx": mat_item["idx"],
                            "models": mods,
                            "dt": round(time.time() - t0, 2),
                        }
                    # GENUINE SURVIVOR OF ALL PURE-ORTH CORES + M_LP + M_SDP + REGAMMA_SDP!!
                    lm_res = CF.try_lm_realize(n_slots, all_e, restarts=16)
                    return {
                        "status": "SURVIVOR_ALERT",
                        "mat_idx": mat_item["idx"],
                        "models": mods,
                        "n_slots": n_slots,
                        "E_count": len(all_e),
                        "lm_res": lm_res,
                        "dt": round(time.time() - t0, 2),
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
                lazy_records.append({
                    "core_id": hit_core["core_id"],
                    "phi": hit_emb,
                    "clause": list(cl),
                })
                slv.add_clause(list(cl))
        else:
            return {
                "status": "CEGAR_TIMEOUT",
                "mat_idx": mat_item["idx"],
                "models": mods,
                "b_co": b_co,
                "b_lp": b_lp,
                "dt": round(time.time() - t0, 2),
            }

    # CEGAR reached UNSAT! Pass 1 -> trim unused lazy lemmas -> Pass 2 compact LRAT!
    comp1 = compile_drup_to_lrat(nv, base_cls, [r["clause"] for r in lazy_records], conf_cap=conf_cap_lrat)
    if comp1 is None:
        return {"status": "LRAT_CAP", "mat_idx": mat_item["idx"], "models": mods, "dt": round(time.time() - t0, 2)}
    _, _, used_orig = comp1
    used_idxs = sorted(cid - n_base - 1 for cid in used_orig if cid > n_base)
    trimmed = [lazy_records[i] for i in used_idxs]
    comp2 = compile_drup_to_lrat(nv, base_cls, [r["clause"] for r in trimmed], conf_cap=conf_cap_lrat)
    if comp2 is None:
        return {"status": "LRAT_CAP", "mat_idx": mat_item["idx"], "models": mods, "dt": round(time.time() - t0, 2)}
    lrat_text, conf2, _ = comp2
    steps = sum(1 for ln in lrat_text.splitlines() if ln.strip())
    used_cids = {r["core_id"] for r in trimmed}
    kept_new = [(tid, cert) for (tid, cert) in new_certs if tid in used_cids]
    return {
        "status": "CEGAR_UNSAT",
        "mat_idx": mat_item["idx"],
        "non_cols": mat_item["non_cols"],
        "n_vars": nv,
        "n_base_clauses": n_base,
        "n_lazy_lemmas": len(trimmed),
        "conflicts": conf2,
        "lrat_steps": steps,
        "lazy_lemmas": [{"core_id": r["core_id"], "phi": r["phi"]} for r in trimmed],
        "lrat_text": lrat_text,
        "new_certs": kept_new,
        "models": mods,
        "dt": round(time.time() - t0, 2),
    }


def frontier_probe_worker(args):
    """Budgeted Goldilocks CEGAR probe (no LRAT output) for unclosed strata."""
    m, n, d, mat_item, core_list, time_cap, lex_limit = args
    from pysat.solvers import Solver

    t0 = time.time()
    E_mat = mat_item["E"]
    enc = E10.build_ematrix_cnf(m, n, d, E_mat, add_symbreak=True, lex_limit=lex_limit)
    n_slots = enc["n_slots"]
    e2l = slot_edge_to_lit_map(enc)
    base_slot_edges = {e for e, lv in e2l.items() if lv is True}

    mods = 0; b_co = 0; b_lp = 0; b_sdp = 0; surv = 0; lm_min = None
    local_dyn = []
    with Solver(name="cadical195", bootstrap_with=enc["cls"]) as slv:
        while time.time() - t0 < time_cap:
            slv.conf_budget(150000)
            res = slv.solve_limited()
            if res is False:
                return {"mat_idx": mat_item["idx"], "S_AB": mat_item["S_AB"], "status": "UNSAT",
                        "mods": mods, "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp, "surv": surv, "dt": round(time.time() - t0, 2)}
            if res is None:
                return {"mat_idx": mat_item["idx"], "S_AB": mat_item["S_AB"], "status": "SAT_CAP",
                        "mods": mods, "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp, "surv": surv, "dt": round(time.time() - t0, 2)}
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
            hit_edges = None
            for co in local_dyn + core_list:
                emb = CF.find_core_embedding(co, n_slots, adj, max_nodes=3000)
                if emb is not None:
                    hit_edges = [(min(emb[u], emb[v]), max(emb[u], emb[v])) for u, v in co["edges"]]
                    b_co += 1; break
            if hit_edges is None:
                all_e = sorted(edges)
                vs, Rn, el, adj_n, tris_n, nte_n = CC.normalize_graph(all_e)
                if CC.try_tier2_M_lp(vs, Rn, el, adj_n, tris_n, nte_n) is not None:
                    cur = list(all_e)
                    for ed in var_edges:
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        if CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2) is not None:
                            cur = tr
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(cur)
                    local_dyn.append({"R": R2, "E": len(e2), "edges": e2, "adj": a2})
                    hit_edges = cur; b_lp += 1
                else:
                    csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="M_sdp", verbose=False)
                    if csdp is None:
                        csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="regamma_sdp", verbose=False)
                    if csdp is not None:
                        hit_edges = all_e; b_sdp += 1
                    else:
                        surv += 1; hit_edges = all_e
                        lm_min = CF.try_lm_realize(n_slots, all_e, restarts=12)
            blk = sorted({-e2l[e] for e in hit_edges if e2l[e] is not True})
            slv.add_clause(blk)
    return {"mat_idx": mat_item["idx"], "S_AB": mat_item["S_AB"], "status": "BUDGET",
            "mods": mods, "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp, "surv": surv, "lm_min": lm_min, "dt": round(time.time() - t0, 2)}


def main():
    CERTS.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    assert DRUP2LRAT.exists(), f"Missing {DRUP2LRAT}"

    t_start = time.time()
    cab = CF.build_cabello_5x9_exact()
    cab_R = cab["R"]
    cab_adj = [set() for _ in range(cab_R)]
    for u, v in cab["edges"]:
        cab_adj[u].add(v); cab_adj[v].add(u)

    # 1. Exact canonical census for ALL (m, n, d, S_AB)
    print("=== Step 1: Exact Canonical A-A-Disjoint K_{2,2}-Free E-Matrix Census ===")
    census = {}
    mats_cache = {}
    for (m, n) in [(5, 8), (6, 7)]:
        sh = f"{m}x{n}"
        census[sh] = {"total": 0, "by_d": {}}
        for d in range(m + 1):
            ms = E10.enum_k22_d_matrices(m, n, d)
            mats_cache[(m, n, d)] = ms
            by_sab = defaultdict(list)
            for item in ms:
                by_sab[item["S_AB"]].append(item)
            census[sh]["total"] += len(ms)
            census[sh]["by_d"][str(d)] = {
                "total": len(ms),
                "by_sab": {str(s): len(v) for s, v in sorted(by_sab.items())},
            }
            print(f"  {sh} d={d}: total={len(ms):5d} | S_AB={sorted((s, len(v)) for s, v in by_sab.items())}")
        print(f"  {sh} GRAND TOTAL (d=0..{m}): {census[sh]['total']}")

    # Load existing pure-orth core pool (74 frozen + R10 A_0-star cores!)
    core_pool = load_all_pure_orth_cores()
    # Track canonical edge-set fingerprint for deduplicating harvested M_lp cores!
    core_fps = {(c["R"], tuple(sorted(c["edges"]))): c["core_id"] for c in core_pool}
    next_em_core_num = 1
    print(f"Loaded {len(core_pool)} pure-orth collapse-safe cores (74 frozen + {len(core_pool)-74} R10).")

    # 2. Ordered list of COMPLETE (m, n, d, S_AB) strata to close 100% with verified LRAT bundles!
    # Priority: highest-impact top-S_AB (d=0), d=5, top-S_AB (d=4, d=3, d=2, d=1)!
    target_strata = [
        # Top S_AB at d=0 (Zarankiewicz frontier — ALL ray assignments + arbitrary B-B sharing!)
        (5, 8, 0, 17, 30.0, 200000, 80),
        (6, 7, 0, 18, 30.0, 200000, 80),
        (6, 7, 0, 17, 30.0, 200000, 80),
        (5, 8, 0, 16, 45.0, 200000, 80),
        # High-d: d=5 (all fast strata first, then harder low-S_AB!)
        (5, 8, 5, 23, 20.0, 200000, 80),
        (5, 8, 5, 22, 20.0, 200000, 80),
        (5, 8, 5, 21, 20.0, 200000, 80),
        (5, 8, 5, 20, 20.0, 200000, 80),
        (5, 8, 5, 19, 20.0, 200000, 80),
        (5, 8, 5, 18, 20.0, 200000, 80),
        (5, 8, 5, 17, 25.0, 200000, 80),
        (6, 7, 5, 21, 20.0, 200000, 80),
        (6, 7, 5, 20, 20.0, 200000, 80),
        (6, 7, 5, 19, 20.0, 200000, 80),
        (6, 7, 5, 18, 25.0, 200000, 80),
        (6, 7, 5, 17, 30.0, 250000, 80),
        # High-d: d=4 top S_AB!
        (5, 8, 4, 22, 20.0, 150000, 80),
        (6, 7, 4, 21, 20.0, 150000, 80),
        (5, 8, 4, 21, 20.0, 150000, 80),
        (6, 7, 4, 20, 20.0, 150000, 80),
        # High-d: d=3, d=2, d=1 max-S_AB caps!
        (5, 8, 3, 21, 25.0, 150000, 80),
        (6, 7, 3, 21, 25.0, 150000, 80),
        (5, 8, 2, 20, 25.0, 150000, 80),
        (6, 7, 2, 20, 25.0, 150000, 80),
        (6, 7, 1, 19, 30.0, 150000, 80),
        (5, 8, 1, 18, 30.0, 150000, 80),
        # Next biggest complete strata if proof budget allows:
        (6, 7, 0, 16, 40.0, 150000, 80),
        (5, 8, 4, 20, 20.0, 120000, 80),
        (6, 7, 4, 19, 20.0, 120000, 80),
        (5, 8, 5, 16, 30.0, 250000, 80),
    ]

    closed_strata = []
    partial_strata = []
    new_proof_bytes = 0
    survivor_alerts = []

    print(f"\n=== Step 2: Closing Complete Strata (workers={MAX_WORKERS}, proof_budget={MAX_NEW_PROOF_BYTES/1e6:.1f} MB) ===")
    with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        for (m, n, d, sab, tcap, lcap, lex_lim) in target_strata:
            if new_proof_bytes >= MAX_NEW_PROOF_BYTES:
                print(f"  [BUDGET] Reached {new_proof_bytes:,} B >= {MAX_NEW_PROOF_BYTES:,} B; stopping exact LRAT strata.")
                break
            tag = f"{m}x{n}_d{d}_S{sab}"
            items = [it for it in mats_cache[(m, n, d)] if it["S_AB"] == sab]
            ts = time.time()
            # Pass lean copy of core_pool to workers
            core_snap = [
                {"core_id": c["core_id"], "R": c["R"], "E": c["E"], "edges": c["edges"], "adj": c["adj"]}
                for c in core_pool
            ]
            jobs = [(m, n, d, it, core_snap, tcap, lcap, lex_lim) for it in items]
            results = list(pool.map(solve_single_matrix_worker, jobs))

            ok_res = []
            fail_res = []
            for r in results:
                if r["status"] == "SURVIVOR_ALERT":
                    survivor_alerts.append({"tag": tag, **r})
                    print(f"  !!! SURVIVOR ALERT in {tag}: {r} !!!", flush=True)
                    fail_res.append(r)
                elif r["status"] in ("PURE_UNSAT", "CEGAR_UNSAT"):
                    ok_res.append(r)
                else:
                    fail_res.append(r)

            if len(ok_res) == len(items):
                # Register any newly harvested M_lp cores cleanly (with Cabello check + dedup)!
                tmp_to_real = {}
                for r in ok_res:
                    for (tid, clp) in r["new_certs"]:
                        fp = (int(clp["R"]), tuple(sorted(tuple(sorted((int(a), int(b)))) for a, b in clp["edges"])))
                        if fp in core_fps:
                            tmp_to_real[tid] = core_fps[fp]
                            continue
                        Rc = fp[0]; el = list(fp[1])
                        adj_c = [set() for _ in range(Rc)]
                        for a, b in el:
                            adj_c[a].add(b); adj_c[b].add(a)
                        co_tmp = {"R": Rc, "E": len(el), "edges": el, "adj": adj_c}
                        assert CF.find_core_embedding(co_tmp, cab_R, cab_adj, max_nodes=10000) is None, "Harvested core embedded in Cabello!"
                        fname = f"r10_em_mlp_{next_em_core_num:03d}_{Rc}v{len(el)}e.json"
                        next_em_core_num += 1
                        clp["name"] = fname
                        clp["source"] = f"round10/proj13_complete/gen_complete_strata_r10.py ({tag})"
                        (CERTS / fname).write_text(json.dumps(clp, separators=(",", ":")) + "\n", encoding="utf-8")
                        cid = f"round10/proj13_complete/certs/{fname}"
                        core_fps[fp] = cid
                        core_pool.append({
                            "core_id": cid, "name": fname, "method": clp["method"],
                            "R": Rc, "E": len(el), "edges": el, "adj": adj_c,
                        })
                        tmp_to_real[tid] = cid

                # Remap tmp core_ids inside lazy_lemmas and build compact gzipped bundle!
                proofs_list = []
                used_cids = set()
                n_pure = 0; n_cegar = 0; tot_steps = 0; tot_lazy = 0
                for r in sorted(ok_res, key=lambda x: x["mat_idx"]):
                    if r["status"] == "PURE_UNSAT":
                        n_pure += 1
                    else:
                        n_cegar += 1
                    ll = []
                    for rec in r["lazy_lemmas"]:
                        cid = tmp_to_real.get(rec["core_id"], rec["core_id"])
                        used_cids.add(cid)
                        ll.append({"core_id": cid, "phi": rec["phi"]})
                    tot_steps += r["lrat_steps"]
                    tot_lazy += len(ll)
                    proofs_list.append({
                        "mat_idx": r["mat_idx"],
                        "non_cols": r["non_cols"],
                        "n_vars": r["n_vars"],
                        "n_base_clauses": r["n_base_clauses"],
                        "n_lazy_lemmas": len(ll),
                        "conflicts": r["conflicts"],
                        "lrat_steps": r["lrat_steps"],
                        "lazy_lemmas": ll,
                        "lrat_text": r["lrat_text"],
                    })

                bundle = {
                    "schema": "pc1816_r10_ematrix_stratum_v1",
                    "tag": tag,
                    "m": m, "n": n, "d": d, "S_AB": sab,
                    "lex_limit": lex_lim,
                    "n_expected": len(items),
                    "cores_referenced": sorted(used_cids),
                    "proofs": proofs_list,
                }
                out_p = PROOFS / f"stratum_{tag}.bundle.json.gz"
                with gzip.open(out_p, "wt", encoding="utf-8", compresslevel=9) as fh:
                    json.dump(bundle, fh, separators=(",", ":"))
                sz = out_p.stat().st_size
                if new_proof_bytes + sz > MAX_NEW_PROOF_BYTES and len(closed_strata) >= 10:
                    # Keep budget clean: don't blow past budget with a single huge stratum!
                    out_p.unlink()
                    # Also remove any newly written certs ONLY used by this dropped stratum
                    print(f"  [SKIP-SIZE] {tag:14s}: {len(ok_res)}/{len(items)} UNSAT (steps={tot_steps}, {sz:,} B would exceed budget!)")
                    partial_strata.append({
                        "tag": tag, "m": m, "n": n, "d": d, "S_AB": sab,
                        "total": len(items), "closed_lrat": 0, "unsat_no_lrat_saved": len(ok_res),
                        "reason": f"bundle {sz:,} B exceeded size budget",
                        "dt": round(time.time() - ts, 2),
                    })
                    continue
                new_proof_bytes += sz
                info = {
                    "tag": tag, "m": m, "n": n, "d": d, "S_AB": sab,
                    "total": len(items), "closed_exact": len(items),
                    "pure_unsat": n_pure, "cegar_unsat": n_cegar,
                    "lrat_steps": tot_steps, "lazy_lemmas": tot_lazy,
                    "bundle_file": f"proofs/stratum_{tag}.bundle.json.gz",
                    "bundle_bytes": sz,
                    "dt": round(time.time() - ts, 2),
                }
                closed_strata.append(info)
                print(
                    f"  [100% EXACT] {tag:14s}: {len(items):3d}/{len(items):3d} "
                    f"(pure={n_pure:2d}, cegar={n_cegar:2d}) steps={tot_steps:6d} lazy={tot_lazy:4d} "
                    f"size={sz:9,d} B (cum={new_proof_bytes/1e6:5.2f} MB) dt={time.time()-ts:.1f}s",
                    flush=True,
                )
            else:
                st_counts = defaultdict(int)
                for r in results:
                    st_counts[r["status"]] += 1
                partial_strata.append({
                    "tag": tag, "m": m, "n": n, "d": d, "S_AB": sab,
                    "total": len(items), "closed_lrat": 0,
                    "status_counts": dict(st_counts),
                    "dt": round(time.time() - ts, 2),
                })
                print(f"  [PARTIAL]    {tag:14s}: {len(ok_res):3d}/{len(items):3d} ({dict(st_counts)}) dt={time.time()-ts:.1f}s", flush=True)

        # 3. Clean up any harvested certs in certs/r10_em_mlp_*.json NOT referenced by any saved bundle!
        referenced_all = set()
        for fp in sorted(PROOFS.glob("*.bundle.json.gz")):
            with gzip.open(fp, "rt", encoding="utf-8") as fh:
                b = json.load(fh)
            for cid in b.get("cores_referenced", []):
                referenced_all.add(cid)
        pruned_certs = 0
        for fp in sorted(CERTS.glob("r10_*.json")):
            cid = f"round10/proj13_complete/certs/{fp.name}"
            if cid not in referenced_all:
                fp.unlink()
                pruned_certs += 1
        if pruned_certs:
            print(f"  Pruned {pruned_certs} unreferenced harvested certs.")

        # 4. Budgeted Goldilocks Frontier Sweep across unclosed intermediate strata ([negative search])
        print("\n=== Step 3: Goldilocks Frontier CEGAR Sweep ([negative search]) ===")
        closed_keys = {(c["m"], c["n"], c["d"], c["S_AB"]) for c in closed_strata}
        # Also mark R9 Thm T1 (5x8 d=0 S_AB=0,1,2 and d=1 S_AB=3) & R9 Thm T3 (6x7 d=6 all 4) as closed by R9!
        r9_closed_keys = {(5, 8, 0, 0), (5, 8, 0, 1), (5, 8, 0, 2), (5, 8, 1, 3),
                          (6, 7, 6, 18), (6, 7, 6, 19), (6, 7, 6, 20), (6, 7, 6, 21)}
        frontier_targets = []
        # Sample 3 deterministic canonical matrices per intermediate S_AB stratum at d=0 (5x8 S=3..15, 6x7 S=0..16)
        for (m, n, s_lo, s_hi) in [(5, 8, 3, 15), (6, 7, 0, 16)]:
            by_s = defaultdict(list)
            for it in mats_cache[(m, n, 0)]:
                by_s[it["S_AB"]].append(it)
            for sab in range(s_lo, s_hi + 1):
                if (m, n, 0, sab) in closed_keys or (m, n, 0, sab) in r9_closed_keys:
                    continue
                lst = by_s[sab]
                if not lst:
                    continue
                # Deterministic pick: first, middle, last (up to 3 unique)
                picks = sorted({0, len(lst) // 2, len(lst) - 1})
                for pi in picks:
                    frontier_targets.append((m, n, 0, lst[pi]))

        core_snap = [
            {"core_id": c["core_id"], "R": c["R"], "E": c["E"], "edges": c["edges"], "adj": c["adj"]}
            for c in load_all_pure_orth_cores()
        ]
        fjobs = [(m, n, d, it, core_snap, 3.0, 80) for (m, n, d, it) in frontier_targets]
        fres = list(pool.map(frontier_probe_worker, fjobs))

    frontier_summary = []
    tot_f_mods = 0; tot_f_co = 0; tot_f_lp = 0; tot_f_sdp = 0; tot_f_surv = 0
    for (m, n, d, it), r in zip(frontier_targets, fres):
        tot_f_mods += r["mods"]; tot_f_co += r["b_co"]; tot_f_lp += r["b_lp"]
        tot_f_sdp += r["b_sdp"]; tot_f_surv += r["surv"]
        if r["surv"] > 0:
            survivor_alerts.append({"frontier": f"{m}x{n}_d{d}_S{it['S_AB']}", **r})
            print(f"  !!! FRONTIER SURVIVOR ALERT {m}x{n} d={d} S={it['S_AB']}: {r} !!!")
        frontier_summary.append({"shape": f"{m}x{n}", "d": d, **r})
    print(
        f"  Frontier sweep ({len(fres)} canonical E-matrices across d=0 Goldilocks): "
        f"models={tot_f_mods}, core={tot_f_co}, M_lp={tot_f_lp}, SDP={tot_f_sdp}, SURVIVED={tot_f_surv}!"
    )

    # 5. Build complete closed / total stratum table across ALL (5x8, 6x7) x (d, S_AB)!
    r10_closed_map = {(c["m"], c["n"], c["d"], c["S_AB"]): c for c in closed_strata}
    r9_closed_map = {
        (5, 8, 0, 0): "R9-T1", (5, 8, 0, 1): "R9-T1", (5, 8, 0, 2): "R9-T1",
        (5, 8, 1, 3): "R9-T1",
        (6, 7, 6, 18): "R9-T3", (6, 7, 6, 19): "R9-T3", (6, 7, 6, 20): "R9-T3", (6, 7, 6, 21): "R9-T3",
    }
    stratum_table = []
    totals_by_shape = {}
    for (m, n) in [(5, 8), (6, 7)]:
        sh = f"{m}x{n}"
        sh_tot = 0; sh_r10 = 0; sh_r9 = 0
        for d in range(m + 1):
            by_s = defaultdict(int)
            for it in mats_cache[(m, n, d)]:
                by_s[it["S_AB"]] += 1
            for sab, cnt in sorted(by_s.items()):
                sh_tot += cnt
                k = (m, n, d, sab)
                if k in r10_closed_map:
                    sh_r10 += cnt
                    st = "CLOSED_EXACT_R10"
                    cl = cnt
                    bfile = r10_closed_map[k]["bundle_file"]
                elif k in r9_closed_map:
                    sh_r9 += cnt
                    st = f"CLOSED_EXACT_{r9_closed_map[k]}"
                    cl = cnt
                    bfile = None
                else:
                    st = "OPEN"
                    cl = 0
                    bfile = None
                stratum_table.append({
                    "shape": sh, "d": d, "S_AB": sab,
                    "closed": cl, "total": cnt, "status": st, "bundle": bfile,
                })
        totals_by_shape[sh] = {
            "total_canonical_E": sh_tot,
            "closed_exact_r10": sh_r10,
            "closed_exact_r9": sh_r9,
            "closed_exact_total": sh_r10 + sh_r9,
            "open_remaining": sh_tot - sh_r10 - sh_r9,
        }

    out_summary = {
        "schema": "pc1816_r10_complete_strata_v1",
        "elapsed_s": round(time.time() - t_start, 2),
        "totals_by_shape": totals_by_shape,
        "closed_strata_r10": closed_strata,
        "partial_strata_notes": partial_strata,
        "r10_certs_on_disk": sorted(fp.name for fp in CERTS.glob("r10_*.json")),
        "new_proof_bytes": new_proof_bytes,
        "survivor_alerts": survivor_alerts,
        "frontier_sweep_totals": {
            "matrices_sampled": len(fres),
            "models": tot_f_mods,
            "killed_core": tot_f_co,
            "killed_mlp": tot_f_lp,
            "killed_sdp": tot_f_sdp,
            "survived": tot_f_surv,
        },
        "frontier_sweep_details": frontier_summary,
        "census": census,
        "stratum_table": stratum_table,
    }
    (RESULTS / "complete_strata_r10.json").write_text(json.dumps(out_summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== ALL DONE in {time.time()-t_start:.1f}s! ===")
    print("Totals by shape:", json.dumps(totals_by_shape, indent=2))
    print(f"Closed R10 complete strata: {len(closed_strata)} | New proof bytes: {new_proof_bytes:,} B | Survivor alerts: {len(survivor_alerts)}")


if __name__ == "__main__":
    main()
