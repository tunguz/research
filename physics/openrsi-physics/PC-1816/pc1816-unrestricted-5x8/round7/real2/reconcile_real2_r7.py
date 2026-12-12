#!/usr/bin/env python3
"""PC-1816 Round 7 standalone reconciler for the 80-orbit `real2` ({0, +-1, +-2}^3 \\ {0})
O(3, Z) all-state benchmark across Round 4, Round 6, and Round 7.

ZERO repository or third-party imports (stock Python 3.9+ stdlib only).
Rejects `python3 -O` and `PYTHONOPTIMIZE`.

Verifies:
  1. Every Round 7 shard in `round7/real2/certs/real2_r7_s*.json.gz` is <= 10 MiB (10,485,760 B)
     and total `certs/` size is <= 100 MiB (104,857,600 B).
  2. Strict pairwise disjointness across:
       - Frozen Round 4 indexed certificates (`round4/lib8to11/certs/cert_real*.json`, 13 orbits)
       - Frozen Round 6 pure-Z bundle (`round6/lib8to11/certs/real2_r6_s*.json.gz`, 45 orbits)
       - Round 7 pure-Z bundles (`round7/real2/certs/real2_r7_s*.json.gz`, up to 22 orbits)
  3. Exact canonical O(3, Z) (projective order 24) orbit sizes, explicit `K == 44 // m` for every
     Round 6 & Round 7 entry (and checks Round 4 target_K compatibility), and exact union against
     `round4/lib8to11/results/real2_orbits.jsonl` (80 unique indexed O(3, Z) orbits).
  4. Exact breakdown by `m` and by family tag (`tag`), plus exact downward-monotonicity
     coverage inside all C(26, m) subsets of `real2` for m in {8, 9, 10, 11}, strictly
     separating `empty_W` (W(B) = empty => W(A) = empty for all A <= B) from live `min >= K+1`
     (min(B) >= 5 => min(A) >= 5 for all A <= B with m_A in {9..m_B}).
  5. Separately notes the non-indexed Round 4 certificate `cert_rev_real5x11.json` (11 bases,
     not indexed inside `real2_orbits.jsonl`).

Usage:
  python3 -B reconcile_real2_r7.py --write   # writes results/reconciliation_real2_r7.json
  python3 -B reconcile_real2_r7.py           # verifies exact match with archived JSON
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path


MAX_SHARD_BYTES = 10 * 1024 * 1024
MAX_TOTAL_BYTES = 100 * 1024 * 1024


def chk(cond, msg):
    if not cond:
        raise ValueError(msg)


def enforce_debug():
    if not __debug__:
        raise SystemExit("ERROR: Run without -O (assertions required).")
    env = os.environ.get("PYTHONOPTIMIZE", "")
    if env not in ("", "0"):
        raise SystemExit(f"ERROR: PYTHONOPTIMIZE={env!r} forbidden.")


def strict_loads(text):
    def hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"duplicate JSON key {k!r}")
            d[k] = v
        return d

    def bad_const(c):
        raise ValueError(f"forbidden JSON constant {c!r}")

    return json.loads(text, object_pairs_hook=hook, parse_constant=bad_const)


def build_o3z_group():
    def canon_r(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        w = (v[0] // g, v[1] // g, v[2] // g)
        for c in w:
            if c != 0:
                return w if c > 0 else (-w[0], -w[1], -w[2])
        raise ValueError("zero ray")

    rays, seen = [], set()
    for v in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if v == (0, 0, 0):
            continue
        rv = canon_r(v)
        if rv not in seen:
            seen.add(rv)
            rays.append(rv)
    chk(len(rays) == 49, f"expected 49 rays, got {len(rays)}")
    dt = lambda a, b: a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    bases = [
        (i, j, k)
        for i in range(49)
        for j in range(i + 1, 49) if dt(rays[i], rays[j]) == 0
        for k in range(j + 1, 49) if dt(rays[i], rays[k]) == 0 and dt(rays[j], rays[k]) == 0
    ]
    chk(len(bases) == 26, f"expected 26 bases, got {len(bases)}")
    rm = {r: i for i, r in enumerate(rays)}
    bm = {frozenset(b): bi for bi, b in enumerate(bases)}
    bps = set()
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1, -1), repeat=3):
            rp = tuple(
                rm[canon_r((sgn[0] * r[perm[0]], sgn[1] * r[perm[1]], sgn[2] * r[perm[2]]))]
                for r in rays
            )
            bps.add(tuple(bm[frozenset(rp[ri] for ri in bas)] for bas in bases))
    bp_list = sorted(bps)
    chk(len(bp_list) == 24, f"expected 24 projective O(3,Z) elements, got {len(bp_list)}")
    return bp_list


def tree_stats(node):
    nodes = 0
    nG = 0
    max_gd = 0
    stk = [(node, 0)]
    while stk:
        nd, gd = stk.pop()
        nodes += 1
        if gd > max_gd:
            max_gd = gd
        tg = nd[0]
        if tg == "G":
            nG += 1
            stk.append((nd[2], gd + 1))
            stk.append((nd[3], gd + 1))
        elif tg == "F":
            stk.append((nd[3], gd))
        elif tg == "B":
            for ch in nd[2]:
                stk.append((ch, gd))
    return nodes, nG, max_gd


def r4_proof_type(d):
    asp = d.get("all_state_proof")
    if isinstance(asp, dict):
        return str(asp.get("type", asp.get("mode", "all_state")))
    return "all_state"


def main():
    enforce_debug()
    t0 = time.time()
    write_flag = "--write" in sys.argv[1:]
    r7_dir = Path(__file__).resolve().parent
    root = r7_dir.parent.parent
    r4_dir = root / "round4" / "lib8to11"
    r6_dir = root / "round6" / "lib8to11"

    o3z = build_o3z_group()

    def orbit_of(idx):
        return {tuple(sorted(bp[b] for b in idx)) for bp in o3z}

    # 1. Load 80-orbit benchmark index from Round 4 (read-only)
    bench_path = r4_dir / "results" / "real2_orbits.jsonl"
    raw_rows = [strict_loads(ln) for ln in bench_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    bench = {}
    for row in raw_rows:
        idx = sorted(row["idx"])
        m = len(idx)
        chk(7 <= m <= 11 and row["target"] == 44 // m, f"bad benchmark row {row}")
        orb = orbit_of(idx)
        co = min(orb)
        chk(co not in bench, f"duplicate benchmark orbit {idx}")
        bench[co] = {
            "tag": row["tag"],
            "idx": idx,
            "m": m,
            "K": 44 // m,
            "orbit_size": len(orb),
            "r4_status": row["status"],
            "orb_configs": orb,
        }
    chk(len(bench) == 80, f"expected 80 unique real2 benchmark orbits, got {len(bench)}")

    # 2. Load frozen Round 4 indexed certificates (`cert_real*.json`)
    r4_orbs = {}
    r4_non_indexed = []
    for p in sorted((r4_dir / "certs").glob("cert_*real*.json")):
        d = strict_loads(p.read_text(encoding="utf-8"))
        if p.name.startswith("cert_real") and "idx" in d:
            idx = sorted(d["idx"])
            orb = orbit_of(idx)
            co = min(orb)
            chk(co in bench, f"R4 cert {p.name} not in real2_orbits.jsonl")
            chk(co not in r4_orbs, f"duplicate R4 cert orbit {p.name}")
            chk("all_state_proof" in d and type(d["all_state_proof"]) is dict,
                f"R4 cert {p.name} missing all_state_proof")
            asp_k = d["all_state_proof"].get("K")
            chk(type(asp_k) is int and asp_k >= 44 // len(idx),
                f"R4 cert {p.name} K={asp_k} < 44 // {len(idx)}")
            pt = r4_proof_type(d)
            r4_orbs[co] = {
                "file": p.name,
                "idx": idx,
                "m": len(idx),
                "K": asp_k,
                "orbit_size": len(orb),
                "proof_type": pt,
                "is_empty_W": (pt == "empty_W"),
            }
        else:
            r4_non_indexed.append(p.name)
    chk(len(r4_orbs) == 13, f"expected 13 Round 4 indexed real2 certs, got {len(r4_orbs)}")

    # 3. Load frozen Round 6 pure-Z bundles (`real2_r6_s*.json.gz`)
    r6_orbs = {}
    r6_types = Counter()
    r6_shards = {}
    for p in sorted((r6_dir / "certs").glob("real2_r6_s*.json.gz")):
        with gzip.open(p, "rt", encoding="utf-8") as fh:
            d = strict_loads(fh.read())
        chk(d["kind"] == "real2_all_state_bundle_z6", f"bad R6 kind in {p.name}")
        sc = 0
        for e in d["entries"]:
            idx = sorted(e["idx"])
            m, K = e["m"], e["K"]
            chk(7 <= m <= 11 and K == 44 // m and len(idx) == m, f"bad R6 entry {idx}")
            orb = orbit_of(idx)
            chk(len(orb) == e["orbit_size"], f"R6 orbit_size mismatch {idx}")
            co = min(orb)
            chk(co in bench, f"R6 orbit not in benchmark: {idx}")
            chk(co not in r4_orbs, f"OVERLAP R6 vs R4: {idx}")
            chk(co not in r6_orbs, f"OVERLAP inside R6: {idx}")
            pt = e["proof"]["type"]
            r6_types[pt] += 1
            sc += len(orb)
            r6_orbs[co] = {
                "file": p.name,
                "tag": e["tag"],
                "idx": idx,
                "m": m,
                "K": K,
                "orbit_size": len(orb),
                "proof_type": pt,
                "is_empty_W": (pt == "empty_W"),
            }
        r6_shards[p.name] = {"orbits": len(d["entries"]), "o3z_configs": sc, "gz_bytes": p.stat().st_size}
    chk(len(r6_orbs) == 45, f"expected 45 Round 6 indexed real2 certs, got {len(r6_orbs)}")

    # 4. Load Round 7 pure-Z bundles (`real2_r7_s*.json.gz`)
    r7_orbs = {}
    r7_types = Counter()
    r7_shards = {}
    r7_tot_bytes = 0
    r7_tot_nodes = 0
    r7_tot_ng = 0
    r7_max_gd = 0
    r7_entries_detail = []
    for p in sorted((r7_dir / "certs").glob("real2_r7_s*.json.gz")):
        sz_b = p.stat().st_size
        chk(sz_b <= MAX_SHARD_BYTES, f"R7 shard {p.name} exceeds 10 MiB: {sz_b}")
        r7_tot_bytes += sz_b
        with gzip.open(p, "rt", encoding="utf-8") as fh:
            d = strict_loads(fh.read())
        chk(type(d) is dict and set(d.keys()) == {"kind", "entries"}, f"bad R7 bundle keys in {p.name}")
        chk(d["kind"] == "real2_all_state_bundle_z6", f"bad R7 kind in {p.name}")
        stc = Counter(); scfgs = 0; snd = 0; sng = 0; smgd = 0
        for e in d["entries"]:
            idx = sorted(e["idx"])
            m, K = e["m"], e["K"]
            chk(type(m) is int and 7 <= m <= 11 and type(K) is int and K == 44 // m and len(idx) == m,
                f"bad R7 entry header {idx}")
            orb = orbit_of(idx)
            chk(type(e["orbit_size"]) is int and len(orb) == e["orbit_size"], f"R7 orbit_size mismatch {idx}")
            co = min(orb)
            chk(co in bench, f"R7 orbit not in benchmark: {idx}")
            chk(co not in r4_orbs, f"OVERLAP R7 vs R4: {idx}")
            chk(co not in r6_orbs, f"OVERLAP R7 vs R6: {idx}")
            chk(co not in r7_orbs, f"OVERLAP inside R7: {idx}")
            pr = e["proof"]
            pt = pr["type"]
            nd = ng = mgd = 0
            if pt == "tree":
                nd, ng, mgd = tree_stats(pr["tree"])
                n_words = len(pr["words"]); n_cuts = len(pr["cuts"]); n_prunes = len(pr["prunes"])
            elif pt == "empty_W":
                n_words = 0; n_cuts = len(pr["cuts"]); n_prunes = 0
            elif pt == "clique":
                n_words = len(pr["words"]); n_cuts = len(pr["cuts"]); n_prunes = len(pr["pairs"])
            else:
                raise ValueError(f"unknown proof type {pt!r}")
            stc[pt] += 1; r7_types[pt] += 1
            scfgs += len(orb); snd += nd; sng += ng
            if mgd > smgd:
                smgd = mgd
            r7_orbs[co] = {
                "file": p.name,
                "tag": e["tag"],
                "idx": idx,
                "m": m,
                "K": K,
                "orbit_size": len(orb),
                "proof_type": pt,
                "is_empty_W": (pt == "empty_W"),
            }
            r7_entries_detail.append({
                "shard": p.name,
                "tag": e["tag"],
                "idx": idx,
                "m": m,
                "K": K,
                "orbit_size": len(orb),
                "r4_status": bench[co]["r4_status"],
                "proof_type": pt,
                "nodes": nd,
                "G_splits": ng,
                "max_g_depth": mgd,
                "n_words": n_words,
                "n_cuts": n_cuts,
                "n_prunes": n_prunes,
            })
        r7_tot_nodes += snd; r7_tot_ng += sng
        if smgd > r7_max_gd:
            r7_max_gd = smgd
        r7_shards[p.name] = {
            "orbits": len(d["entries"]),
            "o3z_configs": scfgs,
            "types": dict(sorted(stc.items())),
            "tree_nodes": snd,
            "G_splits": sng,
            "max_g_depth": smgd,
            "gz_bytes": sz_b,
            "gz_mib": round(sz_b / 1048576.0, 4),
        }
    chk(r7_tot_bytes <= MAX_TOTAL_BYTES, f"total R7 certs exceed 100 MiB: {r7_tot_bytes}")

    # 5. Pairwise disjointness & union assertions
    s4, s6, s7 = set(r4_orbs), set(r6_orbs), set(r7_orbs)
    chk(not (s4 & s6) and not (s4 & s7) and not (s6 & s7), "pairwise disjointness failed")
    union_s = s4 | s6 | s7
    uncov = sorted(set(bench) - union_s)
    chk(len(union_s) == len(s4) + len(s6) + len(s7), "union cardinality mismatch")
    chk(len(r7_orbs) == 22 and len(uncov) == 0,
        f"incomplete union: R4={len(s4)} + R6={len(s6)} + R7={len(s7)} = {len(union_s)}/80 (missing {len(uncov)})")

    # 6. Exact breakdown by family tag and by m
    by_tag = {}
    all_tags = sorted({b["tag"] for b in bench.values()})
    for tg in all_tags:
        cos = [co for co, b in bench.items() if b["tag"] == tg]
        by_tag[tg] = {
            "total_orbits": len(cos),
            "r4_orbits": sum(1 for co in cos if co in s4),
            "r6_orbits": sum(1 for co in cos if co in s6),
            "r7_orbits": sum(1 for co in cos if co in s7),
            "cum_orbits": sum(1 for co in cos if co in union_s),
            "total_o3z_configs": sum(bench[co]["orbit_size"] for co in cos),
            "r4_configs": sum(bench[co]["orbit_size"] for co in cos if co in s4),
            "r6_configs": sum(bench[co]["orbit_size"] for co in cos if co in s6),
            "r7_configs": sum(bench[co]["orbit_size"] for co in cos if co in s7),
        }

    by_m = {}
    for m_val in sorted({b["m"] for b in bench.values()}):
        cos = [co for co, b in bench.items() if b["m"] == m_val]
        by_m[str(m_val)] = {
            "K": 44 // m_val,
            "total_orbits": len(cos),
            "r4_orbits": sum(1 for co in cos if co in s4),
            "r6_orbits": sum(1 for co in cos if co in s6),
            "r7_orbits": sum(1 for co in cos if co in s7),
            "total_o3z_configs": sum(bench[co]["orbit_size"] for co in cos),
            "r4_configs": sum(bench[co]["orbit_size"] for co in cos if co in s4),
            "r6_configs": sum(bench[co]["orbit_size"] for co in cos if co in s6),
            "r7_configs": sum(bench[co]["orbit_size"] for co in cos if co in s7),
        }

    # 7. Exact downward-monotonicity coverage across all C(26, m) subsets of `real2`
    #    - empty_W: W(B)=empty => W(A)=empty for every subset A <= B (any size m_A <= m_B).
    #    - min>=5 (K=4): min(B)>=5 => min(A)>=5 for every A <= B with m_A in {9..m_B} (where T(m_A)=4).
    #    - min>=6 (K=5): min(B)>=6 => min(A)>=6 for every A <= B with m_A = 8 (where T(8)=5).
    emp_down = defaultdict(set)
    min5_down = defaultdict(set)
    min6_down = defaultdict(set)
    all_meta = {}
    all_meta.update(r4_orbs)
    all_meta.update(r6_orbs)
    all_meta.update(r7_orbs)
    for co, info in all_meta.items():
        m_b = info["m"]
        K_b = info["K"]
        is_emp = info["is_empty_W"]
        orb_cfgs = bench[co]["orb_configs"]
        for cfg in orb_cfgs:
            if is_emp:
                for ma in range(7, m_b + 1):
                    for sub in itertools.combinations(cfg, ma):
                        emp_down[ma].add(sub)
            if K_b >= 4:
                for ma in range(9, m_b + 1):
                    for sub in itertools.combinations(cfg, ma):
                        min5_down[ma].add(sub)
            if K_b >= 5:
                for ma in range(8, m_b + 1):
                    for sub in itertools.combinations(cfg, ma):
                        min6_down[ma].add(sub)

    down_summary = {}
    for ma in (7, 8, 9, 10, 11):
        tot_comb = math.comb(26, ma)
        emp_c = len(emp_down[ma])
        if ma == 7:
            live_c = 0
            all_excl = emp_c
            label = "empty_W_only"
        elif ma == 8:
            comb_set = emp_down[8] | min6_down[8]
            live_c = len(min6_down[8] - emp_down[8])
            all_excl = len(comb_set)
            label = "min_ge_6_or_empty_W"
        else:
            comb_set = emp_down[ma] | min5_down[ma]
            live_c = len(min5_down[ma] - emp_down[ma])
            all_excl = len(comb_set)
            label = "min_ge_5_or_empty_W"
        down_summary[str(ma)] = {
            "target_K": 44 // ma,
            "criterion": label,
            "total_C_26_m": tot_comb,
            "empty_W_configs": emp_c,
            "live_only_configs": live_c,
            "total_excluded_configs": all_excl,
            "pct_of_C_26_m": round(100.0 * all_excl / tot_comb, 4),
        }

    # Also check which of the 12 m=8..10 indexed orbits are implied by downward monotonicity from the 68 m=11 certs
    m11_sub_min5 = defaultdict(set)
    m11_sub_emp = defaultdict(set)
    for co, info in all_meta.items():
        if info["m"] != 11:
            continue
        for cfg in bench[co]["orb_configs"]:
            for ma in (8, 9, 10):
                for sub in itertools.combinations(cfg, ma):
                    if info["is_empty_W"]:
                        m11_sub_emp[ma].add(sub)
                    if ma >= 9 and info["K"] >= 4:
                        m11_sub_min5[ma].add(sub)
    m8to10_from_m11 = []
    for co, b in sorted(bench.items(), key=lambda kv: (kv[1]["m"], kv[1]["tag"], kv[1]["idx"])):
        mv = b["m"]
        if mv >= 11:
            continue
        rep = tuple(b["idx"])
        src_round = "R4" if co in s4 else ("R6" if co in s6 else "R7")
        cov_emp = rep in m11_sub_emp[mv]
        cov_m5 = (mv >= 9) and (rep in m11_sub_min5[mv])
        m8to10_from_m11.append({
            "tag": b["tag"],
            "m": mv,
            "K": b["K"],
            "orbit_size": b["orbit_size"],
            "direct_round": src_round,
            "idx": b["idx"],
            "implied_by_m11_empty_W": cov_emp,
            "implied_by_m11_min_ge_5": cov_m5,
            "implied_by_m11_at_target_K": cov_emp or cov_m5,
        })

    r4_cfgs = sum(v["orbit_size"] for v in r4_orbs.values())
    r6_cfgs = sum(v["orbit_size"] for v in r6_orbs.values())
    r7_cfgs = sum(v["orbit_size"] for v in r7_orbs.values())
    tot_cfgs = sum(v["orbit_size"] for v in bench.values())
    chk(r4_cfgs + r6_cfgs + r7_cfgs == tot_cfgs, "config sum mismatch")

    summary = {
        "benchmark": "real2_orbits.jsonl ({0, +-1, +-2}^3 \\ {0}: 49 rays, 26 bases, projective O(3,Z) order 24)",
        "benchmark_total_orbits": len(bench),
        "benchmark_total_o3z_configs": tot_cfgs,
        "pairwise_disjoint": True,
        "r4_direct_orbits": len(r4_orbs),
        "r4_direct_o3z_configs": r4_cfgs,
        "r4_non_indexed_separate_certs": r4_non_indexed,
        "r6_direct_orbits": len(r6_orbs),
        "r6_direct_o3z_configs": r6_cfgs,
        "r6_types": dict(sorted(r6_types.items())),
        "r6_shards": r6_shards,
        "r7_direct_orbits": len(r7_orbs),
        "r7_direct_o3z_configs": r7_cfgs,
        "r7_types": dict(sorted(r7_types.items())),
        "r7_total_tree_nodes": r7_tot_nodes,
        "r7_total_G_splits": r7_tot_ng,
        "r7_max_g_depth": r7_max_gd,
        "r7_total_gz_bytes": r7_tot_bytes,
        "r7_total_gz_mib": round(r7_tot_bytes / 1048576.0, 4),
        "r7_shards": r7_shards,
        "cum_direct_orbits": len(union_s),
        "cum_direct_o3z_configs": r4_cfgs + r6_cfgs + r7_cfgs,
        "cum_pct_orbits": round(100.0 * len(union_s) / len(bench), 4),
        "cum_pct_configs": round(100.0 * (r4_cfgs + r6_cfgs + r7_cfgs) / tot_cfgs, 4),
        "uncovered_orbits": len(uncov),
        "by_m": by_m,
        "by_tag": by_tag,
        "downward_monotonicity_in_full_real2": down_summary,
        "m8to10_benchmark_orbits_vs_m11_downward": m8to10_from_m11,
        "r7_entries": sorted(r7_entries_detail, key=lambda x: (x["m"], x["tag"], x["idx"])),
    }

    out_path = r7_dir / "results" / "reconciliation_real2_r7.json"
    out_text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if write_flag:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(out_text, encoding="utf-8")
        print(f"[WROTE] {out_path.name}")
    else:
        chk(out_path.is_file(), f"missing {out_path}; run with --write first")
        existing = strict_loads(out_path.read_text(encoding="utf-8"))
        chk(existing == summary, "reconciliation_real2_r7.json does not match live recomputation!")

    print(f"[RECONCILE PASS] real2 indexed O(3,Z) orbits: R4={len(r4_orbs)} ({r4_cfgs} cfgs) + "
          f"R6={len(r6_orbs)} ({r6_cfgs} cfgs) + R7={len(r7_orbs)} ({r7_cfgs} cfgs) = "
          f"{len(union_s)}/{len(bench)} ({tot_cfgs} cfgs, 100.0% EXACT, strictly disjoint) "
          f"| R7 gz={r7_tot_bytes:,} B ({r7_tot_bytes / 1048576.0:.2f} MiB) ({time.time() - t0:.2f}s)")
    for ma in ("7", "8", "9", "10", "11"):
        ds = down_summary[ma]
        print(f"  downward m={ma:>2s} ({ds['criterion']}): empty_W={ds['empty_W_configs']:,} "
              f"+ live={ds['live_only_configs']:,} = {ds['total_excluded_configs']:,}/{ds['total_C_26_m']:,} "
              f"({ds['pct_of_C_26_m']}%)")


if __name__ == "__main__":
    main()
