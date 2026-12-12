#!/usr/bin/env python3
"""Resumable parallel exact all-state Z[sqrt(-3)] certifier for ALL remaining
449 E57 m=8 orbits (K=5, min >= 6), strictly disjoint from Round 5's 640 orbits.

Shards compressed output bundles under round6/lib8to11/certs/e57_m8_r6_sXX.json.gz
with each shard strictly <= 9.0 MiB compressed (under the 10 MiB shard budget).
"""
import argparse
import glob
import gzip
import json
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R6 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R6))
R5 = os.path.join(ROOT, "round5", "lib8to11")
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R6, R5, R4):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import certify_engine_r6 as R6E  # noqa: E402

_G57 = None
def _init_w():
    global _G57
    _G57 = R6E.C.GlobalE57()


def _worker(args):
    idx, sz, nw, w_class, r4_st, ew, ghv, w_bud, t_bud, ncap, max_gd, max_gl, use_vor, pref_ref, seed_off = args
    sgr = [_G57.bases[b] for b in idx]
    gh = R6E.E.hmat9(np.array(ghv)) if ghv is not None else None
    cobj, info = R6E.certify_orbit_r6(
        _G57, sgr, K=5, max_exact=6561, n_pool=1600, extra_words=ew,
        w_budget=w_bud, total_budget=t_bud, local_node_cap=ncap,
        max_g_depth=max_gd, max_g_leaves=max_gl, use_voronoi=use_vor,
        prefer_refute=pref_ref, seed=sum(idx) * 23 + seed_off, ref_G_hint=gh,
    )
    info["idx"] = idx; info["orbit_size"] = sz; info["nw"] = nw
    info["w_class"] = w_class; info["r4_status"] = r4_st
    ent = {"idx": idx, "orbit_size": sz, "proof": cobj} if cobj is not None else None
    return info, ent


def load_r5_m8_set():
    s = set()
    for fn in ("e57_m8_emptyW.json.gz", "e57_m8_live_exact.json.gz"):
        d = json.loads(gzip.open(os.path.join(R5, "certs", fn), "rt", encoding="utf-8").read())
        for e in d["entries"]:
            s.add(tuple(e["idx"]))
    return s


def load_r6_m8_entries():
    entries = {}
    for p in sorted(glob.glob(os.path.join(R6, "certs", "e57_m8_r6_s*.json.gz"))):
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        for e in d["entries"]:
            entries[tuple(e["idx"])] = e
    return entries


def save_sharded_bundles(entries_dict, prefix, m, K, tier, max_shard_bytes=8_800_000, level=9):
    """Write sorted entries into <= max_shard_bytes .json.gz shards atomically,
    removing any obsolete trailing shard files."""
    cert_dir = os.path.join(R6, "certs")
    ordered = [entries_dict[k] for k in sorted(entries_dict)]
    if not ordered:
        return []
    # Estimate shard boundaries by raw JSON length (gzip ~0.18-0.25x raw) then double-check actual gz size!
    raw_cap = int(max_shard_bytes * 3.4)
    shards = []
    cur = []; cur_sz = 0
    for e in ordered:
        es = len(json.dumps(e, separators=(",", ":")))
        if cur and cur_sz + es > raw_cap:
            shards.append(cur); cur = [e]; cur_sz = es
        else:
            cur.append(e); cur_sz += es
    if cur:
        shards.append(cur)

    # Split any shard whose actual gzipped size exceeds max_shard_bytes
    final_shards = []
    for sh in shards:
        buf = gzip.compress(
            json.dumps({"kind": "e57_all_state_bundle_zsqrt3", "m": m, "K": K,
                        "tier": tier, "entries": sh}, separators=(",", ":")).encode("utf-8"),
            compresslevel=level,
        )
        if len(buf) <= max_shard_bytes or len(sh) == 1:
            final_shards.append((sh, buf))
        else:
            mid = len(sh) // 2
            for part in (sh[:mid], sh[mid:]):
                pb = gzip.compress(
                    json.dumps({"kind": "e57_all_state_bundle_zsqrt3", "m": m, "K": K,
                                "tier": tier, "entries": part}, separators=(",", ":")).encode("utf-8"),
                    compresslevel=level,
                )
                final_shards.append((part, pb))

    written = []
    for si, (sh, buf) in enumerate(final_shards, 1):
        out_p = os.path.join(cert_dir, f"{prefix}_s{si:02d}.json.gz")
        tmp_p = out_p + ".tmp"
        with open(tmp_p, "wb") as f:
            f.write(buf)
        os.replace(tmp_p, out_p)
        written.append((os.path.basename(out_p), len(sh), len(buf)))
    # Remove any extra older shards beyond len(final_shards)
    for old_p in sorted(glob.glob(os.path.join(cert_dir, f"{prefix}_s*.json.gz"))):
        base = os.path.basename(old_p)
        if base not in {w[0] for w in written}:
            os.remove(old_p)
    return written


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--w-budget", type=float, default=8.0)
    ap.add_argument("--t-budget", type=float, default=32.0)
    ap.add_argument("--node-cap", type=int, default=2800)
    ap.add_argument("--max-gd", type=int, default=5)
    ap.add_argument("--max-gl", type=int, default=28)
    ap.add_argument("--no-voronoi", action="store_true")
    ap.add_argument("--prefer-refute", action="store_true")
    ap.add_argument("--seed-off", type=int, default=17)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--save-every", type=int, default=24)
    ap.add_argument("--pass-tag", type=str, default="p1")
    ap.add_argument("--filter", choices=("all", "le2187", "noni3", "clique", "ge3645"), default="all")
    ap.add_argument("--test10", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6 required!"

    r5_set = load_r5_m8_set()
    entries = load_r6_m8_entries()
    assert len(r5_set) == 640, f"expected 640 R5 m=8 certs, got {len(r5_set)}"

    t1 = [json.loads(l) for l in open(os.path.join(R5, "results", "e57_m8_tier1_class.jsonl"))]
    r4 = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R4, "results", "e57_m8_final.jsonl")))}
    lone = json.load(open(os.path.join(R5, "results", "e57_m8_lone_nonI3.json")))

    test10_set = {
        (1, 2, 3, 5, 6, 7, 10, 13),
        (0, 1, 2, 7, 10, 11, 12, 16),
        (0, 1, 2, 10, 11, 12, 13, 14),
        (1, 2, 3, 10, 11, 14, 16, 19),
        (1, 2, 10, 11, 12, 13, 14, 16),
        (1, 2, 4, 5, 10, 11, 12, 13),
        (1, 2, 3, 4, 7, 10, 11, 12),
        (0, 1, 2, 11, 12, 13, 14, 16),
        (0, 1, 4, 10, 11, 12, 13, 14),
        (10, 11, 12, 13, 14, 15, 16, 17),
    }

    todo = []
    for r in t1:
        k = tuple(r["idx"])
        if k in r5_set or k in entries:
            continue
        if args.test10 and k not in test10_set:
            continue
        r4r = r4[k]
        if args.filter == "le2187" and r["nw"] > 2187:
            continue
        if args.filter == "noni3" and r["w_class"] != "W_nonempty_missing_I3":
            continue
        if args.filter == "clique" and r4r["status"] != "excluded_clique":
            continue
        if args.filter == "ge3645" and r["nw"] < 3645:
            continue
        ew = ()
        if r4r["status"] == "excluded_clique" and r4r.get("clique_words"):
            ew = r4r["clique_words"]
        elif r["idx"] == lone["idx"] and lone.get("clique_words"):
            ew = lone["clique_words"]
        elif (r.get("witness_probe_K5") or {}).get("clique_words"):
            ew = r["witness_probe_K5"]["clique_words"]
        # Sort smallest nw first, then high symmetry (small orbit_size), then has0!
        prio = (r["nw"], 0 if 0 in k else 1, 0 if ew else 1, r["orbit_size"], k)
        todo.append((prio, (r["idx"], r["orbit_size"], r["nw"], r["w_class"], r4r["status"],
                            ew, r.get("witness_G_hvec9"), args.w_budget, args.t_budget,
                            args.node_cap, args.max_gd, args.max_gl, (not args.no_voronoi),
                            args.prefer_refute, args.seed_off)))
    todo.sort(key=lambda x: x[0])
    if args.limit > 0:
        todo = todo[:args.limit]
    task_args = [x[1] for x in todo]

    print(f"=== E57 m=8 R6 [{args.pass_tag}]: {len(task_args)} tasks "
          f"(R5={len(r5_set)}, R6_already={len(entries)}, rem_total={1089-len(r5_set)-len(entries)}) "
          f"procs={args.procs} w={args.w_budget}s t={args.t_budget}s ncap={args.node_cap} gd={args.max_gd} ===",
          flush=True)
    if not task_args:
        return

    t0 = time.time()
    hc = Counter(); cc = Counter(); infos = []; alarms = []
    tot_nodes = 0; tot_nG = 0
    with Pool(args.procs, initializer=_init_w) as pool:
        for i, (info, ent) in enumerate(pool.imap_unordered(_worker, task_args), 1):
            infos.append(info)
            hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
            if info.get("alarm_G"):
                alarms.append({"idx": info["idx"], "alarm_G": info["alarm_G"]})
                print(f"  !!! ALARM potential <45 at {info['idx']}: {info['alarm_G']}", flush=True)
            if ent is not None:
                entries[tuple(ent["idx"])] = ent
                tot_nodes += info.get("nodes", 0); tot_nG += info.get("nG", 0)
            if args.test10:
                print(f"  [{i}/{len(task_args)}] {info['idx']} nw={info['nw']} -> {info['tier']} "
                      f"nodes={info.get('nodes',0)} nG={info.get('nG',0)} sec={info['sec']} "
                      f"(gd={info.get('max_gd',0)} sp={info.get('span','-')})", flush=True)
            elif i % 15 == 0 or i == len(task_args):
                print(f"  [m8_{args.pass_tag}] {i}/{len(task_args)} ({time.time()-t0:.1f}s) "
                      f"{dict(hc)} cfgs={dict(cc)} R6_tot={len(entries)}/449 "
                      f"(nodes={tot_nodes}, nG={tot_nG})", flush=True)
            if (not args.test10) and i % args.save_every == 0 and entries:
                sh = save_sharded_bundles(entries, "e57_m8_r6", 8, 5, "r6_live_gsplit", level=6)
                tot_b = sum(x[2] for x in sh)
                print(f"    ckpt: {len(entries)}/449 R6 certs ({len(sh)} shards, {tot_b:,} B gz)", flush=True)

    sh = save_sharded_bundles(entries, "e57_m8_r6", 8, 5, "r6_live_gsplit", level=9)
    tot_b = sum(x[2] for x in sh)
    log_p = os.path.join(R6, "results", f"e57_m8_r6_{args.pass_tag}.jsonl")
    with open(log_p, "w", encoding="utf-8") as f:
        for info in sorted(infos, key=lambda x: x["idx"]):
            f.write(json.dumps(info) + "\n")
    if alarms:
        with open(os.path.join(R6, "results", f"e57_m8_r6_alarms_{args.pass_tag}.json"), "w") as f:
            json.dump(alarms, f, indent=2)
    tot_cfgs = sum(e["orbit_size"] for e in entries.values())
    print(f"DONE m8_{args.pass_tag} in {time.time()-t0:.1f}s: R6={len(entries)}/449 ({tot_cfgs} cfgs), "
          f"TOTAL={len(r5_set)+len(entries)}/1089 ({189804+tot_cfgs}/319770 = {100*(189804+tot_cfgs)/319770:.2f}%), "
          f"shards={sh} ({tot_b:,} B gz), alarms={len(alarms)}", flush=True)


if __name__ == "__main__":
    main()
