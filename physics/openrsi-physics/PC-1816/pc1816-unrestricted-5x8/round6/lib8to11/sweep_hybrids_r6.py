#!/usr/bin/env python3
"""Resumable exact all-state Z[sqrt(-3)] certifier for ALL 147 remaining
numerical E57 + Titov-12 hybrid orbits from Round 5 (m = 7..11, K = T(m) = floor(44/m)),
strictly disjoint from Round 5's 132 direct exact hybrid orbits!

Outputs sharded bundles `certs/hybrid_e57_titov_r6_sXX.json.gz` (<= 8.8 MiB each).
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
    tag, bt, tt, sz, K, st_r5, ew, w_bud, t_bud, ncap, max_gd, max_gl, n_pool, use_vor, pref_ref, seed_off = args
    hm = len(bt) + len(tt)
    assert K == 44 // hm, f"K={K} != T({hm})"
    sgr = [_G57.bases[b] for b in bt] + [_G57.titov_povms[t] for t in tt]
    cobj, info = R6E.certify_orbit_r6(
        _G57, sgr, K=K, max_exact=12000, n_pool=n_pool, extra_words=ew,
        w_budget=w_bud, total_budget=t_bud, local_node_cap=ncap,
        max_g_depth=max_gd, max_g_leaves=max_gl, use_voronoi=use_vor,
        prefer_refute=pref_ref,
        seed=sum(bt) * 19 + sum(tt) * 37 + K * 11 + seed_off,
    )
    info["tag"] = tag; info["bases"] = bt; info["titov"] = tt
    info["orbit_size"] = sz; info["m"] = hm; info["K"] = K; info["r5_status"] = st_r5
    ent = ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj}
           if cobj is not None else None)
    return info, ent


def load_r5_hybrid_set():
    p = os.path.join(R5, "certs", "hybrid_e57_titov_exact.json.gz")
    d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
    return {(tuple(e["bases"]), tuple(e["titov"])) for e in d["entries"]}


def load_r6_hybrid_entries():
    out = {}
    for p in sorted(glob.glob(os.path.join(R6, "certs", "hybrid_e57_titov_r6_s*.json.gz"))):
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        for e in d["entries"]:
            out[(tuple(e["bases"]), tuple(e["titov"]))] = e
    return out


def save_hybrid_shards(entries_dict, max_shard_bytes=8_800_000, level=9):
    cert_dir = os.path.join(R6, "certs")
    ordered = sorted(entries_dict.values(), key=lambda e: (e["tag"], e["bases"], e["titov"]))
    if not ordered:
        return []
    raw_cap = int(max_shard_bytes * 3.4)
    shards = []; cur = []; csz = 0
    for e in ordered:
        es = len(json.dumps(e, separators=(",", ":")))
        if cur and csz + es > raw_cap:
            shards.append(cur); cur = [e]; csz = es
        else:
            cur.append(e); csz += es
    if cur:
        shards.append(cur)
    final = []
    for sh in shards:
        buf = gzip.compress(
            json.dumps({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": sh}, separators=(",", ":")).encode("utf-8"),
            compresslevel=level,
        )
        if len(buf) <= max_shard_bytes or len(sh) == 1:
            final.append((sh, buf))
        else:
            mid = len(sh) // 2
            for part in (sh[:mid], sh[mid:]):
                pb = gzip.compress(
                    json.dumps({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": part}, separators=(",", ":")).encode("utf-8"),
                    compresslevel=level,
                )
                final.append((part, pb))
    written = []
    for si, (sh, buf) in enumerate(final, 1):
        out_p = os.path.join(cert_dir, f"hybrid_e57_titov_r6_s{si:02d}.json.gz")
        tmp_p = out_p + ".tmp"
        with open(tmp_p, "wb") as f:
            f.write(buf)
        os.replace(tmp_p, out_p)
        written.append((os.path.basename(out_p), len(sh), len(buf)))
    for old_p in sorted(glob.glob(os.path.join(cert_dir, "hybrid_e57_titov_r6_s*.json.gz"))):
        if os.path.basename(old_p) not in {w[0] for w in written}:
            os.remove(old_p)
    return written


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--w-budget", type=float, default=6.0)
    ap.add_argument("--t-budget", type=float, default=32.0)
    ap.add_argument("--node-cap", type=int, default=8000)
    ap.add_argument("--max-gd", type=int, default=0)
    ap.add_argument("--max-gl", type=int, default=20)
    ap.add_argument("--n-pool", type=int, default=1600)
    ap.add_argument("--no-voronoi", action="store_true")
    ap.add_argument("--prefer-refute", action="store_true")
    ap.add_argument("--seed-off", type=int, default=5)
    ap.add_argument("--save-every", type=int, default=24)
    ap.add_argument("--pass-tag", type=str, default="p1")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6 required!"

    r5_s = load_r5_hybrid_set()
    entries = load_r6_hybrid_entries()
    rows = [json.loads(l) for l in open(os.path.join(R5, "results", "hybrid_e57_titov.jsonl"))]
    assert len(r5_s) == 132 and len(rows) == 279

    todo = []
    for r in rows:
        k = (tuple(r["bases"]), tuple(r["titov"]))
        if k in r5_s or k in entries:
            continue
        st = r["status"]
        grp = 0 if st == "dead_at_I" else (1 if st == "excluded_clique" else 2)
        ew = r.get("clique_words") or r.get("S_words") or ()
        prio = (grp, r["m"], r["orbit_size"], r["tag"], k)
        todo.append((prio, (r["tag"], r["bases"], r["titov"], r["orbit_size"], r["target"],
                            st, ew, args.w_budget, args.t_budget, args.node_cap,
                            args.max_gd, args.max_gl, args.n_pool,
                            (not args.no_voronoi), args.prefer_refute, args.seed_off)))
    todo.sort(key=lambda x: x[0])
    task_args = [x[1] for x in todo]
    print(f"=== Hybrid E57+Titov R6 [{args.pass_tag}]: {len(task_args)} tasks "
          f"(R5={len(r5_s)}, R6_already={len(entries)}, procs={args.procs}) ===", flush=True)
    if not task_args:
        return

    t0 = time.time()
    hc = Counter(); cc = Counter(); thit = Counter(); infos = []; alarms = []
    tot_nodes = 0; tot_nG = 0
    with Pool(args.procs, initializer=_init_w) as pool:
        for i, (info, ent) in enumerate(pool.imap_unordered(_worker, task_args), 1):
            infos.append(info)
            hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
            thit[(info["tag"], info["tier"])] += 1
            if info.get("alarm_G"):
                alarms.append({"tag": info["tag"], "bases": info["bases"], "titov": info["titov"], "alarm_G": info["alarm_G"]})
                print(f"  !!! ALARM potential <45 hybrid {info['tag']} {info['bases']}+{info['titov']}", flush=True)
            if ent is not None:
                entries[(tuple(ent["bases"]), tuple(ent["titov"]))] = ent
                tot_nodes += info.get("nodes", 0); tot_nG += info.get("nG", 0)
            if i % 15 == 0 or i == len(task_args):
                print(f"  [hyb_{args.pass_tag}] {i}/{len(task_args)} ({time.time()-t0:.1f}s) "
                      f"{dict(hc)} cfgs={dict(cc)} R6_tot={len(entries)}/147 (nodes={tot_nodes}, nG={tot_nG})", flush=True)
            if i % args.save_every == 0 and entries:
                sh = save_hybrid_shards(entries, level=6)
                print(f"    ckpt hyb: {len(entries)}/147 ({sum(x[2] for x in sh):,} B gz)", flush=True)

    sh = save_hybrid_shards(entries, level=9)
    tb = sum(x[2] for x in sh)
    with open(os.path.join(R6, "results", f"hybrid_e57_titov_r6_{args.pass_tag}.jsonl"), "w", encoding="utf-8") as f:
        for info in sorted(infos, key=lambda x: (x["tag"], x["bases"], x["titov"])):
            f.write(json.dumps(info) + "\n")
    if alarms:
        with open(os.path.join(R6, "results", f"hybrid_r6_alarms_{args.pass_tag}.json"), "w") as f:
            json.dump(alarms, f, indent=2)
    print(f"DONE hyb_{args.pass_tag} in {time.time()-t0:.1f}s: R6={len(entries)}/147 "
          f"(TOTAL={len(r5_s)+len(entries)}/279), shards={sh} ({tb:,} B gz)", flush=True)
    for k, v in sorted(thit.items()):
        print(f"  {k}: {v}", flush=True)


if __name__ == "__main__":
    main()
