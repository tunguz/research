#!/usr/bin/env python3
"""Prioritized E57 m=8 live exact Z[sqrt(-3)] certifier with CEGAR pair-cut clique upgrade!
Merges atomically into certs/e57_m8_live_exact.json.gz (resuming from existing 57+ entries).
"""
import argparse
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

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402


_G57 = None
def _init():
    global _G57
    _G57 = C.GlobalE57()


def try_cegar_clique(G57, sgr, K, clique_words, use_voronoi=True, w_budget=3.0, max_exact=6561, n_pool=1600, seed=0):
    """Try upgrading a known (K+1)-clique to an ALL-STATE exact Z[sqrt(-3)] clique
    via targeted CEGAR separation of feasible pair states G_pair against W!"""
    t0 = time.time()
    MC, used, loc_lines, extra_wis = W.build_setting_mc(
        G57, sgr, n_pool=n_pool, max_exact=max_exact, seed=seed, extra_words=clique_words
    )
    if len(extra_wis) != K + 1:
        return None, None, None, None, None
    cw, cuts, active, ref_G, max_span = T23.build_tight_W_cuts_shared(
        G57, sgr, MC, w_budget=w_budget, max_cuts=44, max_active=180
    )
    if cw is not None:
        return cw, {"tier": "empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time()-t0, 3)}, None, None, None
    stab_sz = 1; raw_scuts = []
    if use_voronoi:
        stab_sz, raw_scuts = T23.compute_stabilizer_voronoi(G57, sgr, T23.DEFAULT_VORONOI_F, max_sym=20)
    sym_for_cert = [(s[0], s[2]) for s in raw_scuts]
    cert = C.AllStateE57Certifier(G57, used, loc_lines, cuts=cuts, sym_cuts=sym_for_cert)
    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    cl = list(extra_wis)
    ckeys = {tuple(c[1]) for c in cert.cuts}

    for sr in range(10):
        bad = []
        for i in range(K + 1):
            for j in range(i + 1, K + 1):
                f, Gp, _ = cert.solve_tuple((eligs[cl[i]] & eligs[cl[j]],), need_cert=False)
                if f:
                    bad.append((i, j, Gp))
        if not bad:
            # Round all pairs!
            pair_pids = []
            all_r = True
            for i in range(K + 1):
                for j in range(i + 1, K + 1):
                    f, _, pid = cert.solve_tuple((eligs[cl[i]] & eligs[cl[j]],), need_cert=True)
                    if f or pid is None:
                        all_r = False; break
                    pair_pids.append((i, j, pid))
                if not all_r:
                    break
            if all_r:
                n_reg = len(cert.cuts)
                used_c = set()
                for _, _, pid in pair_pids:
                    for ci, _ in cert.prunes[pid]["cuts"]:
                        used_c.add(ci)
                reg_ord = sorted(ci for ci in used_c if ci < n_reg)
                sym_ord = sorted(ci - n_reg for ci in used_c if ci >= n_reg)
                cmap = {old: new for new, old in enumerate(reg_ord)}
                out_cuts = [cert.cuts[ci] for ci in reg_ord]
                out_scuts = []
                for si in sym_ord:
                    cmap[n_reg + si] = len(out_cuts) + len(out_scuts)
                    out_scuts.append(raw_scuts[si])
                out_pairs = [[i, j, cert.prunes[pid]["Hs"][0],
                              [[cmap[ci], cc] for ci, cc in cert.prunes[pid]["cuts"]]]
                             for i, j, pid in pair_pids]
                cobj = {"type": "clique", "K": K,
                        "words": [list(MC.rep_word(w)) for w in cl],
                        "cuts": out_cuts, "pairs": out_pairs}
                if out_scuts:
                    cobj["voronoi_F"] = list(T23.DEFAULT_VORONOI_F)
                    cobj["sym_cuts"] = out_scuts
                return cobj, {"tier": "clique", "cegar_rnd": sr, "n_cuts": len(out_cuts),
                              "n_sym": len(out_scuts), "stab": stab_sz, "sec": round(time.time()-t0, 3)}, None, None, None
            break
        added = 0
        for bi, (_, _, Gp) in enumerate(bad[:5]):
            if Gp is None:
                continue
            for _, ww, hh in W.separate_G_exact(G57, MC, sgr, Gp, max_add=2, start_wi=(sr * 373 + bi * 97) % MC.nw):
                kk = tuple(hh)
                if kk not in ckeys and len(cert.cuts) < 110:
                    ckeys.add(kk); cert.add_cut(ww, hh); added += 1
        if added == 0:
            # Also check if cuts already certify W=empty!
            pairs = C.combine_cuts_to_pd([c[1] for c in cert.cuts])
            if pairs is not None:
                cobj = {"type": "empty_W", "cuts": [[cert.cuts[j][0], [cj * x for x in cert.cuts[j][1]]] for j, cj in pairs]}
                return cobj, {"tier": "empty_W", "n_cuts": len(pairs), "sec": round(time.time()-t0, 3)}, None, None, None
            break
    return None, {"bad_pairs": len(bad), "n_cuts": len(cert.cuts)}, MC, cert, len(bad)


def _worker(args):
    idx, sz, w_class, prio_tag, extra_w, g_hint, w_bud, t_bud, ncap, clique_only = args
    sgr = [_G57.bases[b] for b in idx]
    t0 = time.time()
    if len(extra_w) == 6:
        cobj, info, _, _, nbad = try_cegar_clique(
            _G57, sgr, K=5, clique_words=extra_w, use_voronoi=True,
            w_budget=max(2.5, w_bud * 0.6), max_exact=6561, seed=sum(idx)*19 + 7,
        )
        if cobj is not None:
            info["idx"] = idx; info["orbit_size"] = sz; info["w_class"] = w_class; info["ptag"] = prio_tag
            return info, {"idx": idx, "orbit_size": sz, "proof": cobj}
        if clique_only:
            out_i = {"idx": idx, "orbit_size": sz, "w_class": w_class, "ptag": prio_tag,
                     "tier": "unresolved", "bad_pairs": nbad, "sec": round(time.time()-t0, 3)}
            return out_i, None
    gh = E.hmat9(np.array(g_hint)) if g_hint is not None else None
    cobj, info = T23.certify_orbit_v2(
        _G57, sgr, K=5, max_exact=6561, n_pool=1200, extra_words=extra_w,
        w_budget=w_bud, tree_budget=t_bud, node_cap=ncap,
        use_voronoi=True, seed=sum(idx)*29 + 11, ref_G_hint=gh,
    )
    info["idx"] = idx; info["orbit_size"] = sz; info["w_class"] = w_class; info["ptag"] = prio_tag
    return info, ({"idx": idx, "orbit_size": sz, "proof": cobj} if cobj is not None else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=3)
    ap.add_argument("--w-budget", type=float, default=6.0)
    ap.add_argument("--t-budget", type=float, default=12.0)
    ap.add_argument("--node-cap", type=int, default=2200)
    ap.add_argument("--max-gz-mb", type=float, default=10.0)
    ap.add_argument("--groups", type=str, default="cl_r4,cl_noni3,has0")
    ap.add_argument("--clique-only", action="store_true")
    args = ap.parse_args()

    want_g = set(args.groups.split(","))
    out_gz = os.path.join(R5, "certs", "e57_m8_live_exact.json.gz")
    entries = {}
    if os.path.exists(out_gz):
        prev = json.loads(gzip.open(out_gz, "rt").read())
        for e in prev["entries"]:
            entries[tuple(e["idx"])] = e

    t1 = [json.loads(l) for l in open(os.path.join(R5, "results", "e57_m8_tier1_class.jsonl"))]
    r4 = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R4, "results", "e57_m8_final.jsonl")))}
    lone = json.load(open(os.path.join(R5, "results", "e57_m8_lone_nonI3.json")))

    tasks = []
    for r in t1:
        if r["w_class"] == "exact_empty_W":
            continue
        k = tuple(r["idx"])
        if k in entries:
            continue
        r4r = r4[k]
        if r4r["status"] == "excluded_clique":
            ptag = "cl_r4"
            ew = r4r.get("clique_words", ())
            # Put special sz=3 orbit [11,12,14,15,16,17,19,20] very first!
            key_ord = (0, r["orbit_size"], r["nw"], k)
        elif r["w_class"] == "W_nonempty_missing_I3" and (
            r.get("witness_probe_K5", {}).get("status") == "excluded_clique" or r["idx"] == lone["idx"]
        ):
            ptag = "cl_noni3"
            ew = lone.get("clique_words", ()) if r["idx"] == lone["idx"] else r["witness_probe_K5"].get("clique_words", ())
            key_ord = (1, r["nw"], r["orbit_size"], k)
        elif 0 in r["idx"]:
            ptag = "has0"
            ew = ()
            key_ord = (2, r["nw"], r["orbit_size"], k)
        elif r["w_class"] == "W_nonempty_missing_I3":
            ptag = "noni3_5p"
            ew = ()
            key_ord = (3, r["nw"], r["orbit_size"], k)
        else:
            ptag = "no0_lb"
            ew = ()
            key_ord = (4, -r4r.get("best_lb", 0.0), r["nw"], k)
        if ptag not in want_g:
            continue
        tasks.append((key_ord, (r["idx"], r["orbit_size"], r["w_class"], ptag, ew,
                                r.get("witness_G_hvec9"), args.w_budget, args.t_budget,
                                args.node_cap, args.clique_only)))

    tasks.sort(key=lambda x: x[0])
    task_args = [x[1] for x in tasks]
    print(f"m8_priority: starting {len(task_args)} tasks (already={len(entries)}, groups={sorted(want_g)}, procs={args.procs})", flush=True)
    print("  by group:", dict(Counter(a[3] for a in task_args)), flush=True)

    t0 = time.time()
    hc = Counter(); cc = Counter(); g_hit = Counter()
    infos = []

    def save_atomic(level=6):
        tmp = out_gz + ".tmp"
        out_list = [entries[k] for k in sorted(entries)]
        with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=level) as f:
            json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": 8, "K": 5,
                       "tier": "live_clique_tree", "entries": out_list}, f, separators=(",", ":"))
        os.replace(tmp, out_gz)
        return os.path.getsize(out_gz)

    with Pool(args.procs, initializer=_init) as pool:
        for i, (info, ent) in enumerate(pool.imap_unordered(_worker, task_args), 1):
            infos.append(info)
            hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
            g_hit[(info["ptag"], info["tier"])] += 1
            if ent is not None:
                entries[tuple(ent["idx"])] = ent
            if i % 20 == 0 or i == len(task_args):
                print(f"  [m8_prio] {i}/{len(task_args)} ({time.time()-t0:.1f}s) {dict(hc)} cfgs={dict(cc)} tot_saved={len(entries)}", flush=True)
            if i % 40 == 0:
                szb = save_atomic(6)
                print(f"    checkpoint: {len(entries)} certs ({szb:,} B gz)", flush=True)
                if szb > args.max_gz_mb * 1024 * 1024:
                    print(f"    hit max_gz_mb={args.max_gz_mb}, stopping cleanly!", flush=True)
                    pool.terminate()
                    break

    szb = save_atomic(9)
    log_p = os.path.join(R5, "results", "e57_m8_priority_log.jsonl")
    with open(log_p, "w") as f:
        for info in sorted(infos, key=lambda x: x["idx"]):
            f.write(json.dumps(info) + "\n")
    tot_cfgs = sum(e["orbit_size"] for e in entries.values())
    print(f"DONE m8_priority in {time.time()-t0:.1f}s: total={len(entries)} live m=8 exact certs ({tot_cfgs} cfgs, {szb:,} B gz)", flush=True)
    for k, v in sorted(g_hit.items()):
        print(f"  {k}: {v}", flush=True)


if __name__ == "__main__":
    main()
