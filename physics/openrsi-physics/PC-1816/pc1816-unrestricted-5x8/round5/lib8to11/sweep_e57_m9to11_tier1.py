#!/usr/bin/env python3
"""Fast top-down Tier 1 exact Z[sqrt(-3)] W = empty sweep across ALL unrelated
E57 orbits at m = 11 (2,168), m = 10 (2,012), and m = 9 (1,598)!

Note monotonicity direction for W = empty:
  A subseteq B  =>  W(A) subseteq W(B)  =>  (W(B) = empty => W(A) = empty)!
So we sweep m = 11 FIRST, mark every m = 10 orbit embedded in a certified m = 11
empty_W orbit as already certified by exact monotonicity, then sweep remaining
m = 10 orbits, propagate downward to m = 9, and sweep remaining m = 9 orbits!

CRITICAL: A Farkas W = empty certificate uses only ~6-20 valid m-words and holds
over ALL complex pure/mixed states (incl. rank-deficient marginals) and ALL finite
opposing POVMs of ANY size K, whether found from a complete minimal-rayset list or
a subset pool!

Also collects EVERY genuine `I/3 not in W, W != empty` orbit found across m=11
(incl. all 46 Round-4 dead_at_I orbits), verifying witness G and probing K=4!
"""
import argparse
import gzip
import itertools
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
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57 as R57  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402

NINE_MASK = sum(1 << b for b in range(1, 10))
_G57 = None


def init_w():
    global _G57
    _G57 = C.GlobalE57()


def eval_empty_task(args):
    idx, orb_sz, m, known_dead_w, max_ex, n_pool = args
    t0 = time.time()
    sgr = [_G57.bases[b] for b in idx]
    extra = (known_dead_w,) if known_dead_w else ()
    MC, used, ll, extra_wis = W.build_setting_mc(
        _G57, sgr, n_pool=n_pool, max_exact=max_ex, seed=sum(idx)*17 + m, extra_words=extra
    )
    # Fast check I/3 in W (check extra_wis first, then smallest words first!)
    cone_I = E.FastCone(MC, G=np.eye(3), tol=1e-9, force_complex=True)
    dw_i = None
    for wi in extra_wis:
        if not cone_I.in_K(MC.rset_masks[wi]):
            dw_i = wi; break
    if dw_i is None:
        # Sort by popcount (smallest raysets most likely to fail I/3 in K(w)!)
        ord_s = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        # Cap scan at 2500 on huge non-complete pools, full on complete <= max_ex
        lim = MC.nw if MC.is_complete else min(MC.nw, 2000)
        for wi in ord_s[:lim]:
            if not cone_I.in_K(MC.rset_masks[wi]):
                dw_i = wi; break
    if dw_i is None:
        return ({"idx": list(idx), "m": m, "orbit_size": orb_sz, "nw": MC.nw, "comp": MC.is_complete,
                 "w_class": "I3_in_W_exact" if MC.is_complete else "I3_in_W_pool",
                 "sec": round(time.time()-t0, 3)}, None)

    # I/3 fails word dw_i! Try exact Farkas W = empty!
    ord_s = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    init_w = [dw_i] + [wi for wi in ord_s[:28] if wi != dw_i][:24]
    cert_w, act, fG = C.certify_empty_W(_G57, sgr, MC, max_rounds=110, batch_add=24,
                                        init_words=init_w, time_cap=8.0)
    if cert_w is not None:
        return ({"idx": list(idx), "m": m, "orbit_size": orb_sz, "nw": MC.nw, "comp": MC.is_complete,
                 "w_class": "exact_empty_W", "n_cuts": len(cert_w["cuts"]),
                 "sec": round(time.time()-t0, 3)}, (list(idx), orb_sz, cert_w))

    # If non-complete pool and known_dead_w, also try exact minimal raysets up to 20,000!
    if (not MC.is_complete) and known_dead_w:
        MC2, _, _, _ = W.build_setting_mc(_G57, sgr, n_pool=2500, max_exact=20000,
                                          seed=sum(idx)*31 + 7, extra_words=extra)
        cert_w2, act2, fG2 = C.certify_empty_W(_G57, sgr, MC2, max_rounds=120, batch_add=28, time_cap=12.0)
        if cert_w2 is not None:
            return ({"idx": list(idx), "m": m, "orbit_size": orb_sz, "nw": MC2.nw, "comp": MC2.is_complete,
                     "w_class": "exact_empty_W", "n_cuts": len(cert_w2["cuts"]),
                     "sec": round(time.time()-t0, 3)}, (list(idx), orb_sz, cert_w2))
        MC, act, fG = MC2, act2, fG2

    # Record witness non-maximal state G and probe K=4!
    ev = None
    in_w_full = False
    probe = None
    if fG is not None:
        in_w_full = E.check_in_W(MC, fG, tol=1e-9)[0]
        if in_w_full:
            ev = [round(float(x), 6) for x in np.linalg.eigvalsh((fG + fG.conj().T) / 2.0)[::-1]]
            cone_g = E.FastCone(MC, G=fG * 3.0, force_complex=True)
            eligs = [MC.elig_word(i) for i in range(MC.nw)]
            ord_e = sorted(range(MC.nw), key=lambda i: eligs[i].bit_count())
            hp = list(dict.fromkeys(ord_e[:40] + ord_e[40:min(MC.nw, 900):max(1, min(MC.nw,900)//45)]))[:80]
            cl = E.find_clique(MC, cone_g, hp, 5, budget=25000)
            if len(cl) >= 5:
                probe = {"status": "excluded_clique", "lb": 5}
            else:
                seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 7 - len(cl))]
                ok4, S4, nd4 = RK.refute_kpart(MC, cone_g, K=4, seed_wis=seeds, max_steps=42,
                                               node_cap=20000, time_cap=6.0)
                probe = {"status": "excluded_4part" if ok4 else "unresolved",
                         "max_clique": len(cl), "n_S": len(S4), "nodes": nd4}
    return ({"idx": list(idx), "m": m, "orbit_size": orb_sz, "nw": MC.nw, "comp": MC.is_complete,
             "w_class": "W_nonempty_missing_I3" if in_w_full else "inconclusive_dead_I3",
             "dead_word_I3": list(MC.rep_word(dw_i)),
             "witness_G_hvec9": [round(float(x), 8) for x in E.hvec9(fG)] if (fG is not None and in_w_full) else None,
             "witness_G_eig": ev, "witness_probe_K4": probe,
             "sec": round(time.time()-t0, 3)}, None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=8)
    args = ap.parse_args()

    t_all = time.time()
    perms, lo_tabs, hi_tabs = R57.build_g432()

    # Load Round 4 m=11 known dead_word map
    m11_r4 = {tuple(r["idx"]): r.get("dead_word")
              for r in (json.loads(l) for l in open(os.path.join(R4, "results", "e57_m11_final.jsonl")))
              if r["status"] == "dead_at_I"}

    empty_arr = bytearray(1 << 22)
    summary = {}

    for mm, max_ex, n_pool in ((11, 8000, 900), (10, 8000, 900), (9, 10000, 1200)):
        tm = time.time()
        orbs = R57.enumerate_orbits(mm, perms, lo_tabs, hi_tabs)
        unrel = [(rm, rt, sz) for rm, rt, sz in orbs if (rm & NINE_MASK) != NINE_MASK]
        tasks = []
        mono_covered = []
        for rm, rt, sz in unrel:
            # Check if embedded in ANY already-certified empty_W (mm+1)-superset!
            is_cov = False
            if mm < 11:
                for b in range(22):
                    if not ((rm >> b) & 1) and empty_arr[rm | (1 << b)]:
                        is_cov = True; break
            if is_cov:
                mono_covered.append((rm, rt, sz))
                # Propagate downward for mm-1!
                xl, xh = rm & 0x7FF, rm >> 11
                for pi in range(len(perms)):
                    empty_arr[lo_tabs[pi][xl] | hi_tabs[pi][xh]] = 1
            else:
                dw = m11_r4.get(rt) if mm == 11 else None
                tasks.append((rt, sz, mm, dw, max_ex, n_pool))

        print(f"\n=== E57 m={mm} Tier 1 empty_W: {len(unrel)} unrelated orbits "
              f"({len(mono_covered)} already mono-covered, {len(tasks)} to run) ===", flush=True)
        recs = [{"idx": list(rt), "m": mm, "orbit_size": sz, "w_class": "mono_empty_W"}
                for _, rt, sz in mono_covered]
        certs = []
        hc = Counter({"mono_empty_W": len(mono_covered)}) if mono_covered else Counter()
        cc = Counter({"mono_empty_W": sum(s for _, _, s in mono_covered)}) if mono_covered else Counter()
        with Pool(args.procs, initializer=init_w) as pool:
            for i, (rec, cpair) in enumerate(pool.imap_unordered(eval_empty_task, tasks), 1):
                recs.append(rec)
                hc[rec["w_class"]] += 1
                cc[rec["w_class"]] += rec["orbit_size"]
                if cpair is not None:
                    certs.append(cpair)
                    rm = sum(1 << b for b in rec["idx"])
                    xl, xh = rm & 0x7FF, rm >> 11
                    for pi in range(len(perms)):
                        empty_arr[lo_tabs[pi][xl] | hi_tabs[pi][xh]] = 1
                if i % 250 == 0 or i == len(tasks):
                    print(f"  [m{mm}_t1] {i}/{len(tasks)} ({time.time()-tm:.1f}s) orbits={dict(hc)}", flush=True)

        recs.sort(key=lambda r: r["idx"])
        with open(os.path.join(R5, "results", f"e57_m{mm}_tier1_class.jsonl"), "w") as f:
            for r in recs:
                f.write(json.dumps(r) + "\n")
        certs.sort(key=lambda x: x[0])
        bundle = {
            "kind": "e57_all_state_bundle_zsqrt3",
            "m": mm,
            "K": 4,
            "tier": "empty_W",
            "entries": [{"idx": idx, "orbit_size": sz, "proof": c} for idx, sz, c in certs],
        }
        gz_p = os.path.join(R5, "certs", f"e57_m{mm}_emptyW.json.gz")
        with gzip.open(gz_p, "wt", encoding="utf-8", compresslevel=9) as f:
            json.dump(bundle, f, separators=(",", ":"))
        summary[f"m{mm}"] = {
            "orbits": dict(hc), "configs": dict(cc),
            "direct_certs": len(certs), "gz_bytes": os.path.getsize(gz_p),
            "sec": round(time.time()-tm, 1),
        }
        print(f"  m={mm} DONE in {time.time()-tm:.1f}s: direct_certs={len(certs)} ({os.path.getsize(gz_p):,} B gz) "
              f"mono={len(mono_covered)} total_emptyW_cfgs={cc['exact_empty_W']+cc['mono_empty_W']}", flush=True)

    with open(os.path.join(R5, "results", "e57_m9to11_tier1_summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nALL m=9..11 Tier 1 DONE in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
