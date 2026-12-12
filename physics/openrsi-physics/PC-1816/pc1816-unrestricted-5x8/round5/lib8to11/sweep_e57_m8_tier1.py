#!/usr/bin/env python3
"""Exhaustive Tier 1 exact Z[sqrt(-3)] W = empty sweep + exact I/3-in-W
classification across ALL 1,089 G432 orbits of E57 m = 8 (319,770 configs).

Every single orbit has <= 3^8 = 6,561 minimal ray sets, so check_in_W(I/3) and
certify_empty_W run on 100% COMPLETE minimal ray sets (zero sampling loss!).
Outputs:
  - results/e57_m8_tier1_class.jsonl  (all 1,089 orbits with exact W status)
  - certs/e57_m8_emptyW.json.gz       (compact exact Z[sqrt(-3)] Farkas W=empty certs)
Also probes every genuine `I/3 not in W, W != empty` orbit at its witness state G in W
(6-clique + direct 5-partition refutation against T(8) = 5).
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
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402

_G57 = None


def init_w():
    global _G57
    _G57 = C.GlobalE57()


def eval_m8_tier1(args):
    idx, orb_sz, r4_status = args
    t0 = time.time()
    sgr = [_G57.bases[b] for b in idx]
    MC, used, ll, _ = W.build_setting_mc(_G57, sgr, max_exact=6561)
    assert MC.is_complete

    # Fast exact check of I/3 in W across ALL minimal ray sets (<= 6,561)
    ok_I, dw_i = E.check_in_W(MC, np.eye(3) / 3.0, tol=1e-9)
    if ok_I:
        return (
            {"idx": idx, "orbit_size": orb_sz, "nw": MC.nw, "r4_status": r4_status,
             "I3_in_W": True, "w_class": "I3_in_W", "sec": round(time.time() - t0, 3)},
            None,
        )

    # I/3 not in W! Run exact active-set Farkas W = empty over ALL minimal ray sets!
    init_w = [dw_i]
    order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    for wi in order:
        if wi != dw_i:
            init_w.append(wi)
            if len(init_w) >= 24:
                break
    cert_w, act, fG = C.certify_empty_W(_G57, sgr, MC, max_rounds=120, batch_add=24, init_words=init_w)
    if cert_w is not None:
        return (
            {"idx": idx, "orbit_size": orb_sz, "nw": MC.nw, "r4_status": r4_status,
             "I3_in_W": False, "w_class": "exact_empty_W",
             "n_cuts": len(cert_w["cuts"]), "sec": round(time.time() - t0, 3)},
            (idx, orb_sz, cert_w),
        )

    # Double check if fG is genuinely in W across ALL minimal ray sets!
    if fG is not None:
        in_w_check, bad_i = E.check_in_W(MC, fG, tol=1e-9)
        if not in_w_check:
            # Retry with extra rounds seeded from act + [bad_i]
            cert_w, act, fG = C.certify_empty_W(_G57, sgr, MC, max_rounds=160, batch_add=24,
                                                init_words=act + [bad_i])
            if cert_w is not None:
                return (
                    {"idx": idx, "orbit_size": orb_sz, "nw": MC.nw, "r4_status": r4_status,
                     "I3_in_W": False, "w_class": "exact_empty_W",
                     "n_cuts": len(cert_w["cuts"]), "sec": round(time.time() - t0, 3)},
                    (idx, orb_sz, cert_w),
                )
            in_w_check = (fG is not None) and E.check_in_W(MC, fG, tol=1e-9)[0]
    else:
        in_w_check = False

    if fG is not None and in_w_check:
        ev = np.linalg.eigvalsh((fG + fG.conj().T) / 2.0)[::-1]
        # Immediately probe witness G against T(8) = 5 (6-clique / 5-part refutation!)
        cone_g = E.FastCone(MC, G=fG * 3.0, force_complex=True)
        eligs = [MC.elig_word(i) for i in range(MC.nw)]
        ord_e = sorted(range(MC.nw), key=lambda i: eligs[i].bit_count())
        stride = max(1, min(MC.nw, 1000) // 60)
        hp = list(dict.fromkeys(ord_e[:40] + ord_e[40:min(MC.nw, 1000):stride]))[:85]
        cl = E.find_clique(MC, cone_g, hp, 6, budget=30000)
        if len(cl) >= 6:
            probe = {"status": "excluded_clique", "lb": 6}
        else:
            seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 8 - len(cl))]
            ok5, S5, nd5 = RK.refute_kpart(MC, cone_g, K=5, seed_wis=seeds, max_steps=40,
                                           node_cap=15000, time_cap=5.0)
            probe = {"status": "excluded_5part" if ok5 else "unresolved",
                     "max_clique": len(cl), "n_S": len(S5), "nodes": nd5}
        return (
            {"idx": idx, "orbit_size": orb_sz, "nw": MC.nw, "r4_status": r4_status,
             "I3_in_W": False, "w_class": "W_nonempty_missing_I3",
             "dead_word_I3": list(MC.rep_word(dw_i)),
             "witness_G_hvec9": [round(float(x), 8) for x in E.hvec9(fG)],
             "witness_G_eig": [round(float(x), 6) for x in ev],
             "witness_probe_K5": probe, "n_act": len(act),
             "sec": round(time.time() - t0, 3)},
            None,
        )

    return (
        {"idx": idx, "orbit_size": orb_sz, "nw": MC.nw, "r4_status": r4_status,
         "I3_in_W": False, "w_class": "empty_W_round_fail", "n_act": len(act),
         "sec": round(time.time() - t0, 3)},
        None,
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=8)
    args = ap.parse_args()

    m8 = [json.loads(l) for l in open(os.path.join(R4, "results", "e57_m8_final.jsonl"))]
    assert len(m8) == 1089
    tasks = [(r["idx"], r["orbit_size"], r["status"]) for r in m8]

    t0 = time.time()
    records = []
    certs = []
    hc = Counter()
    cc = Counter()
    with Pool(args.procs, initializer=init_w) as pool:
        for i, (rec, cpair) in enumerate(pool.imap_unordered(eval_m8_tier1, tasks), 1):
            records.append(rec)
            hc[rec["w_class"]] += 1
            cc[rec["w_class"]] += rec["orbit_size"]
            if cpair is not None:
                certs.append(cpair)
            if i % 100 == 0 or i == len(tasks):
                print(f"  [m8_t1] {i}/1089 ({time.time()-t0:.1f}s) orbits={dict(hc)} cfgs={dict(cc)}", flush=True)

    records.sort(key=lambda r: r["idx"])
    out_jl = os.path.join(R5, "results", "e57_m8_tier1_class.jsonl")
    with open(out_jl, "w") as f:
        for r in records:
            f.write(json.dumps(r) + "\n")

    certs.sort(key=lambda x: x[0])
    bundle = {
        "kind": "e57_all_state_bundle_zsqrt3",
        "m": 8,
        "K": 5,
        "tier": "empty_W",
        "entries": [
            {"idx": idx, "orbit_size": sz, "proof": c}
            for idx, sz, c in certs
        ],
    }
    out_gz = os.path.join(R5, "certs", "e57_m8_emptyW.json.gz")
    with gzip.open(out_gz, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(bundle, f, separators=(",", ":"))
    gz_b = os.path.getsize(out_gz)
    print(f"\nDONE E57 m=8 Tier 1 in {time.time()-t0:.1f}s:", flush=True)
    print(f"  orbits: {dict(hc)}", flush=True)
    print(f"  configs: {dict(cc)} (sum={sum(cc.values())})", flush=True)
    print(f"  saved {len(certs)} exact empty_W certs to {out_gz} ({gz_b:,} bytes gzipped)", flush=True)
    non_i3 = [r for r in records if r["w_class"] == "W_nonempty_missing_I3"]
    if non_i3:
        ps = Counter(r["witness_probe_K5"]["status"] for r in non_i3)
        print(f"  W_nonempty_missing_I3 ({len(non_i3)} orbits, {sum(r['orbit_size'] for r in non_i3)} cfgs) probes: {dict(ps)}", flush=True)


if __name__ == "__main__":
    main()
