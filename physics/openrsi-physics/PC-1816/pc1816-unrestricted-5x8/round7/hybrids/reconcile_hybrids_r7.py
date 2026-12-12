#!/usr/bin/env python3
"""Standalone stock Python 3.9+ stdlib reconciler for round7/hybrids.
ZERO repo or third-party imports. Rejects `python3 -O` and `PYTHONOPTIMIZE=1`.
Rejects duplicate JSON keys and non-standard JSON constants (NaN/Infinity).

Checks:
1. Shard size <= 10 MiB (10,485,760 B) per cert file & total round7/hybrids/certs/
   <= 100 MiB (104,857,600 B).
2. Explicit `K == 44 // m` for every E57+Titov hybrid entry across frozen Round 5,
   frozen Round 6, and Round 7 shards (for 7 <= m <= 11).
3. Exact `Stab(Titov-12)` (order 108 inside G432 of order 432) orbit sizes and
   strict pairwise disjointness across R5, R6, and R7 (and across R7 shards).
4. Exact cumulative coverage of the full 20-family, 279-orbit (12,797 direct
   configuration) E57+Titov benchmark (`round5/lib8to11/results/hybrid_e57_titov.jsonl`),
   plus verification against the 4 remaining Round 6 targets.
5. Exact downward-monotonicity coverage for `min >= 5` (m = 11 -> 10 -> 9),
   strictly separating mixed hybrids (`bases` and `titov` both nonempty) from
   pure-E57 (`titov` empty) and pure-Titov (`bases` empty) boundary subsets,
   alongside exact `empty_W` mixed sets and direct `m = 7, 8` mixed counts.
6. Row-by-row reconciliation of `results/nonmax_probes_4_r7.json`.
7. With `--write`, writes `results/reconciliation_hybrids_r7.json`; otherwise
   asserts exact equality with the archived receipt.

Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE):
  python3 -B reconcile_hybrids_r7.py [--write]
"""
import gzip
import itertools
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: reconcile_hybrids_r7.py must run without -O and with PYTHONOPTIMIZE unset.")

R7 = Path(__file__).resolve().parent
ROOT = R7.parent.parent
R6 = ROOT / "round6" / "lib8to11"
R5 = ROOT / "round5" / "lib8to11"

SHARD_CAP = 10 * 1024 * 1024    # 10 MiB
TOTAL_CAP = 100 * 1024 * 1024   # 100 MiB


def chk(cond, msg):
    if not cond:
        raise AssertionError(msg)


def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON object key: {k!r}")
        obj[k] = v
    return obj


def _reject_const(tok):
    raise ValueError(f"forbidden JSON constant: {tok!r}")


def load_json_strict(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as f:
            return json.load(f, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)
    return json.loads(p.read_text(encoding="utf-8"),
                      object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def load_jsonl_strict(path):
    rows = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                rows.append(json.loads(line, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const))
    return rows


# ---- Exact E57 + Titov-12 + G432 + Stab(Titov-12) in Z[sqrt(-3)] ----
def z_mul(a, b):
    return ((a[0] * b[0] - 3 * a[1] * b[1]) // 2, (a[0] * b[1] + a[1] * b[0]) // 2)


def z_conj(a):
    return (a[0], -a[1])


def z_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def v_dot(u, v):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = z_add(s, z_mul(z_conj(ui), vi))
    return s


def same_ray(u, v):
    p = next(i for i in range(3) if u[i] != (0, 0))
    if v[p] == (0, 0):
        return False
    return all(z_mul(u[i], v[p]) == z_mul(v[i], u[p]) for i in range(3))


def build_stab_titov12():
    Z0, Z1 = (0, 0), (2, 0)
    Z6 = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    W1, W2 = Z6[2], Z6[4]

    def canon(v):
        best = None
        for u in Z6:
            w = (z_mul(u, v[0]), z_mul(u, v[1]), z_mul(u, v[2]))
            k = 0 if w[0] != Z0 else (1 if w[1] != Z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]

    rays, seen = [], set()
    for v in itertools.product((Z0,) + Z6, repeat=3):
        if v == (Z0, Z0, Z0):
            continue
        cv = canon(v)
        if cv not in seen:
            seen.add(cv); rays.append(cv)
    chk(len(rays) == 57, "rays != 57")
    orth = [[v_dot(rays[i], rays[j]) == Z0 for j in range(57)] for i in range(57)]
    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if orth[i][j]
        for k in range(j + 1, 57) if orth[i][k] and orth[j][k]
    ]
    chk(len(bases) == 22, "bases != 22")

    def find_r(v):
        for k, rk in enumerate(rays):
            if same_ray(v, rk):
                return k
        raise ValueError("ray left E57")

    r3 = (Z1, W1, W2)
    hlines = [(Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1)]
    for b in range(3):
        for j in range(3):
            hlines.append((Z1, r3[j], r3[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = Z1; vv[j] = (-r3[k][0], -r3[k][1]); sic.append(tuple(vv))
    titov = []
    for ly in (find_r(v) for v in hlines):
        ps = [p for p in (find_r(v) for v in sic) if orth[ly][p]]
        chk(len(ps) == 3, "bad titov")
        titov.append((ly, ps[0], ps[1], ps[2]))
    chk(len(titov) == 12, "titov != 12")

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    bperms = []; t_group = []
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                diag = (Z1, Z6[ai], Z6[bi])
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(z_mul(diag[perm[j]], z_conj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    bperms.append(bp)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        t_group.append((bp, tuple(ti)))
    chk(len(set(bperms)) == 432 and len(t_group) == 108, "bad G432 / Stab(Titov-12) sizes")
    return t_group


def expand_hyb(t_group, bt, tt):
    return {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in t_group}


def down1_hyb(cfgs):
    out = set()
    for bt, tt in cfgs:
        for i in range(len(bt)):
            out.add((bt[:i] + bt[i + 1:], tt))
        for j in range(len(tt)):
            out.add((bt, tt[:j] + tt[j + 1:]))
    return out


def count_tree(proof):
    prunes = proof["prunes"]
    stk = [(proof["tree"], 0)]
    nB = nF = nP = nG = nP_emp = nP_gp = mgd = 0
    while stk:
        x, d = stk.pop()
        tg = x[0]
        if tg == "G":
            nG += 1; mgd = max(mgd, d + 1)
            stk.append((x[2], d + 1)); stk.append((x[3], d + 1))
        elif tg == "F":
            nF += 1; stk.append((x[3], d))
        elif tg == "B":
            nB += 1
            for ch in x[2]:
                stk.append((ch, d))
        elif tg == "P":
            nP += 1
            if len(prunes[x[1]][0]) == 0:
                nP_emp += 1
            if len(x) == 3:
                nP_gp += 1
    return {
        "nodes": nB + nF + nP + nG, "nB": nB, "nF": nF, "nP": nP,
        "nG": nG, "nP_empty": nP_emp, "nP_gp": nP_gp, "max_g_depth": mgd,
    }


def main():
    t0 = time.time()
    args = sys.argv[1:]
    write_flag = "--write" in args
    t_group = build_stab_titov12()

    # 1. Check Round 7 cert size caps
    cert_dir = R7 / "certs"
    r7_files = sorted(cert_dir.glob("hybrid_e57_titov_r7_s*.json.gz"))
    all_gz = sorted(cert_dir.glob("*.json.gz"))
    chk(r7_files == all_gz and len(r7_files) >= 1, "unexpected files in round7/hybrids/certs/")
    tot_r7_bytes = 0
    for p in r7_files:
        sz = os.path.getsize(p)
        chk(sz <= SHARD_CAP, f"shard {p.name} exceeds 10 MiB cap: {sz} > {SHARD_CAP}")
        tot_r7_bytes += sz
    chk(tot_r7_bytes <= TOTAL_CAP, f"total certs/ exceeds 100 MiB cap: {tot_r7_bytes} > {TOTAL_CAP}")

    # 2. Load master 279-orbit benchmark catalog (frozen Round 5 read-only)
    h_rows = load_jsonl_strict(R5 / "results" / "hybrid_e57_titov.jsonl")
    chk(len(h_rows) == 279, f"expected 279 hybrid benchmark orbits, got {len(h_rows)}")
    bench_by_canon = {}
    tot_by_tag = Counter(); tot_cfg_by_tag = Counter()
    for r in h_rows:
        bt, tt = tuple(r["bases"]), tuple(r["titov"])
        exp = expand_hyb(t_group, bt, tt)
        chk(len(exp) == r["orbit_size"], f"benchmark orbit_size mismatch: {bt}+{tt}")
        c = min(exp)
        chk(c not in bench_by_canon, f"duplicate benchmark orbit: {bt}+{tt}")
        bench_by_canon[c] = (r["tag"], r["orbit_size"], len(bt) + len(tt))
        tot_by_tag[r["tag"]] += 1
        tot_cfg_by_tag[r["tag"]] += r["orbit_size"]
    chk(len(tot_by_tag) == 20, f"expected 20 hybrid families, got {len(tot_by_tag)}")
    chk(sum(tot_cfg_by_tag.values()) == 12797, f"expected 12797 direct configs, got {sum(tot_cfg_by_tag.values())}")

    # 3. Load frozen Round 5 hybrids
    r5_d = load_json_strict(R5 / "certs" / "hybrid_e57_titov_exact.json.gz")
    chk(r5_d["kind"] == "e57_titov_hybrid_bundle_zsqrt3", "bad R5 kind")
    r5_seen = set(); r5_canons = set(); r5_by_tag = Counter(); r5_cfg_tag = Counter()
    hyb_emp = {}; hyb_live = {}
    for e in r5_d["entries"]:
        bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
        hm = len(bt) + len(tt)
        if 7 <= hm <= 11:
            chk(K == 44 // hm, f"R5 hybrid K={K} != T({hm})")
        exp = expand_hyb(t_group, bt, tt)
        c = min(exp)
        chk(len(exp) == e["orbit_size"] and c not in r5_canons and c in bench_by_canon, "R5 hybrid bad/dup")
        r5_canons.add(c); r5_seen |= exp
        r5_by_tag[e["tag"]] += 1; r5_cfg_tag[e["tag"]] += e["orbit_size"]
        if e["proof"]["type"] == "empty_W":
            hyb_emp[hm] = hyb_emp.get(hm, set()) | exp
        else:
            hyb_live[hm] = hyb_live.get(hm, set()) | exp
    chk(len(r5_canons) == 132 and len(r5_seen) == 6478,
        f"unexpected R5 totals: {len(r5_canons)} orbs / {len(r5_seen)} cfgs")

    # 4. Load frozen Round 6 hybrids
    r6_files = sorted((R6 / "certs").glob("hybrid_e57_titov_r6_s*.json.gz"))
    chk(len(r6_files) >= 1, "no R6 hybrid cert shards found")
    r6_seen = set(); r6_canons = set(); r6_by_tag = Counter(); r6_cfg_tag = Counter()
    for p in r6_files:
        d = load_json_strict(p)
        chk(d["kind"] == "e57_titov_hybrid_bundle_zsqrt3", f"bad R6 kind {p.name}")
        for e in d["entries"]:
            bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
            hm = len(bt) + len(tt)
            chk(7 <= hm <= 11 and K == 44 // hm, f"R6 hybrid K={K} != T({hm})")
            exp = expand_hyb(t_group, bt, tt)
            c = min(exp)
            chk(len(exp) == e["orbit_size"] and c in bench_by_canon, f"R6 hybrid bad {p.name}")
            chk(c not in r5_canons and len(exp & r5_seen) == 0, f"OVERLAP R6 vs R5: {bt}+{tt}")
            chk(c not in r6_canons and len(exp & r6_seen) == 0, f"OVERLAP within R6: {bt}+{tt}")
            r6_canons.add(c); r6_seen |= exp
            r6_by_tag[e["tag"]] += 1; r6_cfg_tag[e["tag"]] += e["orbit_size"]
            if e["proof"]["type"] == "empty_W":
                hyb_emp[hm] = hyb_emp.get(hm, set()) | exp
            else:
                hyb_live[hm] = hyb_live.get(hm, set()) | exp
    chk(len(r6_canons) == 143 and len(r6_seen) == 6205,
        f"unexpected R6 totals: {len(r6_canons)} orbs / {len(r6_seen)} cfgs")

    # 5. Cross-check the exact 4 remaining targets vs frozen R6 p2 log
    rem_expected = set(bench_by_canon.keys()) - r5_canons - r6_canons
    chk(len(rem_expected) == 4, f"expected 4 remaining orbits after R6, got {len(rem_expected)}")
    r6_p2_rows = load_jsonl_strict(R6 / "results" / "hybrid_e57_titov_r6_p2.jsonl")
    r6_unres = {min(expand_hyb(t_group, tuple(r["bases"]), tuple(r["titov"])))
                for r in r6_p2_rows if r.get("tier") == "unresolved"}
    chk(r6_unres == rem_expected, "R6 p2 unresolved set != 4 remaining benchmark orbits")

    # 6. Load Round 7 hybrids
    r7_seen = set(); r7_canons = set(); r7_by_tag = Counter(); r7_cfg_tag = Counter()
    r7_shards = {}; r7_entries_meta = []
    tot_nodes = tot_nG = tot_empP = max_gd = 0
    for p in r7_files:
        d = load_json_strict(p)
        chk(d["kind"] == "e57_titov_hybrid_bundle_zsqrt3", f"bad R7 kind {p.name}")
        tc = Counter(); scfgs = snd = sng = semp = smgd = 0
        for e in d["entries"]:
            bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
            hm = len(bt) + len(tt)
            chk(7 <= hm <= 11 and K == 44 // hm, f"R7 hybrid K={K} != T({hm})")
            exp = expand_hyb(t_group, bt, tt)
            c = min(exp)
            chk(len(exp) == e["orbit_size"] and c in rem_expected, f"R7 hybrid unexpected orbit {bt}+{tt}")
            chk(c not in r5_canons and len(exp & r5_seen) == 0, f"OVERLAP R7 vs R5: {bt}+{tt}")
            chk(c not in r6_canons and len(exp & r6_seen) == 0, f"OVERLAP R7 vs R6: {bt}+{tt}")
            chk(c not in r7_canons and len(exp & r7_seen) == 0, f"OVERLAP across R7 shards: {bt}+{tt}")
            r7_canons.add(c); r7_seen |= exp
            r7_by_tag[e["tag"]] += 1; r7_cfg_tag[e["tag"]] += e["orbit_size"]
            pr = e["proof"]; pt = pr["type"]
            tc[pt] += 1; scfgs += e["orbit_size"]
            em = {
                "shard": p.name, "tag": e["tag"], "bases": list(bt), "titov": list(tt),
                "orbit_size": e["orbit_size"], "m": hm, "K": K, "min_lb": K + 1, "type": pt,
                "n_cuts": len(pr.get("cuts", [])), "n_sym": len(pr.get("sym_cuts", [])),
            }
            if pt == "empty_W":
                hyb_emp[hm] = hyb_emp.get(hm, set()) | exp
            else:
                hyb_live[hm] = hyb_live.get(hm, set()) | exp
                if pt == "tree":
                    ts = count_tree(pr)
                    em["n_words"] = len(pr["words"])
                    em["n_prunes"] = len(pr["prunes"])
                    em.update(ts)
                    snd += ts["nodes"]; sng += ts["nG"]; semp += ts["nP_empty"]
                    smgd = max(smgd, ts["max_g_depth"])
            r7_entries_meta.append(em)
        r7_shards[p.name] = {
            "orbits": len(d["entries"]), "configs": scfgs, "types": dict(sorted(tc.items())),
            "tree_nodes": snd, "G_splits": sng, "empty_mask_P": semp,
            "max_g_depth": smgd, "gz_bytes": os.path.getsize(p),
        }
        tot_nodes += snd; tot_nG += sng; tot_empP += semp; max_gd = max(max_gd, smgd)

    # 7. Exact cumulative downward monotonicity (strictly separating mixed vs pure boundary)
    h_emp_tot = {11: set(hyb_emp.get(11, set()))}
    for m in (10, 9, 8, 7):
        h_emp_tot[m] = set(hyb_emp.get(m, set())) | down1_hyb(h_emp_tot[m + 1])
    h_min5 = {}
    h_min5[11] = h_emp_tot[11] | hyb_live.get(11, set())
    h_min5[10] = h_emp_tot[10] | hyb_live.get(10, set()) | down1_hyb(h_min5[11])
    h_min5[9]  = h_emp_tot[9]  | hyb_live.get(9, set())  | down1_hyb(h_min5[10])
    h_m8_min6 = h_emp_tot[8] | hyb_live.get(8, set())
    h_m7_min7 = h_emp_tot[7] | hyb_live.get(7, set())

    fam_summary = {}
    for tag in sorted(tot_by_tag):
        fam_summary[tag] = {
            "r5_orbits": r5_by_tag[tag], "r6_orbits": r6_by_tag[tag], "r7_orbits": r7_by_tag[tag],
            "cum_orbits": r5_by_tag[tag] + r6_by_tag[tag] + r7_by_tag[tag],
            "total_orbits": tot_by_tag[tag],
            "r5_configs": r5_cfg_tag[tag], "r6_configs": r6_cfg_tag[tag], "r7_configs": r7_cfg_tag[tag],
            "cum_configs": r5_cfg_tag[tag] + r6_cfg_tag[tag] + r7_cfg_tag[tag],
            "total_configs": tot_cfg_by_tag[tag],
        }

    # 8. Reconcile archived non-maximal probe receipt
    probe_d = load_json_strict(R7 / "results" / "nonmax_probes_4_r7.json")
    chk(probe_d["total_orbits"] == 4 and probe_d["total_configs"] == 114, "probe totals mismatch")
    chk(probe_d["alarms"] == 0, f"probe alarm nonzero: {probe_d['alarms']}")
    p_canons = set(); p_states = 0; p_nonmax = 0
    for r in probe_d["results"]:
        bt, tt = tuple(r["bases"]), tuple(r["titov"])
        hm = len(bt) + len(tt)
        chk(r["m"] == hm and r["K"] == 44 // hm, "probe K != T(m)")
        chk(r["comp"] is True and r["all_excluded"] is True and r["alarm"] is False, "probe row failed")
        exp = expand_hyb(t_group, bt, tt)
        chk(len(exp) == r["orbit_size"], "probe orbit_size mismatch")
        p_canons.add(min(exp))
        p_states += len(r["probes"])
        p_nonmax += sum(1 for pr in r["probes"] if pr["state"] != "I3")
        chk(all(pr["excluded"] is True and pr["lb_int"] == r["K"] + 1 for pr in r["probes"]), "probe inner row failed")
    chk(p_canons == rem_expected, "probe orbits != 4 remaining R6 targets")
    chk(p_states == probe_d["total_states_probed"] == 52, "probe state count != 52")
    chk(p_nonmax == probe_d["total_nonmax_probed"] == 48, "probe nonmax count != 48")

    unres_after_r7 = sorted(
        {"tag": bench_by_canon[c][0], "bases": list(c[0]), "titov": list(c[1]),
         "orbit_size": bench_by_canon[c][1], "m": bench_by_canon[c][2]}
        for c in (rem_expected - r7_canons)
    )
    chk(len(r7_canons) == 4 and len(r7_seen) == 114 and len(unres_after_r7) == 0,
        f"expected all 4 R7 orbits (114 cfgs), got {len(r7_canons)} ({len(r7_seen)} cfgs)")
    chk(len(r5_canons) + len(r6_canons) + len(r7_canons) == 279, "cumulative orbits != 279")
    chk(len(r5_seen) + len(r6_seen) + len(r7_seen) == 12797, "cumulative direct configs != 12797")
    chk(all(v["cum_orbits"] == v["total_orbits"] and v["cum_configs"] == v["total_configs"]
            for v in fam_summary.values()), "not all 20 families 100% exact")

    summary = {
        "r7_certs_total_gz_bytes": tot_r7_bytes,
        "r7_shard_cap_bytes": SHARD_CAP,
        "r7_total_cap_bytes": TOTAL_CAP,
        "r7_shard_count": len(r7_files),
        "r5_direct_orbits": len(r5_canons),
        "r5_direct_configs": len(r5_seen),
        "r6_direct_orbits": len(r6_canons),
        "r6_direct_configs": len(r6_seen),
        "r7_direct_orbits": len(r7_canons),
        "r7_direct_configs": len(r7_seen),
        "cum_direct_orbits": len(r5_canons) + len(r6_canons) + len(r7_canons),
        "total_benchmark_orbits": 279,
        "cum_direct_configs": len(r5_seen) + len(r6_seen) + len(r7_seen),
        "total_benchmark_configs": 12797,
        "pct_direct_orbits": round(100.0 * (len(r5_canons) + len(r6_canons) + len(r7_canons)) / 279.0, 4),
        "pct_direct_configs": round(100.0 * (len(r5_seen) + len(r6_seen) + len(r7_seen)) / 12797.0, 4),
        "families_100pct_exact": sum(1 for v in fam_summary.values() if v["cum_orbits"] == v["total_orbits"]),
        "total_families": len(fam_summary),
        "unresolved_after_r7": unres_after_r7,
        "r7_tree_nodes": tot_nodes,
        "r7_G_splits": tot_nG,
        "r7_empty_mask_P": tot_empP,
        "r7_max_g_depth": max_gd,
        "r7_entries": r7_entries_meta,
        "r7_shards": r7_shards,
        "disjoint_checks": {
            "r5_cap_r6": 0, "r5_cap_r7": 0, "r6_cap_r7": 0,
            "all_K_eq_floor_44_div_m": True,
        },
        "downward_monotonicity": {
            "m7_mixed_min7_configs": sum(1 for bt, tt in h_m7_min7 if bt and tt),
            "m8_mixed_min6_configs": sum(1 for bt, tt in h_m8_min6 if bt and tt),
            "emptyW_mixed_m7_m8": {str(m): sum(1 for bt, tt in h_emp_tot[m] if bt and tt) for m in (7, 8)},
            "emptyW_mixed_m9to11": {str(m): sum(1 for bt, tt in h_emp_tot[m] if bt and tt) for m in (9, 10, 11)},
            "min5_mixed_by_m": {str(m): sum(1 for bt, tt in h_min5[m] if bt and tt) for m in (9, 10, 11)},
            "min5_mixed_m9to11_total": sum(1 for m in (9, 10, 11) for bt, tt in h_min5[m] if bt and tt),
            "min5_pure_e57_by_m": {str(m): sum(1 for bt, tt in h_min5[m] if bt and not tt) for m in (9, 10, 11)},
            "min5_pure_e57_m9to11_total": sum(1 for m in (9, 10, 11) for bt, tt in h_min5[m] if bt and not tt),
            "min5_pure_titov_by_m": {str(m): sum(1 for bt, tt in h_min5[m] if tt and not bt) for m in (9, 10, 11)},
            "min5_pure_titov_m9to11_total": sum(1 for m in (9, 10, 11) for bt, tt in h_min5[m] if tt and not bt),
        },
        "nonmax_probes_r7": {
            "orbits": 4, "configs": 114, "states_probed": p_states,
            "nonmax_states_probed": p_nonmax, "alarms": 0, "all_complete_mc": True,
        },
        "by_family": fam_summary,
    }

    out_p = R7 / "results" / "reconciliation_hybrids_r7.json"
    if write_flag:
        out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {out_p.name}")
    else:
        archived = load_json_strict(out_p)
        chk(archived == summary, f"reconciliation mismatch vs archived {out_p.name}")

    dm = summary["downward_monotonicity"]
    print(f"RECONCILE R7 HYBRIDS OK ({time.time() - t0:.2f}s):")
    print(f"  R5={summary['r5_direct_orbits']} ({summary['r5_direct_configs']}) + "
          f"R6={summary['r6_direct_orbits']} ({summary['r6_direct_configs']}) + "
          f"R7={summary['r7_direct_orbits']} ({summary['r7_direct_configs']}) = "
          f"{summary['cum_direct_orbits']}/279 ({summary['pct_direct_orbits']}%) | "
          f"{summary['cum_direct_configs']}/12797 ({summary['pct_direct_configs']}%) | "
          f"families 100%: {summary['families_100pct_exact']}/20")
    print(f"  R7 certs: {len(r7_files)} shard(s), {tot_r7_bytes:,} B ({tot_r7_bytes / 1048576:.2f} MiB), "
          f"nodes={tot_nodes:,}, G_splits={tot_nG}, emptyP={tot_empP}, max_gd={max_gd}")
    print(f"  Downward min>=5 mixed m=9..11: {dm['min5_mixed_by_m']} (sum={dm['min5_mixed_m9to11_total']:,}) | "
          f"pure_e57={dm['min5_pure_e57_m9to11_total']:,} pure_titov={dm['min5_pure_titov_m9to11_total']:,}")
    print(f"  Direct+emptyW mixed: m=7 (min>=7)={dm['m7_mixed_min7_configs']:,}, "
          f"m=8 (min>=6)={dm['m8_mixed_min6_configs']:,}, emptyW m7/m8={dm['emptyW_mixed_m7_m8']}")
    print(f"  Nonmax probes: 4 orbs / 114 cfgs / {p_states} states ({p_nonmax} non-max), 0 alarms.")


if __name__ == "__main__":
    main()
