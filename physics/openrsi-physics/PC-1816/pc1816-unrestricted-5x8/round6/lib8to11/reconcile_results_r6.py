#!/usr/bin/env python3
"""Standalone stock Python 3.9+ stdlib reconciler for round6/lib8to11.
ZERO repo / third-party imports. Rejects `python3 -O`.

Checks:
1. Shard size <= 10 MiB (10,485,760 B) per cert file & total certs/ <= 250 MiB.
2. Explicit `K == 44 // m` for every E57, E57+Titov hybrid, and real2 entry (7 <= m <= 11).
3. Exact pairwise disjointness across all R6 shards, frozen R5 certs, frozen R4 real2 certs,
   and R3's 92 Cabello-9 supersets (1 + 13 + 78).
4. Exact G432 (order 432), Stab(Titov-12) (order 108), and O(3,Z) (order 24) orbit sizes
   and cumulative downward monotonicity coverage (strictly separating W=empty from live
   min>=5 / min>=6, unrelated E57 from R3 Cabello-9 supersets, and mixed hybrids from
   pure-E57 / pure-Titov boundary subsets).
5. Reconciles archived positive controls and non-maximal <45 hunt JSON receipts.
6. With `--write`, writes `results/reconciliation_summary_r6.json`; otherwise asserts exact match.
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: reconcile_results_r6.py must run without -O (assertions enabled).")

R6 = Path(__file__).resolve().parent
ROOT = R6.parent.parent
R5 = ROOT / "round5" / "lib8to11"
R4 = ROOT / "round4" / "lib8to11"

SHARD_CAP = 10 * 1024 * 1024   # 10 MiB
TOTAL_CAP = 250 * 1024 * 1024  # 250 MiB


def chk(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---- Exact E57 + Titov-12 + G432 + Stab(T12) geometry in Z[sqrt(-3)] ----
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


def build_e57_groups():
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
    bases = [(i, j, k) for i in range(57) for j in range(i+1, 57) if orth[i][j]
             for k in range(j+1, 57) if orth[i][k] and orth[j][k]]
    chk(len(bases) == 22, "bases != 22")
    def find_r(v):
        for k, rk in enumerate(rays):
            if same_ray(v, rk):
                return k
        raise ValueError("left E57")
    r3 = (Z1, W1, W2)
    hlines = [(Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1)]
    for b in range(3):
        for j in range(3):
            hlines.append((Z1, r3[j], r3[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i+1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = Z1; vv[j] = (-r3[k][0], -r3[k][1]); sic.append(tuple(vv))
    titov = []
    for ly in (find_r(v) for v in hlines):
        ps = [p for p in (find_r(v) for v in sic) if orth[ly][p]]
        chk(len(ps) == 3, "bad titov")
        titov.append((ly, ps[0], ps[1], ps[2]))
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    bperms = []; t_group = []
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                diag = (Z1, Z6[ai], Z6[bi])
                for cjf in (False, True):
                    rp = tuple(find_r(tuple(z_mul(diag[perm[j]], z_conj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in rays)
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    bperms.append(bp)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        t_group.append((bp, tuple(ti)))
    chk(len(set(bperms)) == 432 and len(t_group) == 108, "bad group sizes")
    return bperms, t_group


# ---- Exact real2 O(3, Z) group (order 24) ----
def build_real2_group():
    def cr(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        w = (v[0]//g, v[1]//g, v[2]//g)
        for c in w:
            if c != 0:
                return w if c > 0 else (-w[0], -w[1], -w[2])
        raise ValueError("zero")
    rays, seen = [], set()
    for v in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if v == (0, 0, 0): continue
        rv = cr(v)
        if rv not in seen: seen.add(rv); rays.append(rv)
    chk(len(rays) == 49, "real2 rays != 49")
    def dt(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    bases = [(i, j, k) for i in range(49) for j in range(i+1, 49) if dt(rays[i], rays[j]) == 0
             for k in range(j+1, 49) if dt(rays[i], rays[k]) == 0 and dt(rays[j], rays[k]) == 0]
    chk(len(bases) == 26, "real2 bases != 26")
    rm = {r: i for i, r in enumerate(rays)}
    bm = {frozenset(b): bi for bi, b in enumerate(bases)}
    bps = set()
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1, -1), repeat=3):
            rp = tuple(rm[cr((sgn[0]*r[perm[0]], sgn[1]*r[perm[1]], sgn[2]*r[perm[2]]))] for r in rays)
            bps.add(tuple(bm[frozenset(rp[ri] for ri in bas)] for bas in bases))
    chk(len(bps) == 24, "O(3,Z) != 24")
    return sorted(bps)


def count_tree(node):
    stk = [(node, 0)]
    nd = 0; ng = 0; mgd = 0
    while stk:
        x, d = stk.pop(); nd += 1
        tg = x[0]
        if tg == "G":
            ng += 1; mgd = max(mgd, d + 1)
            stk.append((x[2], d + 1)); stk.append((x[3], d + 1))
        elif tg == "F":
            stk.append((x[3], d))
        elif tg == "B":
            for ch in x[2]: stk.append((ch, d))
    return nd, ng, mgd


def load_gz(p):
    with gzip.open(p, "rt", encoding="utf-8") as f:
        return json.load(f)


def expand_e57(bperms, idxs):
    out = set()
    for idx in idxs:
        for bp in bperms:
            out.add(tuple(sorted(bp[b] for b in idx)))
    return out


def expand_hyb(t_group, pairs):
    out = set()
    for bt, tt in pairs:
        for bp, tp in t_group:
            out.add((tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))))
    return out


def down1(cfgs):
    out = set()
    for c in cfgs:
        for i in range(len(c)):
            out.add(c[:i] + c[i+1:])
    return out


def down1_hyb(cfgs):
    out = set()
    for bt, tt in cfgs:
        for i in range(len(bt)):
            out.add((bt[:i] + bt[i+1:], tt))
        for j in range(len(tt)):
            out.add((bt, tt[:j] + tt[j+1:]))
    return out


def main():
    t0 = time.time()
    write_flag = ("--write" in sys.argv[1:])
    bperms, t_group = build_e57_groups()
    o3z = build_real2_group()
    cab9 = frozenset(range(1, 10))
    other13 = [b for b in range(22) if b not in cab9]
    r3_by_m = {
        9: {tuple(sorted(cab9))},
        10: {tuple(sorted(list(cab9) + [b])) for b in other13},
        11: {tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)},
    }
    chk(all(frozenset(bp[b] for b in cab9) == cab9 for bp in bperms), "Cab9 not invariant")

    # 1. Check shard & total size budgets for round6/lib8to11/certs/
    cert_dir = R6 / "certs"
    r6_files = sorted(cert_dir.glob("*.json.gz"))
    chk(len(r6_files) >= 1, "no R6 cert files found")
    tot_r6_bytes = 0
    for p in r6_files:
        sz = os.path.getsize(p)
        chk(sz <= SHARD_CAP, f"shard {p.name} exceeds 10 MiB cap: {sz} > {SHARD_CAP}")
        tot_r6_bytes += sz
    chk(tot_r6_bytes <= TOTAL_CAP, f"total certs/ exceeds 250 MiB cap: {tot_r6_bytes} > {TOTAL_CAP}")

    # 2. Load frozen R5 E57 baseline (read-only) + assert K == 44 // m
    r5_emp = {m: set() for m in (8, 9, 10, 11)}
    r5_live = {m: set() for m in (8, 9, 10, 11)}
    r5_orbs = {m: 0 for m in (8, 9, 10, 11)}
    for p in sorted((R5 / "certs").glob("e57_m*_*.json.gz")):
        d = load_gz(p)
        m, K = d["m"], d["K"]
        chk(K == 44 // m, f"R5 {p.name} K={K} != T({m})")
        for e in d["entries"]:
            idx = tuple(e["idx"])
            chk(not cab9.issubset(idx), f"R5 Cab9 leak {idx}")
            exp = expand_e57(bperms, [idx])
            chk(len(exp) == e["orbit_size"], f"R5 orbit_size mismatch {p.name}")
            r5_orbs[m] += 1
            if e["proof"]["type"] == "empty_W":
                chk(len(r5_emp[m] & exp) == 0 and len(r5_live[m] & exp) == 0, f"R5 dup {idx}")
                r5_emp[m] |= exp
            else:
                chk(len(r5_emp[m] & exp) == 0 and len(r5_live[m] & exp) == 0, f"R5 dup {idx}")
                r5_live[m] |= exp

    # 3. Load R6 E57 shards & verify STRICT disjointness from R5, R3, and across R6 shards!
    r6_emp = {m: set() for m in (8, 9, 10, 11)}
    r6_live = {m: set() for m in (8, 9, 10, 11)}
    r6_orbs = {m: 0 for m in (8, 9, 10, 11)}
    r6_e57_shards = {}
    tot_r6_nodes = 0; tot_r6_g = 0; tot_r6_max_gd = 0; tot_r6_direct_orbs = 0; tot_r6_direct_cfgs = 0
    for p in sorted(cert_dir.glob("e57_m*_r6_s*.json.gz")):
        d = load_gz(p)
        chk(d["kind"] == "e57_all_state_bundle_zsqrt3", f"bad kind {p.name}")
        m, K = d["m"], d["K"]
        chk(m in (8, 9, 10, 11) and K == 44 // m, f"R6 {p.name} K={K} != T({m})")
        tc = Counter(); scfgs = 0; snd = 0; sng = 0; smgd = 0
        for e in d["entries"]:
            idx = tuple(e["idx"])
            chk(not cab9.issubset(idx), f"R6 Cab9 superset leak in {p.name}: {idx}")
            exp = expand_e57(bperms, [idx])
            chk(len(exp) == e["orbit_size"], f"R6 orbit_size mismatch {p.name} {idx}")
            chk(len(exp & r5_emp[m]) == 0 and len(exp & r5_live[m]) == 0,
                f"OVERLAP R6 vs R5 at m={m}: {idx}")
            chk(len(exp & r6_emp[m]) == 0 and len(exp & r6_live[m]) == 0,
                f"OVERLAP across R6 shards at m={m}: {idx}")
            pt = e["proof"]["type"]
            tc[pt] += 1; scfgs += e["orbit_size"]; r6_orbs[m] += 1
            if pt == "empty_W":
                r6_emp[m] |= exp
            else:
                r6_live[m] |= exp
                if pt == "tree":
                    nd, ng, mgd = count_tree(e["proof"]["tree"])
                    snd += nd; sng += ng; smgd = max(smgd, mgd)
        r6_e57_shards[p.name] = {
            "m": m, "K": K, "orbits": len(d["entries"]), "configs": scfgs,
            "types": dict(sorted(tc.items())), "tree_nodes": snd,
            "G_splits": sng, "max_g_depth": smgd, "gz_bytes": os.path.getsize(p),
        }
        tot_r6_nodes += snd; tot_r6_g += sng; tot_r6_max_gd = max(tot_r6_max_gd, smgd)
        tot_r6_direct_orbs += len(d["entries"]); tot_r6_direct_cfgs += scfgs

    # Exact E57 downward monotonicity (cumulative R5+R6 unrelated AND R3+R5+R6 total!)
    emp_dir_all = {m: r5_emp[m] | r6_emp[m] for m in (8, 9, 10, 11)}
    emp_tot = {11: set(emp_dir_all[11])}
    for m in (10, 9, 8, 7):
        emp_tot[m] = set(emp_dir_all.get(m, set())) | down1(emp_tot[m + 1])
    for m in (9, 10, 11):
        chk(len(emp_tot[m] & r3_by_m[m]) == 0, f"Cab9 claimed empty_W at m={m}")

    # m=8 exact K=5 (min >= 6): R5 + R6 direct + downward W=empty from m=9..11
    m8_r5 = r5_emp[8] | r5_live[8]
    m8_r6 = r6_emp[8] | r6_live[8]
    m8_cum = m8_r5 | m8_r6 | emp_tot[8]
    chk(len(m8_r5 & m8_r6) == 0, "m8 R5/R6 overlap")

    # m=9..11 exact K=4 (min >= 5)
    unrel_min5 = {}
    unrel_min5[11] = emp_tot[11] | r5_live[11] | r6_live[11]
    unrel_min5[10] = emp_tot[10] | r5_live[10] | r6_live[10] | down1(unrel_min5[11])
    unrel_min5[9]  = emp_tot[9]  | r5_live[9]  | r6_live[9]  | down1(unrel_min5[10])

    comb_min5 = {}
    comb_min5[11] = unrel_min5[11] | r3_by_m[11]
    comb_min5[10] = emp_tot[10] | r5_live[10] | r6_live[10] | r3_by_m[10] | down1(comb_min5[11])
    comb_min5[9]  = emp_tot[9]  | r5_live[9]  | r6_live[9]  | r3_by_m[9]  | down1(comb_min5[10])

    # Count distinct G432 orbits covered per m (from tier1 files if present)
    def count_orbs(m, cfg_set):
        tp = R5 / "results" / f"e57_m{m}_tier1_class.jsonl"
        rows = [json.loads(l) for l in open(tp)]
        return sum(1 for r in rows if tuple(r["idx"]) in cfg_set), len(rows)

    e57_cov = {
        "m7_emptyW_bonus": {
            "configs": len(emp_tot[7]), "total": math.comb(22, 7),
            "pct": round(100.0 * len(emp_tot[7]) / math.comb(22, 7), 4),
        },
        "m8_min6": {
            "r5_direct_orbits": r5_orbs[8], "r5_direct_configs": len(m8_r5),
            "r6_direct_orbits": r6_orbs[8], "r6_direct_configs": len(m8_r6),
            "cum_orbits": count_orbs(8, m8_cum)[0], "total_orbits": 1089,
            "cum_configs": len(m8_cum), "total_configs": math.comb(22, 8),
            "pct": round(100.0 * len(m8_cum) / math.comb(22, 8), 4),
            "emptyW_cum_configs": len(emp_tot[8]),
        },
    }
    for m in (9, 10, 11):
        uo, utot = count_orbs(m, unrel_min5[m])
        co_unrel, _ = count_orbs(m, comb_min5[m] - r3_by_m[m])
        tot_binom = math.comb(22, m)
        unrel_binom = tot_binom - len(r3_by_m[m])
        e57_cov[f"m{m}_min5"] = {
            "r5_direct_orbits": r5_orbs[m], "r5_direct_configs": len(r5_emp[m] | r5_live[m]),
            "r6_direct_orbits": r6_orbs[m], "r6_direct_configs": len(r6_emp[m] | r6_live[m]),
            "r5_r6_unrel_orbits": uo, "total_unrel_orbits": utot,
            "r5_r6_unrel_configs": len(unrel_min5[m]), "total_unrel_configs": unrel_binom,
            "r5_r6_unrel_pct": round(100.0 * len(unrel_min5[m]) / unrel_binom, 4),
            "r3_cab9_configs": len(r3_by_m[m]),
            "r3_r5_r6_unrel_orbits_with_r3_down": co_unrel,
            "r3_r5_r6_total_configs": len(comb_min5[m]), "total_configs": tot_binom,
            "r3_r5_r6_total_pct": round(100.0 * len(comb_min5[m]) / tot_binom, 4),
            "emptyW_cum_configs": len(emp_tot[m]),
        }

    # 4. E57 + Titov hybrids (R5 + R6 disjoint union!)
    r5_hyb_d = load_gz(R5 / "certs" / "hybrid_e57_titov_exact.json.gz")
    r5_hyb_seen = set(); hyb_emp = {}; hyb_live = {}; hyb_by_tag_r5 = Counter()
    for e in r5_hyb_d["entries"]:
        bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
        hm = len(bt) + len(tt)
        if 7 <= hm <= 11:
            chk(K == 44 // hm, f"R5 hybrid K={K} != T({hm})")
        exp = expand_hyb(t_group, [(bt, tt)])
        chk(len(exp) == e["orbit_size"] and len(r5_hyb_seen & exp) == 0, "R5 hyb bad/dup")
        r5_hyb_seen |= exp; hyb_by_tag_r5[e["tag"]] += 1
        if e["proof"]["type"] == "empty_W":
            hyb_emp[hm] = hyb_emp.get(hm, set()) | exp
        else:
            hyb_live[hm] = hyb_live.get(hm, set()) | exp

    r6_hyb_seen = set(); r6_hyb_shards = {}; hyb_by_tag_r6 = Counter()
    r6_hyb_orbs = 0; r6_hyb_cfgs = 0
    for p in sorted(cert_dir.glob("hybrid_e57_titov_r6_s*.json.gz")):
        d = load_gz(p)
        chk(d["kind"] == "e57_titov_hybrid_bundle_zsqrt3", f"bad kind {p.name}")
        tc = Counter(); scfgs = 0; snd = 0; sng = 0; smgd = 0
        for e in d["entries"]:
            bt, tt, K = tuple(e["bases"]), tuple(e["titov"]), e["K"]
            hm = len(bt) + len(tt)
            chk(7 <= hm <= 11 and K == 44 // hm, f"R6 hybrid K={K} != T({hm})")
            exp = expand_hyb(t_group, [(bt, tt)])
            chk(len(exp) == e["orbit_size"], f"R6 hyb orbit_size {p.name}")
            chk(len(exp & r5_hyb_seen) == 0, f"OVERLAP R6 vs R5 hybrid: {bt}+{tt}")
            chk(len(exp & r6_hyb_seen) == 0, f"OVERLAP across R6 hybrid shards: {bt}+{tt}")
            r6_hyb_seen |= exp; hyb_by_tag_r6[e["tag"]] += 1
            pt = e["proof"]["type"]; tc[pt] += 1; scfgs += e["orbit_size"]; r6_hyb_orbs += 1
            if pt == "empty_W":
                hyb_emp[hm] = hyb_emp.get(hm, set()) | exp
            else:
                hyb_live[hm] = hyb_live.get(hm, set()) | exp
                if pt == "tree":
                    nd, ng, mgd = count_tree(e["proof"]["tree"])
                    snd += nd; sng += ng; smgd = max(smgd, mgd)
        r6_hyb_shards[p.name] = {
            "orbits": len(d["entries"]), "configs": scfgs, "types": dict(sorted(tc.items())),
            "tree_nodes": snd, "G_splits": sng, "max_g_depth": smgd, "gz_bytes": os.path.getsize(p),
        }
        r6_hyb_cfgs += scfgs
        tot_r6_nodes += snd; tot_r6_g += sng; tot_r6_max_gd = max(tot_r6_max_gd, smgd)
        tot_r6_direct_orbs += len(d["entries"]); tot_r6_direct_cfgs += scfgs

    # Hybrid downward monotonicity (strictly separate mixed vs pure E57 / pure Titov)
    h_emp_tot = {11: set(hyb_emp.get(11, set()))}
    for m in (10, 9, 8, 7):
        h_emp_tot[m] = set(hyb_emp.get(m, set())) | down1_hyb(h_emp_tot[m + 1])
    h_min5 = {}
    h_min5[11] = h_emp_tot[11] | hyb_live.get(11, set())
    h_min5[10] = h_emp_tot[10] | hyb_live.get(10, set()) | down1_hyb(h_min5[11])
    h_min5[9]  = h_emp_tot[9]  | hyb_live.get(9, set())  | down1_hyb(h_min5[10])
    h_rows = [json.loads(l) for l in open(R5 / "results" / "hybrid_e57_titov.jsonl")]
    hyb_tot_by_tag = Counter(r["tag"] for r in h_rows)
    hyb_fam_summary = {
        tag: {"r5": hyb_by_tag_r5[tag], "r6": hyb_by_tag_r6[tag],
              "cum": hyb_by_tag_r5[tag] + hyb_by_tag_r6[tag], "total": hyb_tot_by_tag[tag]}
        for tag in sorted(hyb_tot_by_tag)
    }
    hyb_summary = {
        "r5_direct_orbits": len(r5_hyb_d["entries"]), "r5_direct_configs": len(r5_hyb_seen),
        "r6_direct_orbits": r6_hyb_orbs, "r6_direct_configs": r6_hyb_cfgs,
        "cum_direct_orbits": len(r5_hyb_d["entries"]) + r6_hyb_orbs, "total_orbits": len(h_rows),
        "cum_direct_configs": len(r5_hyb_seen) + r6_hyb_cfgs,
        "total_configs": sum(r["orbit_size"] for r in h_rows),
        "families_100pct_exact": sum(1 for v in hyb_fam_summary.values() if v["cum"] == v["total"]),
        "total_families": len(hyb_fam_summary),
        "downward_mixed_m9to11": sum(1 for m in (9,10,11) for bt, tt in h_min5[m] if bt and tt),
        "downward_mixed_by_m": {str(m): sum(1 for bt, tt in h_min5[m] if bt and tt) for m in (9,10,11)},
        "downward_pure_e57_m9to11": sum(1 for m in (9,10,11) for bt, tt in h_min5[m] if bt and not tt),
        "downward_pure_titov_m9to11": sum(1 for m in (9,10,11) for bt, tt in h_min5[m] if tt and not bt),
        "emptyW_mixed_m7_m8": {str(m): sum(1 for bt, tt in h_emp_tot[m] if bt and tt) for m in (7, 8)},
        "by_family": hyb_fam_summary,
        "shards": r6_hyb_shards,
    }

    # 5. real2 pure-Z bundles (disjoint from R4 cert_real*.json!)
    def canon_r2(idx):
        return min(tuple(sorted(bp[b] for b in idx)) for bp in o3z)
    r4_r2 = set()
    for p in sorted((R4 / "certs").glob("cert_real*.json")):
        d = json.loads(p.read_text(encoding="utf-8"))
        if "idx" in d:
            r4_r2.add(canon_r2(d["idx"]))
    r6_r2_seen = set(); r6_r2_shards = {}; r6_r2_orbs = 0; r6_r2_cfgs = 0; r6_r2_types = Counter()
    for p in sorted(cert_dir.glob("real2_r6_s*.json.gz")):
        d = load_gz(p)
        chk(d["kind"] == "real2_all_state_bundle_z6", f"bad kind {p.name}")
        tc = Counter(); scfgs = 0; snd = 0; sng = 0; smgd = 0
        for e in d["entries"]:
            m, K, idx = e["m"], e["K"], e["idx"]
            chk(7 <= m <= 11 and K == 44 // m, f"real2 {p.name} K={K} != T({m})")
            orb = {tuple(sorted(bp[b] for b in idx)) for bp in o3z}
            chk(len(orb) == e["orbit_size"], f"real2 orbit_size mismatch {idx}")
            co = min(orb)
            chk(co not in r4_r2, f"OVERLAP real2 R6 vs R4: {idx}")
            chk(co not in r6_r2_seen, f"OVERLAP real2 across R6 shards: {idx}")
            r6_r2_seen.add(co)
            pt = e["proof"]["type"]; tc[pt] += 1; r6_r2_types[pt] += 1
            scfgs += len(orb); r6_r2_orbs += 1
            if pt == "tree":
                nd, ng, mgd = count_tree(e["proof"]["tree"])
                snd += nd; sng += ng; smgd = max(smgd, mgd)
        r6_r2_shards[p.name] = {
            "orbits": len(d["entries"]), "o3z_configs": scfgs, "types": dict(sorted(tc.items())),
            "tree_nodes": snd, "G_splits": sng, "max_g_depth": smgd, "gz_bytes": os.path.getsize(p),
        }
        r6_r2_cfgs += scfgs
        tot_r6_nodes += snd; tot_r6_g += sng; tot_r6_max_gd = max(tot_r6_max_gd, smgd)
        tot_r6_direct_orbs += len(d["entries"]); tot_r6_direct_cfgs += scfgs

    # 6. Check numerical receipts if present
    receipts = {}
    pc_p = R6 / "results" / "positive_controls_r6.json"
    if pc_p.exists():
        pc = json.loads(pc_p.read_text(encoding="utf-8"))
        chk(abs(pc["cabello_rev9"]["best_lb"] - 4.0) < 1e-4, "cabello_rev9 LP != 4")
        chk(pc["cabello_rev9"]["comp"] is True and pc["cabello_rev9"]["nw"] == 729, "cabello_rev9 nw != 729")
        chk(pc["titov_rev12_hesse4_demorgan"]["uncovered_tuples"] == 0, "titov_rev12 uncovered != 0")
        chk(pc["titov_rev12_hesse4_demorgan"]["tuples_checked"] == 81, "titov_rev12 tuples != 81")
        chk(pc["titov_rev12_hesse4_demorgan"]["exact_covers_all_4_pow_12_words"] is True, "titov_rev12 flag")
        receipts["positive_controls_r6"] = {
            "cabello_rev9_lb": pc["cabello_rev9"]["best_lb"],
            "titov_rev12_uncov": pc["titov_rev12_hesse4_demorgan"]["uncovered_tuples"],
            "titov_rev12_tuples": pc["titov_rev12_hesse4_demorgan"]["tuples_checked"],
            "real5x11_sub500_lb": pc["real5x11_rev"]["best_lb"],
            "rigorous_farley_mu_cut": pc["rigorous_farley_mu_cut"],
        }
    nm_p = R6 / "results" / "nonmax_hunt_r6.json"
    if nm_p.exists():
        nm = json.loads(nm_p.read_text(encoding="utf-8"))
        chk(len(nm["results"]) == nm["total_configs"], "nonmax_hunt count mismatch")
        chk(sum(1 for r in nm["results"] if r["alarm"]) == nm["alarms"], "nonmax_hunt alarm mismatch")
        chk(sum(r.get("n_states", 0) for r in nm["results"]) == nm["total_verified_W_states_probed"], "states mismatch")
        chk(sum(r.get("n_nonmax", 0) for r in nm["results"]) == nm["total_nonmax_states_probed"], "nonmax mismatch")
        receipts["nonmax_hunt_r6"] = {
            "total_configs": nm["total_configs"],
            "total_verified_W_states_probed": nm["total_verified_W_states_probed"],
            "total_nonmax_states_probed": nm["total_nonmax_states_probed"],
            "alarms": nm["alarms"],
            "counts_by_lib_status": nm["counts_by_lib_status"],
        }

    summary = {
        "r6_cert_files": len(r6_files),
        "r6_total_gz_bytes": tot_r6_bytes,
        "r6_total_gz_mib": round(tot_r6_bytes / (1024 * 1024), 4),
        "r6_max_shard_bytes": max(os.path.getsize(p) for p in r6_files),
        "r6_direct_orbits": tot_r6_direct_orbs,
        "r6_direct_configs": tot_r6_direct_cfgs,
        "r6_total_tree_nodes": tot_r6_nodes,
        "r6_total_G_splits": tot_r6_g,
        "r6_max_g_depth": tot_r6_max_gd,
        "e57_shards": r6_e57_shards,
        "e57_coverage": e57_cov,
        "hybrid_e57_titov": hyb_summary,
        "real2_pure_z": {
            "r4_direct_orbits": len(r4_r2),
            "r6_direct_orbits": r6_r2_orbs,
            "r6_o3z_configs": r6_r2_cfgs,
            "r6_types": dict(sorted(r6_r2_types.items())),
            "shards": r6_r2_shards,
        },
        "receipts": receipts,
    }

    sum_p = R6 / "results" / "reconciliation_summary_r6.json"
    if write_flag:
        sum_p.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"WROTE {sum_p.name} ({time.time()-t0:.2f}s)")
    elif sum_p.exists():
        saved = json.loads(sum_p.read_text(encoding="utf-8"))
        chk(saved == summary, "reconciliation_summary_r6.json MISMATCH vs recomputed summary!")
        print(f"RECONCILE EXACT MATCH {sum_p.name} ({time.time()-t0:.2f}s)")
    else:
        print(f"RECONCILE OK (no summary file yet, pass --write) ({time.time()-t0:.2f}s)")

    print(f"  R6 certs: {len(r6_files)} shards, {tot_r6_bytes:,} B ({summary['r6_total_gz_mib']} MiB <= 250 MiB), "
          f"max_shard={summary['r6_max_shard_bytes']:,} B (<= 10 MiB)")
    print(f"  R6 direct: {tot_r6_direct_orbs} orbs, {tot_r6_direct_cfgs:,} cfgs, "
          f"{tot_r6_nodes:,} tree nodes, {tot_r6_g} G-splits (max_gd={tot_r6_max_gd})")
    print(f"  E57 m=7 emptyW bonus: {e57_cov['m7_emptyW_bonus']['configs']:,}/{e57_cov['m7_emptyW_bonus']['total']:,} ({e57_cov['m7_emptyW_bonus']['pct']}%)")
    print(f"  E57 m=8 min>=6: {e57_cov['m8_min6']['cum_orbits']}/1089 orbs, "
          f"{e57_cov['m8_min6']['cum_configs']:,}/319,770 ({e57_cov['m8_min6']['pct']}%) [R5={r5_orbs[8]}, R6=+{r6_orbs[8]}]")
    for m in (9, 10, 11):
        c = e57_cov[f"m{m}_min5"]
        print(f"  E57 m={m} min>=5: unrel={c['r5_r6_unrel_orbits']}/{c['total_unrel_orbits']} orbs "
              f"({c['r5_r6_unrel_configs']:,}/{c['total_unrel_configs']:,} = {c['r5_r6_unrel_pct']}%), "
              f"w/R3={c['r3_r5_r6_total_configs']:,}/{c['total_configs']:,} ({c['r3_r5_r6_total_pct']}%) [R5={c['r5_direct_orbits']}, R6=+{c['r6_direct_orbits']}]")
    print(f"  Hybrids: {hyb_summary['cum_direct_orbits']}/{hyb_summary['total_orbits']} direct orbs "
          f"({hyb_summary['families_100pct_exact']}/{hyb_summary['total_families']} fams 100%), "
          f"mixed m9..11={hyb_summary['downward_mixed_m9to11']:,}")
    print(f"  real2 pure-Z: R4={len(r4_r2)} + R6={r6_r2_orbs} ({r6_r2_cfgs} O(3,Z) cfgs)")


if __name__ == "__main__":
    main()
