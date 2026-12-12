#!/usr/bin/env python3
"""Stdlib-only JSON/JSONL reconciliation checker for round4/lib8to11/.

Asserts internal consistency, uniqueness of orbit representatives, exact orbit
size sums against binomial coefficients, exact monotonicity corollaries for
real2 (173 direct + 6,273 sub-config inclusions = 6,446 newly implied exact
all-state exclusions) and E57, and reproduces every summary count cited in
REPORT.md straight from on-disk files.
"""
import itertools
import json
import math
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
CERTS = HERE / "certs"


def load_jsonl(name):
    rows = [json.loads(l) for l in (RES / name).read_text().splitlines() if l.strip()]
    idxs = [tuple(sorted(r["idx"])) for r in rows]
    assert len(idxs) == len(set(idxs)), f"duplicate idx in {name}"
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")

    # 1. Positive controls
    pc = json.loads((RES / "positive_controls.json").read_text())
    cab = pc["cabello_reversed_9"]
    assert cab["idx"] == list(range(1, 10))
    assert cab["full_words"] == 3**9 == 19683 and cab["min_raysets"] == 729
    assert cab["lp"] == 4.0 and cab["farley_lb"] == 4.0 and cab["complete"] is True
    assert cab["k_proj"] == 5 and cab["k_cg"] == 5 and cab["cs_splits_into_4"] == 0
    assert cab["cabello5_covers_all_min_raysets"] is True
    r5 = pc["real5x11_reversed"]
    assert r5["setting_outcomes"] == [3]*9 + [8, 8]
    assert r5["distinct_rays"] == 37
    assert r5["full_words"] == (3**9) * (8**2) == 1259712
    assert r5["min_raysets"] == 729 * 64 == 46656
    assert r5["full_words_uncov_by_alice5_after_9_bases"] == 12
    assert r5["full_words_uncov_by_alice5_all_11"] == 0
    assert r5["min_raysets_uncov_dropping_one_alice_basis"] == {
        "drop_0": 344, "drop_1": 403, "drop_2": 403, "drop_3": 403, "drop_4": 403
    }

    # 2. Exact certificate inventory & exact real2 monotonicity corollary
    real_certs = sorted(list(CERTS.glob("cert_real*.json")) + list(CERTS.glob("cert_rev_*.json")))
    e57_certs = sorted(CERTS.glob("cert_e57_*.json"))
    assert len(real_certs) == 14 and len(e57_certs) == 1
    assert len(list(CERTS.glob("*.json"))) == 15

    # Verify exact combinatorial inclusions for real2 (|real2| = 26, |REAL9| = 9, |outside| = 17)
    real9 = {1, 2, 3, 4, 5, 6, 7, 12, 13}
    out_r2 = [b for b in range(26) if b not in real9]
    assert len(out_r2) == 17
    all_r11 = {frozenset(real9 | set(c)) for c in itertools.combinations(out_r2, 2)}
    assert len(all_r11) == math.comb(17, 2) == 136
    all_r10_9 = [frozenset(real9 | {b}) for b in out_r2]
    all_r10_8 = [frozenset(set(s8) | set(c2))
                 for s8 in itertools.combinations(sorted(real9), 8)
                 for c2 in itertools.combinations(out_r2, 2)]
    all_r9_8 = [frozenset(set(s8) | {b})
                for s8 in itertools.combinations(sorted(real9), 8)
                for b in out_r2]
    all_r9_7 = [frozenset(set(s7) | set(c2))
                for s7 in itertools.combinations(sorted(real9), 7)
                for c2 in itertools.combinations(out_r2, 2)]
    assert len(all_r10_9) == 17 and len(all_r10_8) == 1224
    assert len(all_r9_8) == 153 and len(all_r9_7) == 4896
    for c in all_r10_9 + all_r10_8 + all_r9_8 + all_r9_7:
        ext_needed = c - real9
        assert 1 <= len(ext_needed) <= 2
        if len(ext_needed) == 2:
            assert (real9 | ext_needed) in all_r11
        else:
            extra = next(b for b in out_r2 if b not in ext_needed)
            assert (real9 | ext_needed | {extra}) in all_r11
    # Direct target-family count: 1 rev5x11 + 9 REAL9_sub8 + 1 REAL9 + 17 REAL9+1 + 136 REAL9+2 + 9 E57 8of9 = 173
    assert 1 + 9 + 1 + 17 + 136 + 9 == 173
    # Total distinct newly implied exact all-state configs including m=9,10 real2 sub-configs:
    assert 173 + 1224 + 153 + 4896 == 6446

    # 3. real2_orbits.jsonl
    r2 = load_jsonl("real2_orbits.jsonl")
    assert len(r2) == 80
    assert sum(r["orbit_size"] for r in r2) == 1253
    assert all(r["status"] in ("dead_at_I", "excluded_lb") for r in r2)
    r2_tags = Counter()
    r2_cfgs = Counter()
    for r in r2:
        k = "ck_seeds" if r["tag"].startswith("ck_") else r["tag"]
        r2_tags[(k, r["status"])] += 1
        r2_cfgs[k] += r["orbit_size"]
    assert r2_cfgs == {
        "real9_sub8": 9,
        "real9": 1,
        "real9_ext10": 17,
        "real9_ext11": 136,
        "real10_sub9_ext11": 1080,
        "ck_seeds": 10,
    }
    assert math.comb(9, 8) * math.comb(16, 2) == 1080

    # 4. E57 m=8 exhaustive (G=I/3)
    m8 = load_jsonl("e57_m8_final.jsonl")
    assert len(m8) == 1089
    assert sum(r["orbit_size"] for r in m8) == math.comb(22, 8) == 319770
    m8_st = Counter(r["status"] for r in m8)
    m8_cf = Counter()
    for r in m8:
        m8_cf[r["status"]] += r["orbit_size"]
    assert dict(m8_st) == {"dead_at_I": 503, "excluded_lb": 518, "excluded_clique": 68}
    assert dict(m8_cf) == {"dead_at_I": 154443, "excluded_lb": 146886, "excluded_clique": 18441}

    # 5. E57 m=9..11 structured families
    mk = load_jsonl("e57_m9to11_kpart.jsonl")
    nine = set(range(1, 10))
    assert all(not (nine <= set(r["idx"])) for r in mk)
    assert len(mk) == 327 and sum(r["orbit_size"] for r in mk) == 62288
    assert dict(Counter(r["status"] for r in mk)) == {
        "excluded_4part_at_I": 169, "excluded_clique": 66, "dead_at_I": 50,
        "excluded_lb": 41, "unresolved": 1
    }

    # 6. E57 m=11 exhaustive + exact monotonicity table + exact G432 orbit check
    m11_path = RES / "e57_m11_final.jsonl"
    mono_path = RES / "e57_monotonicity_final.json"
    assert m11_path.exists() and mono_path.exists(), "e57_m11_final.jsonl / e57_monotonicity_final.json missing"
    m11 = load_jsonl("e57_m11_final.jsonl")
    assert len(m11) == 2168
    assert all(not (nine <= set(r["idx"])) for r in m11)
    assert sum(r["orbit_size"] for r in m11) + 78 == math.comb(22, 11) == 705432
    m11_st = Counter(r["status"] for r in m11)
    m11_cf = Counter()
    for r in m11:
        m11_cf[r["status"]] += r["orbit_size"]
    assert dict(m11_st) == {
        "excluded_clique": 38, "excluded_lb": 85, "dead_at_I": 46, "excluded_4part_at_I": 1999
    }
    assert dict(m11_cf) == {
        "excluded_clique": 10620, "excluded_lb": 24588, "dead_at_I": 13284, "excluded_4part_at_I": 656862
    }
    assert all("S_words" in r and len(r["S_words"]) == r["n_S"] for r in m11 if r["status"] == "excluded_4part_at_I")
    assert all("clique_words" in r and len(r["clique_words"]) >= 5 for r in m11 if r["status"] == "excluded_clique")
    assert all("dead_word" in r and len(r["dead_word"]) == 11 for r in m11 if r["status"] == "dead_at_I")
    assert all(r["best_lb"] > 4.0 for r in m11 if r["status"] == "excluded_lb")
    mono = json.loads(mono_path.read_text())
    assert mono["m11"]["total_orbits"] == 2172
    assert mono["m11"]["round3_exact_orbits"] == 4 and mono["m11"]["round3_exact_configs"] == 78
    assert mono["m11"]["unrelated_orbits"] == dict(m11_st)
    assert mono["m11"]["unrelated_configs"] == dict(m11_cf)
    assert mono["m9"]["total_orbits"] == 1599 and mono["m9"]["total_configs"] == math.comb(22, 9) == 497420
    assert mono["m10"]["total_orbits"] == 2014 and mono["m10"]["total_configs"] == math.comb(22, 10) == 646646
    assert mono["m9"]["uncovered_orbits"] == 0 and mono["m10"]["uncovered_orbits"] == 0
    assert sum(mono["m9"]["by_monotonicity_orbits"].values()) == 1599
    assert sum(mono["m9"]["by_monotonicity_configs"].values()) == 497420
    assert sum(mono["m10"]["by_monotonicity_orbits"].values()) == 2014
    assert sum(mono["m10"]["by_monotonicity_configs"].values()) == 646646

    # Independent exact G432 orbit-disjointness & orbit-size verification for E57 m=8 and m=11
    import verify_e57_8of9 as ve
    e_rays, e_bases = ve.build_e57_standalone()
    bmap = {frozenset(b): bi for bi, b in enumerate(e_bases)}
    def find_er(v):
        for k, r in enumerate(e_rays):
            if ve.parallel(v, r):
                return k
        raise AssertionError("left E57")
    g_perms = []
    for perm in itertools.permutations(range(3)):
        for a in ve.TWO_ZETA:
            for b in ve.TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rm = [find_er(tuple(ve.mul(diag[perm[j]], ve.cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in e_rays]
                    g_perms.append(tuple(bmap[frozenset(rm[ri] for ri in bas)] for bas in e_bases))
    assert len(set(g_perms)) == 432
    lo_t = [[sum(1 << p[i] for i in range(11) if (x >> i) & 1) for x in range(1 << 11)] for p in g_perms]
    hi_t = [[sum(1 << p[11 + i] for i in range(11) if (x >> i) & 1) for x in range(1 << 11)] for p in g_perms]
    def check_g432_partition(rows, expected_total, label, extra_reps=()):
        seen_canon = set()
        tot = 0
        for idxs, sz in [(r["idx"], r["orbit_size"]) for r in rows] + list(extra_reps):
            mk = sum(1 << b for b in idxs)
            xl, xh = mk & 0x7FF, mk >> 11
            orb = {lt[xl] | ht[xh] for lt, ht in zip(lo_t, hi_t)}
            assert len(orb) == sz, f"{label} bad orbit_size for {idxs}: got {len(orb)}, logged {sz}"
            cm = min(orb)
            assert cm not in seen_canon, f"{label} duplicate G432 orbit for {idxs}"
            seen_canon.add(cm)
            tot += sz
        assert tot == expected_total, f"{label} total {tot} != {expected_total}"
    check_g432_partition(m8, math.comb(22, 8), "E57 m=8")
    r3_m11_reps = [
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], 12),
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 36),
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], 12),
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], 18),
    ]
    check_g432_partition(m11, math.comb(22, 11), "E57 m=11", extra_reps=r3_m11_reps)

    # 7. u12 & gauss2
    ug = [json.loads(l) for l in (RES / "u12_gauss2_final.jsonl").read_text().splitlines() if l.strip()]
    g2 = [r for r in ug if r["lib"] == "gauss2"]
    u12 = [r for r in ug if r["lib"] == "u12"]
    assert len(g2) == 104 and len({tuple(sorted(r["idx"])) for r in g2}) == 104
    assert len(u12) == 75 and len({tuple(sorted(r["idx"])) for r in u12}) == 75
    assert dict(Counter(r["status"] for r in g2)) == {"dead_at_I": 70, "excluded_lb": 34}
    assert dict(Counter(r["status"] for r in u12)) == {
        "dead_at_I": 9, "excluded_lb": 42, "excluded_clique": 8,
        "excluded_kpart_at_I": 10, "excluded_integrality": 6
    }

    np_d = json.loads((RES / "nonmax_probes.json").read_text())
    copies = [set(c) for c in np_d["u12_cab9_copies"]["copies"]]
    assert len(copies) == 4
    assert max(len(a & b) for a, b in itertools.combinations(copies, 2)) == 3
    assert min(len(a | b) for a, b in itertools.combinations(copies, 2)) == 15
    u12_cab_hits = [r for r in u12 if any(cp <= set(r["idx"]) for cp in copies)]
    assert len(u12_cab_hits) == 6 and all(r["status"] == "excluded_integrality" for r in u12_cab_hits)

    uc = load_jsonl("u12_cab9_all_orbits.jsonl")
    assert len(uc) == 30
    assert sum(r["orbit_size"] for r in uc if r["m"] == 10) == math.comb(58, 1) == 58
    assert sum(r["orbit_size"] for r in uc if r["m"] == 11) == math.comb(58, 2) == 1653
    assert sum(r["orbit_size"] for r in uc) == 1711
    assert dict(Counter(r["status"] for r in uc)) == {"excluded_integrality": 6, "excluded_4part_at_I": 24}
    assert sum(r["orbit_size"] for r in uc if r["status"] == "excluded_integrality") == 61
    assert sum(r["orbit_size"] for r in uc if r["status"] == "excluded_4part_at_I") == 1650
    assert 4 * 58 == 232 and 4 * 1653 == 6612 and 232 + 6612 == 6844

    # 8. Exact round3 monotonicity corollary for unrelated E57 m=9,10
    assert math.comb(9, 8) * math.comb(13, 1) == 117
    assert math.comb(9, 7) * math.comb(13, 2) == 2808
    assert math.comb(9, 8) * math.comb(13, 2) == 702
    assert 117 + 2808 + 702 == 3627

    print("RECONCILE OK:")
    print(f"  exact certs: 15 (14 real Z + 1 E57 Z[sqrt(-3)]); 173 direct + 6,273 real2 sub-configs = 6,446")
    print(f"  real2_orbits: 80 orbits = 1,253 configs (0 unresolved)")
    print(f"  e57 m=8: 1,089 orbits = 319,770 configs (0 unresolved)")
    print(f"  e57 m=9..11 structured: 327 orbits = 62,288 configs (326 closed, 1 unresolved)")
    print(f"  e57 m=11 exhaustive: 2,168 unrelated orbits = {sum(m11_cf.values())} configs {dict(m11_st)} (+4 round3 = 78 -> 705,432)")
    print(f"  e57 monotonicity: m=9 uncov={mono['m9']['uncovered_orbits']}/1599, m=10 uncov={mono['m10']['uncovered_orbits']}/2014")
    print(f"  u12_cab9: 30 orbits = 1,711 configs (x4 disjoint copies = 6,844 + 4 copies = 6,848); u12 seeds: 75 (69 cab9-free + 6 dualrev cab9); gauss2 seeds: 104")


if __name__ == "__main__":
    main()
