#!/usr/bin/env python3
"""Deliverable 4: High-value 8-, 9-, 10-, and 11-basis configurations in u12
(183 rays, 67 bases) and gauss2 (151 rays, 75 bases), screened at G = I/3
against T(m) = floor(44/m) arbitrary opposing POVMs (with complementary
slackness + split extension whenever complete LP == T(m)).

Seed families:
  u12:
    - U1: ALL non-E57 10-basis extensions of Cabello's NINE inside u12
          (orbit-reduced under Stab_{G1728}(NINE), so covering all 58 extensions!)
    - U2: Non-E57 11-basis extensions of Cabello's NINE inside u12
          (all pairs of the 9 non-E57 axis-sharing bases, plus axis+0, axis+Fourier,
           and diverse Fourier+Fourier pairs, orbit-reduced under Stab(NINE))
    - U3: Mixed (non-Cabello) high-incidence axis-sharing configs (m = 8, 9, 10, 11)
    - U4: Extensions of complete 4-MUB sets (from review/results/w4_u12.jsonl) +
          unions of two 4-MUB sets + round2 surviving 6-basis u12 seeds + dual-reversed
          high-covering bases
  gauss2:
    - G1: High-incidence axis-sharing configs (m = 8, 9, 10, 11)
    - G2: Dense shared-ray basis graph subgraphs (m = 8, 9, 10, 11)
    - G3: Extensions of lowest-LP 5-basis gauss2 near-misses (from round2/anystate)
    - G4: Dual-reversed configs (8..11 gauss2 bases maximally excluding words of top
          low-LP 5-basis gauss2 near-misses, analogous to Cabello's 9 and REAL9)
    - G5: Maximal-orthogonality cross-incidence greedy configs (m = 8, 9, 10, 11)

Everything here is NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import itertools
import json
import os
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
from cover import maximal_masks  # noqa: E402


def canon_key(v):
    v = np.asarray(v, dtype=complex)
    for z in v:
        if abs(z) > 1e-7:
            v = v / z
            break
    v = v / np.linalg.norm(v)
    return tuple(np.round(v.real, 6).tolist() + np.round(v.imag, 6).tolist())


def classify_bases(rays, bases):
    """Partition bases into std ([0]), axis-sharing by axis (0,1,2), and full/other."""
    std = []
    by_axis = {0: [], 1: [], 2: []}
    other = []
    for bi, b in enumerate(bases):
        wts = [int(np.sum(np.abs(rays[r]) > 1e-7)) for r in b]
        sw = sorted(wts)
        if sw == [1, 1, 1]:
            std.append(bi)
        elif sw == [1, 2, 2]:
            ax_r = b[wts.index(1)]
            ax = int(np.argmax(np.abs(rays[ax_r])))
            by_axis[ax].append(bi)
        else:
            other.append(bi)
    return std, by_axis, other


def u12_monomial_group(rays, bases):
    rk = {canon_key(r): i for i, r in enumerate(rays)}
    bk = {frozenset(b): i for i, b in enumerate(bases)}
    z12 = [np.exp(2j * np.pi * k / 12) for k in range(12)]
    perms = set()
    for p in itertools.permutations(range(3)):
        P = np.eye(3)[list(p)]
        for a in z12:
            for b in z12:
                U = P @ np.diag([1, a, b])
                for cj in (False, True):
                    try:
                        bp = tuple(bk[frozenset(rk[canon_key(U @ (rays[r].conj() if cj else rays[r]))] for r in bas)] for bas in bases)
                    except KeyError:
                        continue
                    perms.add(bp)
    return sorted(perms)


def orbits_of(subsets, perms):
    seen = set()
    out = []
    for s in subsets:
        ts = tuple(sorted(s))
        if ts in seen:
            continue
        orb = {tuple(sorted(bp[b] for b in ts)) for bp in perms}
        seen |= orb
        out.append((min(orb), len(orb)))
    out.sort()
    return out


def build_u12_jobs():
    rays, bases = E.load_lib("u12")
    rays_e, bases_e = E.load_lib("e57")
    rk_u = {canon_key(r): i for i, r in enumerate(rays)}
    bk_u = {frozenset(b): i for i, b in enumerate(bases)}
    e57_in_u12 = [bk_u[frozenset(rk_u[canon_key(rays_e[r])] for r in bas)] for bas in bases_e]
    e57_set = set(e57_in_u12)
    cab9 = sorted(e57_in_u12[1:10])
    cab9_set = set(cab9)
    std_b = e57_in_u12[0]
    std, by_axis, other = classify_bases(rays, bases)
    all_axis = sorted(by_axis[0] + by_axis[1] + by_axis[2])
    non_e57_axis = [b for b in all_axis if b not in cab9_set]
    e57_four = sorted(e57_in_u12[10:22])
    non_e57_four = [b for b in other if b not in e57_set]

    print(f"u12: std={std}, axis_counts={[len(by_axis[k]) for k in range(3)]}, "
          f"cab9={cab9}, non_e57_axis={len(non_e57_axis)}, e57_four={len(e57_four)}, non_e57_four={len(non_e57_four)}", flush=True)

    g1728 = u12_monomial_group(rays, bases)
    stab9 = [bp for bp in g1728 if {bp[b] for b in cab9} == cab9_set]
    print(f"u12: |G_mono|={len(g1728)}, |Stab(cab9)|={len(stab9)}", flush=True)

    jobs = []
    seen_idx = set()
    def add_job(tag, idx, orb_sz, secs=45.0, full_close=False):
        t = tuple(sorted(idx))
        if t in seen_idx:
            return
        seen_idx.add(t)
        m = len(t)
        tgt = 44 // m
        jobs.append(("u12", tag, t, orb_sz, tgt, secs, full_close))

    # U1: ALL 58 ten-basis extensions of Cabello's NINE inside u12 (orbit-reduced under stab9!)
    ext10_all = [cab9 + [b] for b in range(len(bases)) if b not in cab9_set]
    o_u1 = orbits_of(ext10_all, stab9)
    print(f"  U1 (NINE + 1 in u12): {len(o_u1)} orbits covering {sum(s for _, s in o_u1)} / 58 extensions", flush=True)
    for rep, sz in o_u1:
        extra = [b for b in rep if b not in cab9_set][0]
        is_e57 = extra in e57_set
        add_job("u12_cab9_ext10_e57" if is_e57 else "u12_cab9_ext10_new", rep, sz, secs=60.0, full_close=True)

    # U2: Eleven-basis extensions of Cabello's NINE inside u12 using non-E57 bases
    #  - all pairs of non_e57_axis (36 pairs)
    #  - (std, non_e57_axis) (9 pairs)
    #  - (std, non_e57_four) (36 pairs)
    #  - (non_e57_axis, e57_four) (108 pairs)
    #  - (non_e57_axis, non_e57_four) (324 pairs -> sample orbits)
    #  - (e57_four, non_e57_four) (432 pairs -> sample orbits)
    #  - (non_e57_four, non_e57_four) (630 pairs -> sample orbits)
    u2_aa = orbits_of([cab9 + list(c) for c in itertools.combinations(non_e57_axis, 2)], stab9)
    u2_0a = orbits_of([cab9 + [std_b, b] for b in non_e57_axis], stab9)
    u2_0f = orbits_of([cab9 + [std_b, b] for b in non_e57_four], stab9)
    u2_af_e = orbits_of([cab9 + [a, f] for a in non_e57_axis for f in e57_four], stab9)
    u2_af_n = orbits_of([cab9 + [a, f] for a in non_e57_axis for f in non_e57_four], stab9)
    u2_ff_en = orbits_of([cab9 + [f1, f2] for f1 in e57_four for f2 in non_e57_four], stab9)
    u2_ff_nn = orbits_of([cab9 + list(c) for c in itertools.combinations(non_e57_four, 2)], stab9)
    print(f"  U2 orbit counts: aa={len(u2_aa)}, 0a={len(u2_0a)}, 0f={len(u2_0f)}, af_e={len(u2_af_e)}, af_n={len(u2_af_n)}, ff_en={len(u2_ff_en)}, ff_nn={len(u2_ff_nn)}", flush=True)
    for rep, sz in u2_aa:
        add_job("u12_cab9_ext11_aa", rep, sz, secs=60.0, full_close=True)
    for rep, sz in u2_0a:
        add_job("u12_cab9_ext11_0a", rep, sz, secs=60.0, full_close=True)
    for rep, sz in u2_0f:
        add_job("u12_cab9_ext11_0f", rep, sz, secs=60.0, full_close=True)
    for rep, sz in u2_af_e:
        add_job("u12_cab9_ext11_afe", rep, sz, secs=50.0, full_close=False)
    for rep, sz in u2_af_n[:8]:
        add_job("u12_cab9_ext11_afn", rep, sz, secs=40.0, full_close=False)
    for rep, sz in u2_ff_en[:8]:
        add_job("u12_cab9_ext11_ffen", rep, sz, secs=40.0, full_close=False)
    for rep, sz in u2_ff_nn[:8]:
        add_job("u12_cab9_ext11_ffnn", rep, sz, secs=40.0, full_close=False)

    # U3: Non-Cabello mixed axis-sharing configs (m = 8, 9, 10, 11)
    a0e = [b for b in by_axis[0] if b in cab9_set]
    a0n = [b for b in by_axis[0] if b not in cab9_set]
    a1e = [b for b in by_axis[1] if b in cab9_set]
    a1n = [b for b in by_axis[1] if b not in cab9_set]
    a2e = [b for b in by_axis[2] if b in cab9_set]
    a2n = [b for b in by_axis[2] if b not in cab9_set]
    mixed_seeds = [
        ("u12_axis_m8", a0e[:2] + a0n[:1] + a1e[:2] + a1n[:1] + a2e[:2]),
        ("u12_axis_m8", a0e + a1e + a2n[:2]),
        ("u12_axis_m8", [std_b] + a0e[:2] + a0n[:1] + a1e[:2] + a2e[:2]),
        ("u12_axis_m8", a0e[:2] + a0n[:2] + a1e[:2] + a1n[:2]),
        ("u12_axis_m9", a0e[:2] + a0n[:1] + a1e[:2] + a1n[:1] + a2e[:2] + a2n[:1]),
        ("u12_axis_m9", a0e + a1e + a2e[:2] + a2n[:1]),
        ("u12_axis_m9", a0e + a1e + a2n),
        ("u12_axis_m9", a0e[:2] + a0n[:2] + a1e[:2] + a1n[:1] + a2e[:2]),
        ("u12_axis_m9", [std_b] + a0e[:2] + a0n[:1] + a1e[:2] + a1n[:1] + a2e[:2]),
        ("u12_axis_m10", a0e[:2] + a0n[:2] + a1e[:2] + a1n[:1] + a2e[:2] + a2n[:1]),
        ("u12_axis_m10", a0e + a0n[:1] + a1e + a1n[:1] + a2e[:2]),
        ("u12_axis_m10", [std_b] + a0e[:2] + a0n[:1] + a1e[:2] + a1n[:1] + a2e[:2] + a2n[:1]),
        ("u12_axis_m10", [std_b] + a0e + a1e + a2n),
        ("u12_axis_m11", a0e[:2] + a0n[:2] + a1e[:2] + a1n[:2] + a2e[:2] + a2n[:1]),
        ("u12_axis_m11", a0e + a0n[:2] + a1e + a2e[:2] + a2n[:1]),
        ("u12_axis_m11", a0e + a0n + a1e + a2e[:2]),
        ("u12_axis_m11", [std_b] + a0e[:2] + a0n[:2] + a1e[:2] + a1n[:1] + a2e[:2] + a2n[:1]),
        ("u12_axis_m11", [std_b] + a0e + a0n[:1] + a1e + a1n[:1] + a2n[:2]),
    ]
    for tag, idx in mixed_seeds:
        add_job(tag, idx, 1, secs=35.0)

    # U4: Extensions of 4-MUBs in u12 + union of two 4-MUBs + round2 6-basis seeds!
    mub_recs = [json.loads(l)["idx"] for l in open(os.path.join(ROOT, "review", "results", "w4_u12.jsonl"))]
    m0 = mub_recs[0]  # [0, 19, 23, 27]
    # Pick non-overlapping 4-MUB partners (different phase cosets)
    m_partners = [mub_recs[1], mub_recs[4], mub_recs[5], mub_recs[8], mub_recs[12]]
    for pi, mp in enumerate(m_partners[:3]):
        u7 = sorted(set(m0) | set(mp))  # size 7 (shares basis 0)
        assert len(u7) == 7
        add_job("u12_2mub_ext8", u7 + [a0e[0]], 1, secs=30.0)
        add_job("u12_2mub_ext8", u7 + [a0n[0]], 1, secs=30.0)
        add_job("u12_2mub_ext9", u7 + [a0e[0], a1e[0]], 1, secs=30.0)
        add_job("u12_2mub_ext10", u7 + [a0e[0], a1e[0], a2e[0]], 1, secs=30.0)
        add_job("u12_2mub_ext10", sorted(set(u7) | set(m_partners[(pi + 1) % len(m_partners)])), 1, secs=30.0)
        add_job("u12_2mub_ext11", u7 + [a0e[0], a0n[0], a1e[0], a2e[0]], 1, secs=30.0)
    # Single MUB4 + 4..7 axis-sharing bases
    add_job("u12_mub_axis8", m0 + [a0e[0], a1e[0], a2e[0], a0e[1]], 1, secs=30.0)
    add_job("u12_mub_axis8", m0 + [a0e[0], a0n[0], a1e[0], a2e[0]], 1, secs=30.0)
    add_job("u12_mub_axis9", m0 + [a0e[0], a0e[1], a1e[0], a1e[1], a2e[0]], 1, secs=30.0)
    add_job("u12_mub_axis10", m0 + [a0e[0], a0e[1], a1e[0], a1e[1], a2e[0], a2e[1]], 1, secs=30.0)
    add_job("u12_mub_axis10", m0 + a0e + a1e, 1, secs=30.0)
    add_job("u12_mub_axis11", m0 + a0e + a1e + [a2e[0]], 1, secs=30.0)
    add_job("u12_mub_axis11", m0 + a0e + a1e + [a2n[0]], 1, secs=30.0)
    # Round2 6-basis u12 seeds extended to 8..11
    r2_u12 = [
        [0, 1, 19, 25, 43, 49],
        [0, 1, 31, 37, 59, 65],
        [0, 19, 20, 25, 47, 53],
        [0, 19, 21, 26, 43, 53],
        [0, 19, 22, 25, 47, 53],
    ]
    # Also compute orthogonality matrix between u12 bases (number of orthogonal ray pairs)
    R = np.array(rays, dtype=complex)
    rm_orth = np.abs(R.conj() @ R.T) < 1e-9
    for seed6 in r2_u12:
        rem = [b for b in range(len(bases)) if b not in seed6]
        # pick bases with highest cross-orthogonality to seed6
        s_rays = [r for b in seed6 for r in bases[b]]
        rem.sort(key=lambda b: -sum(int(rm_orth[r, sr]) for r in bases[b] for sr in s_rays))
        for m in (8, 9, 10, 11):
            add_job(f"u12_r2seed_m{m}", seed6 + rem[:m - 6], 1, secs=30.0)
        # Dual-reversed: pick top m bases maximally orthogonal to seed6 (disjoint from seed6)
        for m in (8, 9, 10, 11):
            add_job(f"u12_dualrev_m{m}", rem[:m], 1, secs=30.0)

    return jobs


def build_gauss2_jobs():
    rays, bases = E.load_lib("gauss2")
    std, by_axis, other = classify_bases(rays, bases)
    rdeg = Counter(r for b in bases for r in b)
    print(f"gauss2: {len(rays)} rays, {len(bases)} bases, std={std}, axis_counts={[len(by_axis[k]) for k in range(3)]}, other={len(other)}", flush=True)
    print(f"  gauss2 ray deg hist: {sorted(Counter(rdeg.values()).items())}", flush=True)

    # Basis-basis shared ray matrix & cross-orthogonality matrix
    nb = len(bases)
    bsets = [set(b) for b in bases]
    R = np.array(rays, dtype=complex)
    rm_orth = np.abs(R.conj() @ R.T) < 1e-9
    share = np.array([[len(bsets[i] & bsets[j]) if i != j else 0 for j in range(nb)] for i in range(nb)])
    cross = np.array([[sum(int(rm_orth[r1, r2]) for r1 in bases[i] for r2 in bases[j]) if i != j else 0 for j in range(nb)] for i in range(nb)])

    jobs = []
    seen = set()
    def add_job(tag, idx, secs=30.0):
        t = tuple(sorted(idx))
        if t in seen:
            return
        seen.add(t)
        m = len(t)
        jobs.append(("gauss2", tag, t, 1, 44 // m, secs, False))

    # G1: Axis-sharing configs in gauss2 (identify gauss {1,i} vs {1+-i} vs {1+-2i}? check!)
    std_b = std[0]
    ax0, ax1, ax2 = by_axis[0], by_axis[1], by_axis[2]
    # Sub-classify axis bases by support norm^2 of non-axis ray
    def ax_type(bi):
        for r in bases[bi]:
            nz = [abs(x) for x in rays[r] if abs(x) > 1e-7]
            if len(nz) == 2:
                rat = max(nz) / min(nz)
                return round(rat * rat, 2)
        return 0
    print(f"  gauss2 ax0 types: {Counter(ax_type(b) for b in ax0)}", flush=True)
    ax_eq = [[b for b in by_axis[k] if ax_type(b) < 1.5] for k in range(3)]  # |c1|=|c2| (gauss: {1, i})
    ax_sq2 = [[b for b in by_axis[k] if ax_type(b) >= 1.5] for k in range(3)]  # |c1/c2|^2 = 2 (1+-i)
    print(f"  gauss2 ax_eq={[len(x) for x in ax_eq]}, ax_sq2={[len(x) for x in ax_sq2]}", flush=True)

    # Pure equal-mod (gauss: 6 bases) + sq2 bases (balanced across 3 axes!)
    g6 = ax_eq[0] + ax_eq[1] + ax_eq[2]  # size 6 (2 per axis)
    rng = random.Random(123)
    if len(g6) == 6 and all(len(x) >= 2 for x in ax_sq2):
        # 3+3+2, 3+3+3, 4+3+3, 4+4+3 balanced combos
        add_job("g2_axis_m8", g6 + [ax_sq2[0][0], ax_sq2[1][0]])
        add_job("g2_axis_m8", [std_b] + g6 + [ax_sq2[0][0]])
        add_job("g2_axis_m8", ax_sq2[0][:3] + ax_sq2[1][:3] + ax_sq2[2][:2])
        for s0 in (0, 1):
            for s1 in (0, 1):
                add_job("g2_axis_m9", g6 + [ax_sq2[0][s0], ax_sq2[1][s1], ax_sq2[2][0]])
        add_job("g2_axis_m9", ax_sq2[0][:3] + ax_sq2[1][:3] + ax_sq2[2][:3])
        add_job("g2_axis_m9", [std_b] + g6 + [ax_sq2[0][0], ax_sq2[1][0]])
        add_job("g2_axis_m10", [std_b] + g6 + [ax_sq2[0][0], ax_sq2[1][0], ax_sq2[2][0]])
        add_job("g2_axis_m10", g6 + ax_sq2[0][:2] + [ax_sq2[1][0], ax_sq2[2][0]])
        add_job("g2_axis_m10", ax_sq2[0][:4] + ax_sq2[1][:3] + ax_sq2[2][:3])
        add_job("g2_axis_m11", [std_b] + g6 + ax_sq2[0][:2] + [ax_sq2[1][0], ax_sq2[2][0]])
        add_job("g2_axis_m11", g6 + ax_sq2[0][:2] + ax_sq2[1][:2] + [ax_sq2[2][0]])
        add_job("g2_axis_m11", ax_sq2[0][:4] + ax_sq2[1][:4] + ax_sq2[2][:3])
        add_job("g2_axis_m11", [ax_eq[0][0], ax_eq[1][0], ax_eq[2][0]] + ax_sq2[0][:3] + ax_sq2[1][:3] + ax_sq2[2][:2])
    # Random balanced axis-sharing samples
    for m in (8, 9, 10, 11):
        for _ in range(4):
            k0 = m // 3 + (1 if m % 3 >= 1 else 0)
            k1 = m // 3 + (1 if m % 3 >= 2 else 0)
            k2 = m // 3
            idx = rng.sample(ax0, k0) + rng.sample(ax1, k1) + rng.sample(ax2, k2)
            add_job(f"g2_axis_rand_m{m}", idx)

    # G2: Greedy densest shared-ray subgraphs (maximizing shared rays -> fewest minimal ray sets!)
    b_deg_share = np.sum(share, axis=1)
    top_starts = np.argsort(-b_deg_share)[:12].tolist()
    for s in top_starts[:6]:
        cur = [s]
        for _ in range(10):
            rem = [b for b in range(nb) if b not in cur]
            rem.sort(key=lambda b: (-int(np.sum(share[b, cur])), -int(np.sum(cross[b, cur])), b))
            cur.append(rem[0])
            if len(cur) in (8, 9, 10, 11):
                add_job(f"g2_dense_share_m{len(cur)}", cur)

    # Non-axis dense shared-ray subgraphs (Peres-like complex KS cores inside gauss2!)
    other_starts = sorted(other, key=lambda b: (-int(np.sum(share[b, other])), -int(np.sum(cross[b, other]))))[:6]
    for s in other_starts[:4]:
        cur = [s]
        for _ in range(10):
            rem = [b for b in other if b not in cur]
            rem.sort(key=lambda b: (-int(np.sum(share[b, cur])), -int(np.sum(cross[b, cur])), b))
            cur.append(rem[0])
            if len(cur) in (8, 9, 10, 11):
                add_job(f"g2_nonaxis_dense_m{len(cur)}", cur)

    # G3 & G4: Lowest-LP 5-basis gauss2 near-misses from round2/anystate/results/jobs.json
    jobs_path = os.path.join(ROOT, "round2", "anystate", "results", "jobs.json")
    g2_seeds5 = []
    if os.path.exists(jobs_path):
        jdata = json.loads(open(jobs_path).read())
        items = jdata if isinstance(jdata, list) else jdata.get("jobs", [])
        for it in items:
            if isinstance(it, dict) and it.get("lib") == "gauss2" and len(it.get("idx", [])) == 5:
                g2_seeds5.append((it.get("lp", 99.0), it["idx"]))
        g2_seeds5.sort()
    print(f"  Loaded {len(g2_seeds5)} gauss2 5-basis near-misses from jobs.json (top lp={[round(x[0],2) for x in g2_seeds5[:6]]})", flush=True)
    for lp_val, s5 in g2_seeds5[:8]:
        rem = [b for b in range(nb) if b not in s5]
        # Rank remaining bases by cross-orthogonality to s5 (dual-reversal!)
        rem_orth = sorted(rem, key=lambda b: (-int(np.sum(cross[b, s5])), -int(np.sum(share[b, s5])), b))
        for m in (8, 9, 10, 11):
            add_job(f"g2_dualrev_m{m}", rem_orth[:m])
        # Also extend s5 itself by highest share+cross bases
        rem_ext = sorted(rem, key=lambda b: (-int(np.sum(share[b, s5]) * 2 + np.sum(cross[b, s5])), b))
        for m in (8, 9, 10, 11):
            add_job(f"g2_near5_ext_m{m}", s5 + rem_ext[:m - 5])

    # G5: Gauss (0,+-1,+-i) 7 bases + top cross-incidence gauss2 bases
    gauss_all = [std_b] + g6
    rem_g = [b for b in range(nb) if b not in gauss_all]
    rem_g.sort(key=lambda b: (-int(np.sum(cross[b, gauss_all]) + 2 * np.sum(share[b, gauss_all])), b))
    for m in (8, 9, 10, 11):
        add_job(f"g2_gauss7_ext_m{m}", gauss_all + rem_g[:m - 7])

    return jobs


def eval_job(args):
    lib, tag, idx, orb_sz, target, secs, full_close = args
    t0 = time.time()
    rays, bases = E.load_lib(lib)
    used = sorted({r for b in idx for r in bases[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [rays[r] for r in used]
    sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]

    gens = E.build_generators(rvecs, tol=1e-9)
    # Tier 1: if full_close and total <= 4000, run full MinConfig; else sample 300 first
    masks_all, total = E.compute_minimal_rayset_masks(sridx, max_total=4500 if full_close else 1200)
    if masks_all is not None and (full_close or total <= 800):
        MC = E.MinConfig(rvecs, sridx, rset_masks=masks_all, is_complete=True, precomp_gens=gens)
        used_sub = False
    else:
        n_s = 320 if not full_close else 900
        masks_s, total, comp = E.sample_minimal_rayset_masks(sridx, n_s, seed=42, include_smallest=True)
        MC = E.MinConfig(rvecs, sridx, rset_masks=masks_s, is_complete=comp, precomp_gens=gens)
        used_sub = not comp
    MC.total_min_raysets = total
    cone = E.FastCone(MC, G=np.eye(3))

    small_ord = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    for wi in small_ord[:min(100, MC.nw)]:
        if not cone.in_K(MC.rset_masks[wi]):
            return {
                "lib": lib, "tag": tag, "idx": list(idx), "m": len(idx),
                "orbit_size": orb_sz, "target": target, "total_min_raysets": total,
                "nr": len(used), "nl": MC.nl, "nw_tested": MC.nw, "subset": used_sub,
                "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)),
                "sec": round(time.time() - t0, 2),
            }

    pm = MC.proj_masks(include_type_iii=(MC.nl <= 110))
    res = E.run_cg(MC, cone, init_cols=pm,
                   stop_lb=(None if full_close else target + 0.02),
                   seconds=secs, max_iter=100, node_budget=25000, multi_col=6)
    if res["status"] == "dead":
        return {
            "lib": lib, "tag": tag, "idx": list(idx), "m": len(idx),
            "orbit_size": orb_sz, "target": target, "total_min_raysets": total,
            "nr": len(used), "nl": MC.nl, "nw_tested": MC.nw, "subset": used_sub,
            "status": "dead_at_I", "dead_word": res["dead_word"],
            "sec": round(time.time() - t0, 2),
        }
    out = {
        "lib": lib, "tag": tag, "idx": list(idx), "m": len(idx),
        "orbit_size": orb_sz, "target": target, "total_min_raysets": total,
        "nr": len(used), "nl": MC.nl, "nw_tested": MC.nw, "subset": used_sub,
        "proj_cols": len(pm),
        "status": "excluded_lb" if res["best_lb"] > target + 1e-4 else res["status"],
        "best_lb": round(res["best_lb"], 6),
        "lp_restricted": round(res["lp_restricted"], 6) if res["lp_restricted"] is not None else None,
        "complete": res["complete"], "iters": res["iters"], "nsolve": res["nsolve"],
        "sec": round(time.time() - t0, 2),
    }
    if res["complete"] and res["best_lb"] <= target + 1e-4 and abs(res["best_lb"] - target) < 1e-4:
        supp, tight, top, parts = E.tight_sets_and_splits(MC, cone, res["last_mu"], target)
        out.update({"cs_supp": len(supp), "cs_tight": len(tight), "cs_top": round(top, 6), "cs_splits": len(parts)})
        if len(parts) == 0:
            out["status"] = "excluded_integrality"
        elif not used_sub:
            ext = E.extend_splits(MC, cone, tight, parts, time_limit=60.0)
            out["split_extend"] = [{k: v for k, v in r.items() if k != "E"} for r in ext]
            if all(r["status"].startswith("killed") for r in ext):
                out["status"] = "excluded_split_extend"
            elif any(r["status"] == "FOUND" for r in ext):
                out["status"] = "CANDIDATE_FOUND"
    return out


def main():
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    jobs_u = build_u12_jobs()
    jobs_g = build_gauss2_jobs()
    all_jobs = jobs_u + jobs_g
    print(f"\nTotal u12 jobs: {len(jobs_u)}, gauss2 jobs: {len(jobs_g)}, combined: {len(all_jobs)}", flush=True)
    out_path = os.path.join(HERE, "results", "u12_gauss2.jsonl")
    recs = []
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    with open(out_path, "w") as out, Pool(procs) as pool:
        for i, r in enumerate(pool.imap_unordered(eval_job, all_jobs), 1):
            recs.append(r)
            out.write(json.dumps(r) + "\n")
            out.flush()
            if r["tag"].startswith("u12_cab9") or r["status"] not in ("excluded_lb", "dead_at_I") or i % 25 == 0 or i == len(all_jobs):
                print(f"  [{i}/{len(all_jobs)}] {r['lib']}:{r['tag']} m={r['m']} sz={r['orbit_size']} status={r['status']} lb={r.get('best_lb')} lp={r.get('lp_restricted')} cs={r.get('cs_splits')} ({r['sec']}s)", flush=True)
    print(f"\n=== U12 & GAUSS2 SUMMARY ({time.time()-t0:.1f}s) ===", flush=True)
    by_tag = {}
    for r in recs:
        by_tag.setdefault((r["lib"], r["tag"]), Counter())[r["status"]] += 1
    for (lib, tag), c in sorted(by_tag.items()):
        sub = [r for r in recs if r["lib"] == lib and r["tag"] == tag]
        lbs = [r["best_lb"] for r in sub if r.get("best_lb") is not None]
        print(f"  {lib:6s} {tag:22s}: {dict(c)}  n={len(sub)}  min_lb={min(lbs) if lbs else None}", flush=True)


if __name__ == "__main__":
    main()
