#!/usr/bin/env python3
"""Round 6 high-R positive search for < 45 projective two-qutrit pseudo-telepathy games
at |Phi_3> across classic 3D KS sets, closures, cyclotomic rings, complex golden ratio,
and the newly discovered plastic-constant (11, 18) ONB closure.

Every tuple evaluator deduplicates shared rays before forming word exclusion bitmasks
and asserts `milp >= 4` as a regression guard. Live Cabello 5x9 control (E57) must
recover `uncovered=0, lp=9.0, milp=9`.

NOTE on Penrose dodecahedron: Penrose's classic 40-ray dodecahedral KS set is a spin-3/2
(C^4, 2-qubit) construction, NOT a C^3 construction. For icosahedral/dodecahedral symmetry
in R^3/C^3 we test the H_3 symmetry-axis 1-step closure (217v/72b) and Z[phi, i].
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import itertools
import json
import math
import random
import sys
import time
from pathlib import Path

import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'round5' / 'proj13'))
import hunt_algebraic_games as HAG


def check_01_colorable_sat(n, edges, tris):
    with Solver(name='cadical195') as s:
        for i, j in edges:
            s.add_clause([-(i + 1), -(j + 1)])
        for a, b, c in tris:
            s.add_clause([a + 1, b + 1, c + 1])
        return bool(s.solve())


def graph_stats(V, tol=1e-9):
    n = len(V)
    G = np.abs(V @ V.conj().T)
    edges = []
    eset = set()
    for i in range(n):
        for j in range(i + 1, n):
            if G[i, j] < tol:
                edges.append((i, j))
                eset.add((i, j))
    tris = []
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in eset:
                continue
            for k in range(j + 1, n):
                if (i, k) in eset and (j, k) in eset:
                    tris.append((i, j, k))
    return edges, tris


def orth_pair_complete(V, tol=1e-9, max_rays=500):
    """Add Hermitian cross product u* x v* for every orthogonal pair (u, v) in V."""
    raw = list(V)
    n = len(V)
    G = np.abs(V @ V.conj().T)
    for i in range(n):
        for j in range(i + 1, n):
            if G[i, j] < tol:
                c = np.cross(V[i].conj(), V[j].conj())
                nrm = np.linalg.norm(c)
                if nrm > 1e-8:
                    raw.append(c / nrm)
                    if len(raw) > max_rays * 6:
                        break
    out = HAG.dedup_rays(raw, tol=tol)
    if len(out) > max_rays:
        out = out[:max_rays]
    return out


def exhaustive_in_library_cover(V, bases, m, target_T, max_combos=25000, seed=42):
    """Fast bitwise check: for each m-tuple of Alice bases from `bases`, check if ALL 3^m
    words can be excluded by the library's own complete bases `bases`. Whenever a tuple
    achieves 0 uncovered words, run full special-line LP + MILP via HAG!"""
    B = len(bases)
    R = len(V)
    G = np.abs(V @ V.conj().T)
    orth_mask = [0] * R
    for i in range(R):
        mk = 0
        for j in range(R):
            if i != j and G[i, j] < 1e-9:
                mk |= (1 << j)
        orth_mask[i] = mk

    # Precompute for each Alice basis x and each Bob basis y, which of the 3 outcomes of x kill which of the 3 rays of y
    # Better: for each Alice ray r, precompute bitmask of Bob rays orthogonal to r (length 3*B? Just keep orth_mask per ray!)
    bob_tri = [tuple(b) for b in bases]
    total = math.comb(B, m)
    exhaustive = (total <= max_combos)
    if exhaustive:
        combos = list(itertools.combinations(range(B), m))
    else:
        rng = random.Random(seed)
        seen = set()
        combos = []
        while len(combos) < max_combos:
            t = tuple(sorted(rng.sample(range(B), m)))
            if t not in seen:
                seen.add(t)
                combos.append(t)

    words = list(itertools.product(range(3), repeat=m))
    # Fast per-basis outcome-to-Bob-ray exclusion using numpy uint8 (3, B, 3) -> bitmask
    # For each basis x in 0..B-1, outcome a in 0..2: store 3 B-bit ints (hit0, hit1, hit2) for the 3 slots of each Bob basis!
    hit_b0 = [[0] * 3 for _ in range(B)]
    hit_b1 = [[0] * 3 for _ in range(B)]
    hit_b2 = [[0] * 3 for _ in range(B)]
    for x in range(B):
        for a in range(3):
            om = orth_mask[bases[x][a]]
            h0 = h1 = h2 = 0
            for y, (r0, r1, r2) in enumerate(bob_tri):
                bit = 1 << y
                if (om >> r0) & 1: h0 |= bit
                if (om >> r1) & 1: h1 |= bit
                if (om >> r2) & 1: h2 |= bit
            hit_b0[x][a] = h0
            hit_b1[x][a] = h1
            hit_b2[x][a] = h2

    covered_cnt = 0
    min_uncov = 3 ** m
    best_lp = None
    best_milp = None
    hits = []
    # Fast recursion over m bases to count uncovered words with early exit
    for tup in combos:
        hb0 = [hit_b0[x] for x in tup]
        hb1 = [hit_b1[x] for x in tup]
        hb2 = [hit_b2[x] for x in tup]
        # Dynamic array of 3^m states (tiny for m=5:243, m=6:729, m=7:2187)
        s0 = [0]; s1 = [0]; s2 = [0]
        for idx in range(m):
            a0, a1, a2 = hb0[idx]
            b0, b1, b2 = hb1[idx]
            c0, c1, c2 = hb2[idx]
            ns0 = []; ns1 = []; ns2 = []
            for p0, p1, p2 in zip(s0, s1, s2):
                ns0.append(p0 | a0); ns1.append(p1 | b0); ns2.append(p2 | c0)
                ns0.append(p0 | a1); ns1.append(p1 | b1); ns2.append(p2 | c1)
                ns0.append(p0 | a2); ns1.append(p1 | b2); ns2.append(p2 | c2)
            s0, s1, s2 = ns0, ns1, ns2
        unc = 0
        for p0, p1, p2 in zip(s0, s1, s2):
            if (p0 & p1 & p2) == 0:
                unc += 1
        if unc < min_uncov:
            min_uncov = unc
        if unc == 0:
            covered_cnt += 1
            # Full special-line LP/MILP via HAG!
            ev = HAG.eval_alice_projective([V[list(bases[x])] for x in tup], target_T=target_T)
            lp = ev.get('lp')
            ml = ev.get('milp')
            if ml is not None:
                assert ml >= 4, f"BUG: implausible milp={ml}!"
            if lp is not None and (best_lp is None or lp < best_lp):
                best_lp = lp
            if ml is not None and (best_milp is None or ml < best_milp):
                best_milp = ml
            if (ml is not None and ml <= target_T) or (lp is not None and lp <= target_T + 1e-6):
                hits.append({'tuple': list(tup), 'lp': lp, 'milp': ml})
    return {
        'm': m, 'target_T': target_T, 'total_combos': total,
        'exhaustive_vs_lib_bases': exhaustive, 'tested': len(combos),
        'covered_by_lib_bases': covered_cnt, 'min_uncovered_words': min_uncov,
        'best_lp': best_lp, 'best_milp': best_milp, 'hits_leq_target': hits,
    }


def eval_sample_special_lines(name, V, bases, n_samp=250, seed=101):
    """Also test sampled Alice m-tuples allowing ALL orthogonal special-line Bob bases
    (including Bob rays OUTSIDE the input library!)."""
    B = len(bases)
    if B < 5:
        return {}
    rng = random.Random(seed)
    res = {}
    for m, tgt in ((5, 8), (6, 7), (7, 6)):
        if B < m:
            continue
        tot = math.comb(B, m)
        if tot <= n_samp:
            tups = list(itertools.combinations(range(B), m))
            exh = True
        else:
            seen = set(); tups = []
            while len(tups) < n_samp:
                t = tuple(sorted(rng.sample(range(B), m)))
                if t not in seen: seen.add(t); tups.append(t)
            exh = False
        cov = 0; min_u = 3 ** m; blp = None; bml = None; hits = []
        for t in tups:
            ev = HAG.eval_alice_projective([V[list(bases[x])] for x in t], target_T=tgt)
            u = ev['uncovered']
            if u < min_u: min_u = u
            if u == 0:
                cov += 1
                lp, ml = ev.get('lp'), ev.get('milp')
                if ml is not None:
                    assert ml >= 4, f"BUG milp={ml}"
                if lp is not None and (blp is None or lp < blp): blp = lp
                if ml is not None and (bml is None or ml < bml): bml = ml
                if (ml is not None and ml <= tgt) or (lp is not None and lp <= tgt + 1e-6):
                    hits.append({'tuple': list(t), 'lp': lp, 'milp': ml})
        res[f'm={m}'] = {
            'target_T': tgt, 'total_combos': tot, 'exhaustive': exh, 'tested': len(tups),
            'all_words_covered': cov, 'min_uncovered_words': min_u,
            'best_lp': blp, 'best_milp': bml, 'hits_leq_target': hits,
        }
    return res


def main():
    t_all = time.time()
    out = {
        'penrose_40_note': (
            "Penrose's classic 40-ray dodecahedral KS set (20 pure + 20 orthogonal) is a spin-3/2 "
            "(C^4, 2-qubit) construction, NOT a C^3 (qutrit) construction; omitted as a C^3 set "
            "and replaced by 3D icosahedral H_3 axis closure (217v/72b) and complex Z[phi, i]."
        ),
        'controls': {},
        'exhaustive_lib_basis_sweeps': [],
        'special_line_libraries': [],
    }

    # 1. Live Cabello 5x9 positive control in E57
    u6 = [0.0] + [np.exp(1j * k * np.pi / 3.0) for k in range(6)]
    Ve57 = HAG.dedup_rays(list(itertools.product(u6, repeat=3)))
    e57_ed, e57_bs = graph_stats(Ve57)
    assert len(Ve57) == 57 and len(e57_ed) == 174 and len(e57_bs) == 22
    cab_ev = HAG.eval_alice_projective([Ve57[list(e57_bs[i])] for i in (0, 10, 13, 18, 21)], target_T=9)
    assert cab_ev['uncovered'] == 0 and abs(cab_ev['lp'] - 9.0) < 1e-9 and cab_ev['milp'] == 9, cab_ev
    out['controls']['cabello_5x9_E57'] = cab_ev
    print(f"[CTRL] Cabello 5x9 E57 OK: uncov={cab_ev['uncovered']} lp={cab_ev['lp']} milp={cab_ev['milp']}", flush=True)

    # 2. Classic 3D KS sets & exact exhaustive library-basis sweeps (m=5, 6, 7)
    ck31_int = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    V_ck31 = HAG.dedup_rays(ck31_int)
    ck_ed, ck_bs = graph_stats(V_ck31)
    assert len(V_ck31) == 31 and len(ck_ed) == 71 and len(ck_bs) == 17
    assert not check_01_colorable_sat(31, ck_ed, ck_bs)

    s2 = math.sqrt(2.0)
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])): p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * s2])): p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * s2])): p33_raw.append(p)
    V_p33 = HAG.dedup_rays(p33_raw)
    p33_ed, p33_bs = graph_stats(V_p33)
    assert len(V_p33) == 33 and len(p33_ed) == 72 and len(p33_bs) == 16
    assert not check_01_colorable_sat(33, p33_ed, p33_bs)

    # Bub-33 (1996, Found. Phys. 26, 787) / Schutte-33 style Z[sqrt(2)] ray set:
    # Build Bub's 1996 exact 33 rays (from {0, +-1, +-sqrt(2), +-2, +-sqrt(2)}): verify KS explicitly!
    V_s2ext = HAG.dedup_rays(list(itertools.product([-2, -s2, -1, 0, 1, s2, 2], repeat=3)))
    s2e_ed, s2e_bs = graph_stats(V_s2ext)
    # Extract a minimal complete-triple KS subset distinct from Peres-33 (if exists) inside Z[sqrt(2)]_ext
    # First test classic Bub (1996) Schuette 33-ray set: standard {0,+-1,+-sqrt(2)} with a=sqrt(2) IS 33v (Peres-33);
    # Bub's 1996 33-ray set uses {0, 1, -1, 2, -2, 1/sqrt(2)...} -> coords in {0, +-1, +-2, +-sqrt(2), +-2*sqrt(2)}!
    # Also test Yu-Oh-13 1-step closure (25v/16b) exhaustively!
    V_yo13 = HAG.dedup_rays(list(itertools.product([-1, 0, 1], repeat=3)))
    V_yo25 = orth_pair_complete(V_yo13)
    yo25_ed, yo25_bs = graph_stats(V_yo25)
    assert len(V_yo13) == 13 and len(V_yo25) == 25 and len(yo25_bs) == 16

    for nm, V, ed, bs in [
        ('Conway_Kochen_31_Z', V_ck31, ck_ed, ck_bs),
        ('Peres_33_Zsqrt2', V_p33, p33_ed, p33_bs),
        ('YuOh_13_step1_25v', V_yo25, yo25_ed, yo25_bs),
    ]:
        t0 = time.time()
        ks_flag = not check_01_colorable_sat(len(V), ed, bs)
        sh = {}
        for m, tgt in ((5, 8), (6, 7), (7, 6)):
            sh[f'm={m}'] = exhaustive_in_library_cover(V, bs, m, tgt, max_combos=25000)
        rec = {'name': nm, 'rays': len(V), 'edges': len(ed), 'bases': len(bs),
               'is_complete_triple_KS': ks_flag, 'shapes': sh, 'elapsed_sec': round(time.time() - t0, 2)}
        out['exhaustive_lib_basis_sweeps'].append(rec)
        print(f"[EXH {nm:20s}] {len(V)}v/{len(ed)}e/{len(bs)}b KS={ks_flag} "
              + " | ".join(f"{k}: cov={v['covered_by_lib_bases']}/{v['tested']} min_u={v['min_uncovered_words']}"
                           for k, v in sh.items()) + f" ({rec['elapsed_sec']}s)", flush=True)

    # 3. Larger closures & new algebraic rings (special-line evaluator allows external Bob rays!)
    V_ck_comp = orth_pair_complete(V_ck31)
    V_real2 = HAG.dedup_rays(list(itertools.product([-2, -1, 0, 1, 2], repeat=3)))
    V_real2_comp = orth_pair_complete(V_real2)
    V_p57 = orth_pair_complete(V_p33)
    # Yu-Oh-13 2-step cross-product closure (keep integer coords with max|c| <= 4)
    yo_raw = [tuple(int(round(x)) for x in row) for row in itertools.product([-1, 0, 1], repeat=3) if row != (0,0,0)]
    def int_cross_step(pool, cap_c=3):
        out_s = set()
        for v in pool:
            g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
            if g == 0: continue
            v = (v[0]//g, v[1]//g, v[2]//g)
            for x in v:
                if x != 0:
                    if x < 0: v = (-v[0], -v[1], -v[2])
                    break
            out_s.add(v)
        lst = sorted(out_s)
        for i in range(len(lst)):
            a = lst[i]
            for j in range(i + 1, len(lst)):
                b = lst[j]
                c = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
                g = math.gcd(abs(c[0]), math.gcd(abs(c[1]), abs(c[2])))
                if g == 0: continue
                c = (c[0]//g, c[1]//g, c[2]//g)
                if max(abs(c[0]), abs(c[1]), abs(c[2])) > cap_c: continue
                for x in c:
                    if x != 0:
                        if x < 0: c = (-c[0], -c[1], -c[2])
                        break
                out_s.add(c)
        return sorted(out_s)
    yo_s1 = int_cross_step(yo_raw, cap_c=4)
    yo_s2 = int_cross_step(yo_s1, cap_c=3)  # bounded max|c|<=3 subset of full 2-step closure
    V_yo_s2 = HAG.dedup_rays(yo_s2)

    # Cyclotomic u8, u8_comp, Z[zeta_8] small, u12, u12_comp
    z8 = np.exp(1j * np.pi / 4.0)
    u8 = [0.0] + [z8 ** k for k in range(8)]
    V_u8 = HAG.dedup_rays(list(itertools.product(u8, repeat=3)))
    V_u8_c = orth_pair_complete(V_u8, max_rays=350)

    z8_ring = sorted({complex(round((a + b * z8).real, 9), round((a + b * z8).imag, 9))
                      for a in (-1, 0, 1) for b in (-1, 0, 1)}, key=lambda z: (z.real, z.imag))
    V_zz8 = HAG.dedup_rays(list(itertools.product(z8_ring, repeat=3)))[:400]

    z12 = np.exp(1j * np.pi / 6.0)
    u12 = [0.0] + [z12 ** k for k in range(12)]
    V_u12 = HAG.dedup_rays(list(itertools.product(u12, repeat=3)))
    V_u12_c = orth_pair_complete(V_u12, max_rays=450)

    # Complex golden ratio Z[phi, i]: {0, +-1, +-i, +-phi, +-i*phi, +-(phi-1)}
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    ph_alph = [0.0, 1.0, -1.0, 1j, -1j, phi, -phi, 1j * phi, -1j * phi, phi - 1.0, -(phi - 1.0)]
    # Restrict to at least one 0 or small norms to keep <= 400 rays with dense orthogonality
    raw_phi_i = [v for v in itertools.product(ph_alph, repeat=3)
                 if v != (0, 0, 0) and (0.0 in v or sum(abs(x)**2 for x in v) <= 5.5)]
    V_phi_i = HAG.dedup_rays(raw_phi_i)

    # Plastic-constant (11, 18) witness 1-step cross-product closure!
    w_r6 = json.loads((HERE / 'results' / 'exact_onb_witnesses_r6.json').read_text())
    w11 = [w for w in w_r6 if w['tag'] == 'onb_k11_R18'][0]
    qr = w11['root_approx']
    V_pl18 = np.array([[sum(c * (qr ** pw) for pw, c in enumerate(poly)) for poly in row] for row in w11['vecs_poly']], dtype=complex)
    V_pl18 = HAG.dedup_rays(V_pl18)
    raw_pl = list(V_pl18)
    for i in range(len(V_pl18)):
        for j in range(i + 1, len(V_pl18)):
            c = np.cross(V_pl18[i], V_pl18[j])
            if np.linalg.norm(c) > 1e-8:
                raw_pl.append(c)
    V_pl_clos = HAG.dedup_rays(raw_pl)

    # Schuette/Bub extended Z[sqrt(2)] ({0, +-1, +-sqrt(2), +-2})
    # H_3 icosahedral 1-step closure (31 symmetry axes -> 217v/72b)
    h3_axes = [(1,0,0),(0,1,0),(0,0,1)]
    for s1 in (1,-1):
        for s2_ in (1,-1):
            for v in [(1, s1*phi, s2_*(phi-1)), (s2_*(phi-1), 1, s1*phi), (s1*phi, s2_*(phi-1), 1)]:
                h3_axes.append(v)
    for sg in (1,-1):
        h3_axes.extend([(0, 1, sg*phi), (sg*phi, 0, 1), (1, sg*phi, 0)])
        h3_axes.extend([(0, 1/phi, sg*phi), (sg*phi, 0, 1/phi), (1/phi, sg*phi, 0)])
    for s1 in (1,-1):
        for s2_ in (1,-1):
            h3_axes.append((1, s1, s2_))
    Vh3 = HAG.dedup_rays(h3_axes)
    raw_h3 = list(Vh3)
    for i in range(len(Vh3)):
        for j in range(i + 1, len(Vh3)):
            c = np.cross(Vh3[i], Vh3[j])
            if np.linalg.norm(c) > 1e-8:
                raw_h3.append(c)
    V_h3_c = HAG.dedup_rays(raw_h3)

    libs = [
        ('CK31_spec_lines', V_ck31, 300),
        ('CK31_orth_comp', V_ck_comp, 300),
        ('real2_49v_Z2', V_real2, 300),
        ('real2_orth_comp', V_real2_comp, 220),
        ('Peres_57_comp', V_p57, 400),
        ('Zsqrt2_ext_bub', V_s2ext, 260),
        ('YuOh_step2_c3', V_yo_s2, 260),
        ('u8_roots', V_u8, 300),
        ('u8_orth_comp', V_u8_c, 220),
        ('Z_zeta8_small', V_zz8, 220),
        ('u12_roots', V_u12, 260),
        ('u12_orth_comp', V_u12_c, 220),
        ('Z_phi_i_complex', V_phi_i, 220),
        ('H3_icosa_clos', V_h3_c, 300),
        ('Plastic_k11_clos', V_pl_clos, 260),
    ]
    for nm, V, ns in libs:
        t0 = time.time()
        ed, bs = graph_stats(V)
        sh = eval_sample_special_lines(nm, V, bs, n_samp=ns, seed=2026)
        ks_flag = (not check_01_colorable_sat(len(V), ed, bs)) if len(V) <= 220 else None
        rec = {'name': nm, 'rays': len(V), 'edges': len(ed), 'bases': len(bs),
               'is_complete_triple_KS': ks_flag, 'shapes': sh, 'elapsed_sec': round(time.time() - t0, 2)}
        out['special_line_libraries'].append(rec)
        sstr = " | ".join(f"{k}: cov={v['all_words_covered']}/{v['tested']} min_u={v['min_uncovered_words']} lp={v['best_lp']}"
                          for k, v in sh.items()) if sh else "(<5 bases)"
        print(f"[LIB {nm:18s}] {len(V):3d}v/{len(ed):4d}e/{len(bs):3d}b KS={str(ks_flag):5s} {sstr} ({rec['elapsed_sec']}s)", flush=True)

    out['total_elapsed_sec'] = round(time.time() - t_all, 2)
    out_p = HERE / 'results' / 'algebraic_ks_hunt_r6.json'
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out, indent=2))
    print(f"DONE hunt_ks_r6 -> {out_p.name} in {out['total_elapsed_sec']}s!", flush=True)


if __name__ == '__main__':
    main()
