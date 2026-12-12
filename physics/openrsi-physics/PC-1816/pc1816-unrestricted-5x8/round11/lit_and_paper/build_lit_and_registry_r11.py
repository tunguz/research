#!/usr/bin/env python3
"""
Round 11 -- Line 6 (`round11/lit_and_paper/`): Generator for
  1. `results/literature_refresh_r11.json` (Dec 9, 2026 refreshed literature database)
  2. `certs/theorem_registry_r11.json` (zero-float machine-checked exact theorem registry
     cross-linked live against all 38 frozen SHA256SUMS manifests = 884 entries across
     followup/ and round3/-round10/)

Pure Python 3.9 stdlib only, zero float literals.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


FROZEN_ROOTS = ("followup", "round3", "round4", "round5", "round6", "round7", "round8", "round9", "round10")


def load_all_frozen_manifests():
    manifests = sorted(
        m for r in FROZEN_ROOTS for m in (ROOT / r).rglob("SHA256SUMS")
    )
    index = {}  # rel_path -> (sha256, bytes, manifest_rel)
    manifest_counts = {}
    for m in manifests:
        mrel = str(m.relative_to(ROOT))
        mdir = m.parent
        cnt = 0
        for ln in m.read_text(encoding="utf-8").splitlines():
            s = ln.strip()
            if not s:
                continue
            h, fn = s.split(None, 1)
            fn = fn.lstrip("*")
            p = (mdir / fn).resolve()
            rel = str(p.relative_to(ROOT.resolve()))
            actual = hashlib.sha256(p.read_bytes()).hexdigest()
            assert actual == h, f"Frozen mismatch {rel}: {actual} != {h}"
            index[rel] = (h, p.stat().st_size, mrel)
            cnt += 1
        manifest_counts[mrel] = cnt
    return index, manifest_counts


def pin_files(index, rel_paths):
    out = []
    for rp in rel_paths:
        assert rp in index, f"Path not in frozen SHA256SUMS index: {rp}"
        h, sz, mrel = index[rp]
        out.append({"path": rp, "sha256": h, "bytes": sz, "manifest": mrel})
    return out


def build_theorem_registry(index, manifest_counts):
    # Every rational constant is encoded strictly as [num, den] integers (ZERO floats!).
    specs = [
        # --- Section I: Universal State, Dimension & Input-Count Obstructions ---
        {
            "id": "THM-U01",
            "section": "I",
            "round": "R2/R7",
            "title": "Universal 1xB, 2xB, 3xB arbitrary-POVM impossibility and Schmidt conditions (i), (ii), T5 Step 6 strict (<)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xCd",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round7/t5_step6 && bash verify_all.sh",
            "files": [
                "round7/t5_step6/verify_universal_section1.py",
                "round7/t5_step6/verify_all.sh",
            ],
            "rational_bounds": {
                "born_3xB_min_Ed": [2, 9],
                "inf_g3_k4": [2, 199],
                "inf_g3_k5": [2, 327],
                "inf_g3_k6": [2, 487],
                "inf_g3_k7": [2, 679],
                "heron_trG2_strict_ub": [1, 2],
                "c2_cap_t5_k4_lmin_strict_lb": [29631661, 1000000000],
                "c2_cap_t5_k4_trG2_strict_ub": [117923011, 250000000],
            },
            "statement_summary": "Self-contained exact proof of 1xB/2xB (C^d), 3xB arbitrary-POVM impossibility in C^3 (CFS SOS + Born >= 2/9), s_1 < s_2 + s_3, s_1 < (|X|+|Y|)*s_3, strict (<) T5 Step 6, under (i) and strict T5(k) the infimum of lambda_3 is 2/(16k^2-16k+7), and Thm C2 cap T5(4) bounds.",
        },
        {
            "id": "THM-U02",
            "section": "I",
            "round": "R4",
            "title": "Born-weighted 4-state theorems (Thms C1, C2 <=3-outcome, C3 min sum O_ij^4 = 11/9)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "C1_C3_proj_and_C2_le3out_POVMs",
            "field": "Q",
            "replay_cmd": "cd round4/rigidity4 && bash verify_all.sh",
            "files": [
                "round4/rigidity4/verify_born_theorems.py",
            ],
            "rational_bounds": {
                "min_O3_fourth_power_sum": [11, 9],
            },
            "statement_summary": "Pure-Q Farkas barriers (C1), <=3-outcome Bob POVM bound 3(Tr G^2)^2 + 3 Tr(G^4) <= 1 (C2), and unique minimum sum O_ij^4 = 11/9 on O(3) attained at Cabello signed permutations (C3).",
        },
        {
            "id": "THM-U03",
            "section": "I",
            "round": "R5",
            "title": "Universal 4-state SOS/PPT inequalities (Thms U1a, U1b, U2) and shared-ray exclusions (Thms S1-S3)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round5/rigidity4 && bash verify_all.sh",
            "files": [
                "round5/rigidity4/cert_ppt18_cuts.json",
                "round5/rigidity4/verify_universal_4state.py",
            ],
            "rational_bounds": {
                "u1b_alpha": [17, 25],
                "u1b_lmin_lb_approx": [1247, 1000000],
                "u1b_rank2_min_margin": [201, 200],
                "s2_shared_ray_lmin_ub": [261204, 1000000],
            },
            "statement_summary": "All-C^d U1a, 7 exact 3-way PPT cuts U1b proving 75(Tr G^2)^2 + 51 Tr(G^4) <= 25 (excluding all rank <= 2), 4-Heron reduction U2 (for c_sp >= c_sab >= 0, c_sr >= 0), and shared-ray exclusions S1-S3.",
        },
        {
            "id": "THM-U04",
            "section": "I",
            "round": "R6",
            "title": "Sharp Theorem C2 (f_C2 <= 1, eps = 0) in C^3 for all finite complex Bob POVMs",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round6/rigidity_c2 && bash verify_all.sh",
            "files": [
                "round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz",
                "round6/rigidity_c2/verify_c2_4outcome.py",
            ],
            "rational_bounds": {
                "fc2_c3_sharp_ub": [1, 1],
                "fc2_c4_counterexample": [32, 27],
                "c2_lmax_strict_ub": [120891749, 200000000],
                "c2_lmin_strict_lb": [7404939, 250000000],
                "c2_trG2_strict_ub": [471696239, 1000000000],
                "c2_rank2_min_F": [9, 8],
            },
            "statement_summary": "Settles sharp f_C2 <= 1 across all complex phases and all boundary strata in C^3 via deg-5 S_4-symmetric 4-qubit PPT matrix-SOS cert (40 blocks, 57,344 exact Z eqs), proving 3(Tr G^2)^2 + 3 Tr(G^4) <= 1 for all finite complex POVMs.",
        },
        {
            "id": "THM-U05",
            "section": "I",
            "round": "R8",
            "title": "All-C^d sharp SOS (Thms A1, A2), W1 C^3 bounds (A3-A6), and Hesse/Farkas moment barriers (B0-B2)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_all_Cd_and_C3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round8/c2_sos && bash verify_all.sh",
            "files": [
                "round8/c2_sos/certs/cert_allcd_2sp2_sr2.json.gz",
                "round8/c2_sos/certs/cert_allcd_fc2_32_27.json.gz",
                "round8/c2_sos/certs/cert_farkas_barriers_r8.json.gz",
                "round8/c2_sos/verify_c2_sos_r8.py",
            ],
            "rational_bounds": {
                "a1_allcd_trG2_strict_ub": [114356777, 250000000],
                "a2_allcd_fc2_sharp_ub": [32, 27],
                "a5_trG2_strict_ub": [52826451, 125000000],
            },
            "statement_summary": "All-C^d sharp SOS Thm A1 (2 sp2 + sr2 <= 4 => Tr G^2 < 0.457427108 in ALL C^d) & Thm A2 (f_C2 <= 32/27 in ALL C^d), C^3 A3-A6, plus deg <= 8 real & deg <= 6 complex Bargmann Farkas barriers (B0-B2).",
        },
        {
            "id": "THM-U06",
            "section": "I",
            "round": "R8",
            "title": "Best universal 4xB two-qutrit state bounds (Thms W6c, W6b, W6a, W6d) and R_BE PPT no-go (Thm W4)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round8/c2_sharp && bash verify_all.sh",
            "files": [
                "round8/c2_sharp/certs/cert_d5_522.json.gz",
                "round8/c2_sharp/certs/cert_d5_asym_522.json.gz",
                "round8/c2_sharp/certs/cert_ppt_be_522_nogo.json.gz",
                "round8/c2_sharp/verify_c2_sharp_r8.py",
            ],
            "rational_bounds": {
                "w6c_trG2_strict_ub": [104823891, 250000000],
                "w6c_lmax_ub": [572724549, 1000000000],
                "w6c_lmin_lb": [46971059, 500000000],
                "w6c_s3_s1_lb": [447425887, 1000000000],
                "w6b_trG2_strict_ub": [419441031, 1000000000],
                "w6b_lmin_lb": [23434913, 250000000],
                "w6a_trG2_strict_ub": [105385321, 250000000],
                "w4_ppt_be_522_val": [5613584880743986, 622304209029581],
            },
            "statement_summary": "11 16x16 matrix-SOS certs (424,704 new Z eqs): headline Thm W6c (Tr G^2 < 0.419295564, lmax <= 0.572724549, lmin >= 0.093942118 = 3.17x R7, s3/s1 >= 0.447425887), sharp eps=0 W6b & W6a, R_BE no-go W4, and exact Q refutation of W1 numerical w19.",
        },
        {
            "id": "THM-U07",
            "section": "I",
            "round": "R8",
            "title": "m = 5, 6 and general-m zero-slack all-C^d SOS bounds, E1-E5, Farkas barriers, and SR-1..8",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_all_Cd_and_C3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round8/m56_bounds && bash verify_all.sh",
            "files": [
                "round8/m56_bounds/certs/cert_m56_sos_exact.json.gz",
                "round8/m56_bounds/certs/cert_farkas_barriers_q.json.gz",
                "round8/m56_bounds/verify_m56_bounds.py",
            ],
            "rational_bounds": {
                "m5_allcd_trG2_ub": [9, 16],
                "m5_allcd_trG4_ub": [81, 256],
                "m6_allcd_trG2_ub": [16, 25],
                "m6_allcd_trG4_ub": [256, 625],
            },
            "statement_summary": "9 zero-slack all-C^d SOS certs (m=5 Tr G^2 <= 9/16, m=6 Tr G^2 <= 16/25, general-m lmax < (m-2)/(m-1)), Spec-Odd Thms E1-E5, 11 Q^3 Farkas barriers (72 Pythagorean witnesses), and shared-ray Thms SR-1..8 (SR-7b at m=6).",
        },
        {
            "id": "THM-U08",
            "section": "I",
            "round": "R10",
            "title": "Universal two-qutrit eigenvalue bounds lambda_max(G) <= 2/3 and lambda_min(G) > 0 for all m >= 1 (Thm U1)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q",
            "replay_cmd": "cd round10/nonmax_dev56 && bash verify_all.sh",
            "files": [
                "round10/nonmax_dev56/verify_nonmax_dev56_r10.py",
                "round10/nonmax_dev56/verify_all.sh",
            ],
            "rational_bounds": {
                "universal_lmax_ub": [2, 3],
            },
            "statement_summary": "Elementary 5-line proof that for ALL m >= 1, ALL finite complex Alice POVMs on C^3 (any outcomes & ranks), and ALL G in W_C(A): lambda_max(G) <= 2/3 and lambda_min(G) > 0, tightening R8 m=5,6 eigenvalue bounds.",
        },

        # --- Section II: Exact Zero-Error Two-Qutrit Games & Optimal Constructions ---
        {
            "id": "THM-G01",
            "section": "II",
            "round": "R1/R4",
            "title": "Exact real 5x11 = 55 game (Q), its exact reversed minimum = 5 over all states, and E57 projective min = 45",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3_for_lb_Phi3_for_game",
            "povm_scope": "arbitrary_finite_complex_POVMs_for_lb_proj_and_8out_for_game",
            "field": "Q",
            "replay_cmd": "(cd round4/lib8to11 && bash verify_all.sh) && (cd followup && python3 -B verify_real_analogue_witness.py) && (cd followup && python3 -B check_eisenstein_products.py)",
            "files": [
                "followup/real-analogue-game.json",
                "followup/verify_real_analogue.py",
                "followup/verify_real_analogue_witness.py",
                "followup/check_eisenstein_products.py",
                "round4/lib8to11/certs/cert_rev_real5x11.json",
                "round4/lib8to11/verify_real_exact.py",
            ],
            "rational_bounds": {
                "real_5x11_product": [55, 1],
                "real_5x11_rev_exact_min": [5, 1],
                "e57_both_sides_min_product": [45, 1],
            },
            "statement_summary": "Exact rational real 5x11 game (0/1,259,712 reversed words uncovered; exact classical max 54/55), exact all-state reversed minimum = 5, and exact E57 projective both-sides minimum product = 45 at |Phi_3>.",
        },
        {
            "id": "THM-G02",
            "section": "II",
            "round": "R7",
            "title": "Seven-basis Fourier game F7 (7x7 = 49): zero-gap all-state exact minimum = f_cov = 7",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xH",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[sqrt(-3)]",
            "replay_cmd": "cd round7/fourier7 && bash verify_all.sh",
            "files": [
                "round7/fourier7/certs/cert_fourier7_allstate.json.gz",
                "round7/fourier7/verify_fourier7_allstate.py",
            ],
            "rational_bounds": {
                "f7_exact_min_allstate": [7, 1],
                "f7_G33_lb": [1, 3],
                "f7_G33_ub": [2, 5],
                "f7_G11_lb": [1, 4],
                "f7_G11_ub": [4, 11],
                "f7_lmin_lb": [1, 18],
            },
            "statement_summary": "Zero-gap all-state proof for F7 = {I_3, diag(1,1,zeta^b)F : b=0..5}: G_72-invariant orbital tree (25,613 nodes, 898 strict-PD separators) proves f_cov(G) >= 7 everywhere, matching 7 exact POVMs covering 2,187/2,187 words at |Phi_3>.",
        },
        {
            "id": "THM-G03",
            "section": "II",
            "round": "R8",
            "title": "All-real project record Peres-33 7x7 = 49 (Q(sqrt(2))), zero-gap all-state min = 7, and reversed b6+tet self-test",
            "claim_label": "exact",
            "state_scope": "Phi3_for_game_and_all_states_for_min7_and_b6tet",
            "povm_scope": "arbitrary_finite_complex_POVMs_for_lb_real_6ONB_plus_tet4_for_game",
            "field": "Q(sqrt(2))",
            "replay_cmd": "(cd round8/peres33_p7_exact && bash verify_all.sh) && (cd round8/mubf6_exact && bash verify_all.sh) && (cd round8/hunt_alg_povm && bash verify_all.sh)",
            "files": [
                "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
                "round8/peres33_p7_exact/certs/cert_peres33_p7_allstate_r8.json.gz",
                "round8/peres33_p7_exact/certs/cert_b6_and_wgeom_r8.json.gz",
                "round8/mubf6_exact/certs/cert_b6tet_allstate_r8w2.json.gz",
                "round8/peres33_p7_exact/verify_peres33_p7_r8.py",
            ],
            "rational_bounds": {
                "peres33_real_product": [49, 1],
                "peres33_classical_max": [48, 49],
                "p7_allstate_min": [7, 1],
                "p7_fro2_ub": [20097, 1000000],
                "p7_lmin_lb": [92, 625],
            },
            "statement_summary": "All-real project record (7 real ONBs vs 6 real ONBs + 1 regular tetrahedron 4-POVM; 49/49 Born win = 1, 0/2,187 fwd & 0/2,916 rev uncov, uniform-input classical max 48/49 over 6,377,292 strategies), minimum over states with p7 fixed = 7, strict 8D int(W_C(p7)), and reversed W_C(b6+tet) = {I_3/3} self-test.",
        },
        {
            "id": "THM-G04",
            "section": "II",
            "round": "R8",
            "title": "NEW genuinely-complex P7(i) 7x7 = 49 game (Q(i*sqrt(2))) and Peres deformation Thms P1, P2",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "6_ONB_plus_1_4POVM",
            "field": "Q(i*sqrt(2))",
            "replay_cmd": "cd round8/peres_deform && bash verify_all.sh",
            "files": [
                "round8/peres_deform/certs/p7_imag_7x7_game_r8.json",
                "round8/peres_deform/verify_peres_deform_r8.py",
            ],
            "rational_bounds": {
                "p7i_product": [49, 1],
                "p7i_classical_max": [48, 49],
                "p7i_max_im_bargmann_sq": [25, 512],
            },
            "statement_summary": "Genuinely complex P7(i) 7x7 = 49 game (max |Im B|^2 = 25/512; 0/2,187 fwd & 0/2,916 rev uncov; classical max 48/49), Peres-33(i) KS UNSAT, rigidity Thm P1, and Laurent family Thm P2.",
        },
        {
            "id": "THM-G05",
            "section": "II",
            "round": "R9",
            "title": "Exact pair-incidence & triangle-free general-POVM cover bounds for Hesse-4, Cabello-5, and Real-5",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q(sqrt(-3))_and_Q",
            "replay_cmd": "(cd round9/pair_bound && bash verify_all.sh) && (cd followup && python3 -B verify_real_analogue.py) && (cd round12/registry_audit && python3 -B verify.py)",
            "files": [
                "round9/pair_bound/certs/cert_hesse4_pair_graph_zsqrt3.json.gz",
                "round9/pair_bound/certs/cert_cabello5_pair_graph_zsqrt3.json.gz",
                "round9/pair_bound/certs/cert_real5_pair_graph_q.json.gz",
                "round9/pair_bound/verify_pair_bound_r9.py",
            ],
            "rational_bounds": {
                "hesse4_pair_alpha": [12, 1],
                "cabello5_pair_alpha": [9, 1],
                "real5_pair_alpha": [10, 1],
                "real5_exact_fcov": [21, 2],
            },
            "statement_summary": "At I/3 the maximum pairwise-incompatible word sets have sizes 12, 9 and 10 for Hesse-4, Cabello-5 and Real-5. Real-5 has fractional full-cover value 21/2 and integer minimum 11. Here the independence number uses the graph of jointly excludable pairs. The fractional and integer minima concern full covers.",
        },
        {
            "id": "THM-G06",
            "section": "II",
            "round": "R10",
            "title": "Pattern-free zero-iff-game equivalence (Thms Z1-Z4) and Collapsed-Basis Symmetry Trap",
            "claim_label": "exact",
            "state_scope": "all_pure_states_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q(sqrt(-3))_and_Q(sqrt(2))",
            "replay_cmd": "cd round10/pattern_free && bash verify_all.sh",
            "files": [
                "round10/pattern_free/certs/exact_controls_r10.json",
                "round10/pattern_free/verify_pattern_free_r10.py",
            ],
            "rational_bounds": {
                "z4_trap_3out": [1, 3],
                "z4_trap_4out": [1, 4],
            },
            "statement_summary": "The four losses have the same zero set. For unweighted word sums the harmonic loss obeys explicit two-sided multiplicative bounds against minimax. The LSE approximation converges uniformly and the stated collapsed-basis controls are exact.",
        },

        # --- Section III: Four-Setting (4xB) Local, Semi-Global & Family Rigidity ---
        {
            "id": "THM-R01",
            "section": "III",
            "round": "R4",
            "title": "Quantitative Hesse local rigidity (Thms A, B), global 4D Haagerup family, real R1-R3, and 4,095 Titov subsets",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q(sqrt(3))_and_Z[omega]_and_Q",
            "replay_cmd": "cd round4/rigidity4 && bash verify_all.sh",
            "files": [
                "round4/rigidity4/cert_hadamard4.json.gz",
                "round4/rigidity4/cert_real_families.json.gz",
                "round4/rigidity4/verify_hesse_radius.py",
                "round4/rigidity4/verify_hadamard4_global.py",
                "round4/rigidity4/verify_real_families.py",
                "round4/rigidity4/verify_titov_reversed.py",
            ],
            "rational_bounds": {
                "r4_unaligned_proj_radius": [1, 1000],
                "r4_haagerup_torus_radius": [7, 100],
                "titov_nonempty_subsets": [4095, 1],
                "titov_k11_exact_min": [5, 1],
            },
            "statement_summary": "First quantitative Hesse isolation (unaligned projector radius 1/1000), complete 4D Haagerup uniqueness (W = empty except Hesse), 3 global 3D real O(3) families R1-R3 (W = empty), and all 4,095 Titov-12 subsets (k=12 min 4, k=11 min 5, k<=10 W = empty).",
        },
        {
            "id": "THM-R02",
            "section": "III",
            "round": "R5",
            "title": "Widened Hesse rigidity, weight-free non-projective POVM rigidity (P-R5), 4 real families, and C3_OM3/C4_dsym_SO3",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs_incl_rank123_wmin0_Alice_in_PR5",
            "field": "Q(sqrt(3))[i]_and_Q[i]",
            "replay_cmd": "cd round5/rigidity4 && bash verify_all.sh",
            "files": [
                "round5/rigidity4/cert_real4d_global.json.gz",
                "round5/rigidity4/cert_complex4d_global.json.gz",
                "round5/rigidity4/verify_hesse_povm_local.py",
                "round5/rigidity4/verify_real4d_global.py",
                "round5/rigidity4/verify_complex4d_global.py",
            ],
            "rational_bounds": {
                "r5_unaligned_proj_radius": [187, 10000],
                "r5_povm_cluster_radius_wmin0": [33, 50000],
                "r5_b3_radius": [8, 125],
            },
            "statement_summary": "18.7x wider Hesse projective rigidity (d_0 = 187/10000), first weight-free all-outcome all-rank non-projective Alice POVM local rigidity when each positive-weight spectral ray clusters at its matching Hesse basis (delta_0 = 33/50000), 4 global real families (14,518 D-leaves), and 2 complex MUB-triple completions.",
        },
        {
            "id": "THM-R03",
            "section": "III",
            "round": "R6",
            "title": "Complete 6D MUB-triple completion uniqueness (Thm C6-U3), C5-dSO3, widened B-R6/A-R6/P-R6, and true O_Cabello 3D-5D families",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs_incl_allrank_wmin0_Alice_in_PR6",
            "field": "Q(sqrt(3))[i]_and_Q",
            "replay_cmd": "cd round6/rigidity4 && bash verify_all.sh",
            "files": [
                "round6/rigidity4/certs/cert_b3_g14_sos.json.gz",
                "round6/rigidity4/certs/cert_mub3_c6_global.json.gz",
                "round6/rigidity4/certs/cert_mub3_c5_global.json.gz",
                "round6/rigidity4/certs/cert_real_cabello_global.json.gz",
                "round6/rigidity4/certs/cert_real_r5_zy.json.gz",
                "round6/rigidity4/verify_mub3_global.py",
                "round6/rigidity4/verify_hesse_b3_wide.py",
                "round6/rigidity4/verify_real_cabello.py",
            ],
            "rational_bounds": {
                "r6_b3_radius": [13, 100],
                "r6_unaligned_proj_radius": [27, 1250],
                "r6_povm_cluster_radius_wmin0": [7, 4000],
            },
            "statement_summary": "Full 6D MUB-triple uniqueness (for ANY 3 MUBs + ANY B_3 in U(3), W != empty <=> B_3 ~ M_3), 5D C5-dSO3, widened B-R6 (13/100) / A-R6 (27/1250) / P-R6 (7/4000), and true O_Cabello 3D/4D + 5D R5_zy global real exclusions (141,544 D-leaves total).",
        },
        {
            "id": "THM-R04",
            "section": "III",
            "round": "R9",
            "title": "Valentiner m=4 uniqueness in two separate libraries, Val_45 and Val_120",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[omega,phi]",
            "replay_cmd": "(cd round9/exceptional && bash verify_all.sh) && (cd round9/verify && python3 -B audit_exceptional.py)",
            "files": [
                "round9/exceptional/certs/cert_val_m4_exact_r9.json.gz",
                "round9/exceptional/verify_exceptional_r9.py",
            ],
            "rational_bounds": {
                "val_m4_excluded_orbits": [247, 248],
                "val_m4_excluded_configs": [118785, 118795],
            },
            "statement_summary": "All 64 orbits of quadruples in Val_45 (30 bases, 27,405 configurations) and 183 of 184 orbits in Val_120 (40 bases, 91,390 configurations) have empty W. The surviving Val_120 orbit contains ten Hesse copies. The census treats the two libraries separately.",
        },

        # --- Section IV: Continuous Parameterized Families at m = 5, 6, 7 ---
        {
            "id": "THM-F01",
            "section": "IV",
            "round": "R8",
            "title": "Skew-orthogonality masks for G != I_3/3 (Thm S1) and exact 1-parameter Laurent families F7(z), Cab(z) (Thm S2)",
            "claim_label": "exact",
            "state_scope": "nonmax_G_gt_0_and_Phi3",
            "povm_scope": "projective_and_trine_POVMs",
            "field": "Q_and_Q(omega)[z,z^-1]",
            "replay_cmd": "cd round8/synth_cont && bash verify_all.sh",
            "files": [
                "round8/synth_cont/verify_synth_r8.py",
            ],
            "rational_bounds": {
                "skew_3x3_masks_count": [15, 1],
                "unitary_3x3_masks_count": [4, 1],
                "skew_z4_kills": [90, 243],
                "unitary_z4_kills": [65, 243],
            },
            "statement_summary": "Proves bipartite C_4-freeness persists for all G > 0 while 3x3 zero masks expand from 4 unitary to 15 skew masks (increasing single-word kills 65 -> 90/243), plus exact Laurent families F7(z) and Cab(z) with Cab(z) interpolating the Cabello and Titov Alice configurations. F7(z) preserves a partial cover of 1,647 of 2,187 words.",
        },
        {
            "id": "THM-F02",
            "section": "IV",
            "round": "R9",
            "title": "Continuous F(U) deformation strata, Jarlskog -4J identity, 8/8 W = empty certs, and P7(z*)/Cab_real",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3_for_Wempty",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q(sqrt(p),i*sqrt(q))",
            "replay_cmd": "cd round9/deform_strata && bash verify_all.sh",
            "files": [
                "round9/deform_strata/certs/cert_w_empty_0d_u_ico.json.gz",
                "round9/deform_strata/certs/cert_w_empty_c1_pt.json.gz",
                "round9/deform_strata/certs/cert_w_empty_c2_pt.json.gz",
                "round9/deform_strata/certs/cert_w_empty_c3_mid.json.gz",
                "round9/deform_strata/certs/cert_w_empty_r2d_h00.json.gz",
                "round9/deform_strata/certs/cert_w_empty_r2d_p00.json.gz",
                "round9/deform_strata/certs/cert_w_empty_r2d_q012.json.gz",
                "round9/deform_strata/certs/cert_w_empty_r2d_z00.json.gz",
                "round9/deform_strata/verify_deform_strata_r9.py",
            ],
            "rational_bounds": {
                "strata_w_empty_certs": [8, 1],
                "baseline_coplanarities": [18, 1],
            },
            "statement_summary": "Identifies Real 5x11 == F(H_0), proves Im(Q_pi/det) = -4J and P_rc => J = 0, certifies 8/8 W_C = empty algebraic strata points over Q(sqrt(p), i*sqrt(q)), and constructs exact P7(z*) (Q(sqrt(2),i*sqrt(7))) and Cab_real (Q(sqrt(3))).",
        },
        {
            "id": "THM-F03",
            "section": "IV",
            "round": "R10",
            "title": "Global 4-parameter complex continuum closure of F(U) (Thms F0, F1a, F1b, F2)",
            "claim_label": "exact",
            "state_scope": "I3_100pct_4D_and_92.203pct_allstate_3D_O3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q_interval_and_Z[omega]",
            "replay_cmd": "cd round10/family_4param && bash verify_all.sh",
            "files": [
                "round10/family_4param/certs/cert_3d_real_I3_100pct_r10.json.gz",
                "round10/family_4param/certs/cert_3d_real_allstate_r10.json.gz",
                "round10/family_4param/certs/cert_4d_I3_100pct_r10.json.gz",
                "round10/family_4param/verify_family_4param_r10.py",
            ],
            "rational_bounds": {
                "fund_domain_vol": [25, 216],
                "o3_allstate_EA_vol": [158125, 3538944],
                "o3_allstate_nonpruned_frac": [40480, 43903],
                "f1a_leaves": [671, 1],
                "f1b_leaves": [1717, 1],
                "f2_leaves": [17861, 1],
            },
            "statement_summary": "For F(U) the entire four-parameter domain excludes 5-by-8 at I/3. On the real slice 40480/43903 of the non-pruned parameter volume is certified W-empty for all states. The 17,861-leaf four-dimensional certificate includes U_{2/3}.",
        },
        {
            "id": "THM-F04",
            "section": "IV",
            "round": "R10",
            "title": "Sibling diagonal-phase families F_H(U): classification (Thm S1), 1-axis necessity (Thm S2), and exact all-state / nonmax-only closures",
            "claim_label": "exact",
            "state_scope": "I3_for_ThmS2_and_all_states_for_H40_H42_and_G0_for_H60",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q(i,sqrt(3))",
            "replay_cmd": "cd round10/sibling_families && bash verify_all.sh",
            "files": [
                "round10/sibling_families/certs/cert_w_empty_siblings_r10.json.gz",
                "round10/sibling_families/certs/cert_h40_f3_allstate_q12.json.gz",
                "round10/sibling_families/certs/cert_h42_f3_allstate_q12.json.gz",
                "round10/sibling_families/certs/cert_nonmax_only_h60_q12.json.gz",
                "round10/sibling_families/verify_sibling_families_r10.py",
            ],
            "rational_bounds": {
                "subgroups_ord3456": [29, 1],
                "s3_classes": [10, 1],
                "h40_f3_allstate_min_lb": [17, 1],
                "h42_f3_allstate_min_lb": [11, 1],
                "h60_nonmax_only_min_lb": [10, 1],
            },
            "statement_summary": "Classifies all 29 diagonal phase subgroups of orders 3..6 into 10 S_3-classes (proving H_6_1(F_3) ~= F7); 14-var Z-poly Thm S2 proves for all n >= 1 & U in U(3) that G_22 >= max(G_00,G_11) and I_3/3 in W_C(H_{n,0}(U)) => U ~ F_3 uniquely (exact <=> for n in {3,4,6}; false at n=1,2); exact all-state closures for H_4_0(F_3) (>=17), H_4_2(F_3) (>=11), 5 W_C=empty duals, and strictly nonmax-only H_6_0(U_{Qi,2021}) (>=10).",
        },

        # --- Section V: Fixed Projective Libraries & Hybrid All-State Closures ---
        {
            "id": "THM-L01",
            "section": "V",
            "round": "R3",
            "title": "All 92 E57 extensions of Cabello's nine bases (13 m=10 + 78 m=11 + Cabello-9): exact all-state minimum = 5",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[sqrt(-3)]_and_Z[omega]",
            "replay_cmd": "(cd round3 && python3 -B verify_ext_all_states.py certs/cert_10_19.json certs/cert_11_0_10.json certs/cert_11_10_14.json certs/cert_11_10_15.json certs/cert_11_10_18.json) && (cd review && python3 -B verify_nine_all_states.py)",
            "files": [
                "round3/certs/cert_10_19.json",
                "round3/certs/cert_11_0_10.json",
                "round3/certs/cert_11_10_14.json",
                "round3/certs/cert_11_10_15.json",
                "round3/certs/cert_11_10_18.json",
                "round3/verify_ext_all_states.py",
            ],
            "rational_bounds": {
                "cab9_ext_configs_closed": [92, 1],
                "cab9_ext_exact_min": [5, 1],
            },
            "statement_summary": "Closes all 5 remaining G_432 symmetry orbits of E57 10- and 11-basis supersets of Cabello's nine bases over all states and arbitrary finite complex opposing POVMs (exact minimum = 5).",
        },
        {
            "id": "THM-L02",
            "section": "V",
            "round": "R4",
            "title": "REAL9 (min >= 6), all 11/11 O(3,Z) orbits of REAL9 + 2 (136 configs, min >= 5), and all 9/9 E57 8-of-9 subsets (min >= 6)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Q_and_Z[sqrt(-3)]",
            "replay_cmd": "cd round4/lib8to11 && bash verify_all.sh",
            "files": [
                "round4/lib8to11/certs/cert_real9_k5.json",
                "round4/lib8to11/certs/cert_real9_plus0.json",
                "round4/lib8to11/certs/cert_e57_8of9_clique6.json",
                "round4/lib8to11/verify_real_exact.py",
                "round4/lib8to11/verify_e57_8of9.py",
            ],
            "rational_bounds": {
                "real9_allstate_min_lb": [6, 1],
                "real9_plus2_configs": [136, 1],
                "e57_8of9_allstate_min_lb": [6, 1],
            },
            "statement_summary": "All-state exact closures of REAL9 (min >= 6), all 136 REAL9 + 2 real2 m=11 configs (min >= 5), and all 9/9 eight-basis subsets of Cabello's nine in E57 (min >= 6 via 6-clique + antiunitary swap).",
        },
        {
            "id": "THM-L03",
            "section": "V",
            "round": "R5/R6",
            "title": "Cumulative E57 all-state orbit coverage for m=8,9,10,11",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[sqrt(-3)]_and_Z[omega]",
            "replay_cmd": "(cd round4/lib8to11 && bash verify_all.sh) && (cd round6/lib8to11 && bash verify_all.sh) && (cd round5/lib8to11 && bash verify_all.sh)",
            "files": [
                "round5/lib8to11/certs/e57_m8_emptyW.json.gz",
                "round5/lib8to11/certs/e57_m8_live_exact.json.gz",
                "round5/lib8to11/certs/e57_m9_emptyW.json.gz",
                "round5/lib8to11/certs/e57_m9_live_exact.json.gz",
                "round6/lib8to11/certs/e57_m8_r6_s01.json.gz",
                "round6/lib8to11/certs/e57_m8_r6_s02.json.gz",
                "round6/lib8to11/certs/e57_m9_r6_s01.json.gz",
                "round6/lib8to11/certs/e57_m10_r6_s01.json.gz",
                "round6/lib8to11/certs/e57_m11_r6_s01.json.gz",
            ],
            "rational_bounds": {
                "e57_m8_exact_orbits": [743, 1089],
                "e57_m9_exact_orbits": [704, 1598],
                "e57_m10_exact_orbits": [312, 2012],
                "e57_m11_exact_orbits": [29, 2168],
            },
            "statement_summary": "The all-state E57 certificates and downward restrictions give lower bounds of six opposing settings for 743/1,089 eight-basis orbits, and five for 704/1,598, 312/2,012, and 29/2,168 unrelated nine-, ten-, and eleven-basis orbits. Configuration counts use separate denominators. The selected eleven-basis orbit minimizes the screening statistic excluded_lb within its comparison class.",
        },
        {
            "id": "THM-L04",
            "section": "V",
            "round": "R5/R6/R7",
            "title": "100% E57 + Titov-12 hybrid all-state closure (279/279 orbits = 12,797 direct configs, 56,659 downward m=9..11)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[sqrt(-3)]_and_Z[omega]",
            "replay_cmd": "(cd round6/lib8to11 && bash verify_all.sh) && (cd round7/hybrids && bash verify_all.sh) && (cd round5/lib8to11 && bash verify_all.sh)",
            "files": [
                "round5/lib8to11/certs/hybrid_e57_titov_exact.json.gz",
                "round6/lib8to11/certs/hybrid_e57_titov_r6_s01.json.gz",
                "round7/hybrids/certs/hybrid_e57_titov_r7_s01.json.gz",
                "round7/hybrids/verify_hybrids_zsqrt3_r7.py",
            ],
            "rational_bounds": {
                "hybrid_orbits_closed": [279, 279],
                "hybrid_direct_configs": [12797, 1],
                "hybrid_downward_m9to11": [56659, 1],
            },
            "statement_summary": "Complete 100% disjoint all-state closure across all 20 families (279/279 Stab(Titov-12) orbits = 12,797 direct configs) of mixed projective E57 + 4-outcome Titov POVM Alice settings.",
        },
        {
            "id": "THM-L05",
            "section": "V",
            "round": "R4/R6/R7",
            "title": "100% real2 benchmark all-state closure (80/80 O(3,Z) orbits = 1,353 direct configs)",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z",
            "replay_cmd": "(cd round4/lib8to11 && bash verify_all.sh) && (cd round6/lib8to11 && bash verify_all.sh) && (cd round7/real2 && bash verify_all.sh)",
            "files": [
                "round6/lib8to11/certs/real2_r6_s01.json.gz",
                "round7/real2/certs/real2_r7_s01.json.gz",
                "round7/real2/verify_real2_z_r7.py",
            ],
            "rational_bounds": {
                "real2_orbits_closed": [80, 80],
                "real2_direct_configs": [1353, 1],
            },
            "statement_summary": "Complete 100% disjoint pure-Z all-state closure of all 80/80 indexed real2 O(3,Z) benchmark orbits (1,353 configs) over ALL complex states & arbitrary finite complex POVMs via real-part projection Re(F_{y,b}).",
        },
        {
            "id": "THM-L06",
            "section": "V",
            "round": "R8",
            "title": "100% Peres-33 m = 5, 6, 7 all-state closure (1,278/1,278 orbits = 23,816 configs) and 50/50 Z[sqrt(-3)] flagships",
            "claim_label": "exact",
            "state_scope": "all_pure_and_mixed_C3xC3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[sqrt(2)]_and_Z[sqrt(-3)]",
            "replay_cmd": "(cd round8/peres33_p7_exact && bash verify_all.sh) && (cd round8/mubf6_exact && bash verify_all.sh) && (cd round8/hunt_alg_povm && bash verify_all.sh)",
            "files": [
                "round8/hunt_alg_povm/certs/peres33_emptyw_zsqrt2_r8.json.gz",
                "round8/hunt_alg_povm/certs/flagships_zsqrt2_r8.json.gz",
                "round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz",
                "round8/mubf6_exact/certs/cert_mubf6_75_allstate_r8w2.json.gz",
                "round8/mubf6_exact/verify_mubf6_allstate_r8w2.py",
            ],
            "rational_bounds": {
                "peres33_orbits_closed": [1278, 1278],
                "peres33_configs_closed": [23816, 1],
                "zsqrt3_flagships_closed": [50, 50],
                "mubf6_75_fcov_lb": [27, 4],
            },
            "statement_summary": "100% all-state closure of every m = 5, 6, 7 subset of Peres-33 (1,278 O(3,Z) orbits) plus 100% of all 50/50 Z[sqrt(-3)] flagships including mubf6_75_m7 (G_36-orbital tree proving f_cov >= 27/4 > 6).",
        },
        {
            "id": "THM-L07",
            "section": "V",
            "round": "R9",
            "title": "Non-maximal-only gauss2 m = 10, 11 all-state closures, twisted controls, and sum = 14 closures (8of9, 4MUB+2T, F7+-, p7+1)",
            "claim_label": "exact",
            "state_scope": "all_states_for_gauss2_4MUB_plus_2T_and_8of9_lower_bound_with_point_optima_at_I3",
            "povm_scope": "arbitrary_finite_complex_POVMs",
            "field": "Z[i]_and_Z[sqrt(-3)]_and_Z[sqrt(2)]",
            "replay_cmd": "(cd round9/sum14 && bash verify_all.sh) && (cd round9/nonmax_lattice && bash verify_all.sh)",
            "files": [
                "round9/nonmax_lattice/certs/cert_twisted_controls_r9.json",
                "round9/nonmax_lattice/certs/cert_gauss2_nonmax_r9.json.gz",
                "round9/sum14/certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz",
                "round9/sum14/certs/cert_8of9_allstate_min7_zsqrt3.json.gz",
                "round9/sum14/certs/cert_peres_p7_plus1_zsqrt2.json.gz",
                "round9/sum14/certs/cert_sum14_neighbors_zsqrt3.json.gz",
            ],
            "rational_bounds": {
                "gauss2_nonmax_min_lb": [5, 1],
                "e57_8of9_allstate_min_lb": [7, 1],
                "e57_8of9_I3_integer_optimum": [9, 1],
                "e57_8of9_I3_fractional_optimum": [7, 1],
                "peres_p7_plus1_I3_min": [7, 1],
            },
            "statement_summary": "The two specified gauss2 tuples admit diag(5,8,7)/20 and exclude I/3, with at least five opposing settings over all states. Four Hesse MUBs plus two Titov frames have minimum eleven over states. Eight of Cabello's nine need at least seven over states. At I/3 their fractional optimum is seven and their integer optimum is nine. Peres p7 plus one of ten indicated settings has integer optimum seven at I/3. Dropping the F7 coordinate basis gives empty W over all states. Dropping a phase copy gives integer minimum ten at I/3.",
        },
        {
            "id": "THM-L08",
            "section": "V",
            "round": "R9/R10",
            "title": "Exceptional 3D reflection groups: Klein G_24 (Thms E1-E2, all 16,383 subsets) and Valentiner G_27 (33/33 tails, KS13 orbits, Val_70 m <= 6)",
            "claim_label": "exact",
            "state_scope": "all_states_for_Klein_and_128_empty_W_certificates_with_I3_for_33tails_and_14_point_cliques_and_Val70_projective_bounds",
            "povm_scope": "arbitrary_finite_complex_Bob_POVMs_except_for_the_two_projective_Val70_bounds",
            "field": "Z[(1+sqrt(-7))/2]_and_Z[omega,phi]",
            "replay_cmd": "(cd round9/exceptional && bash verify_all.sh) && (cd round10/val_tails && bash verify_all.sh) && (cd round9/verify && python3 -B audit_exceptional.py)",
            "files": [
                "round9/exceptional/certs/cert_klein_val_structure_r9.json.gz",
                "round9/exceptional/certs/cert_klein_allstate_r9.json.gz",
                "round10/val_tails/certs/cert_val_33tails_exact_r10.json.gz",
                "round10/val_tails/certs/cert_val_mixed_standout_exact_r10.json.gz",
                "round10/val_tails/certs/cert_val70_proj_excl_r10.json.gz",
            ],
            "rational_bounds": {
                "klein_subsets_W_le_I3": [16383, 1],
                "klein_orbits_closed": [131, 131],
                "klein_m4_hybrid_orbits": [291, 291],
                "val_r9_tails_I3_closed": [33, 33],
                "val_r9_tails_I3_min_lb": [5, 1],
            },
            "statement_summary": "For Klein, each of 16,383 nonempty subsets of the fourteen ONBs has viable set contained in {I/3} and an eight-setting lower bound. All 131 indexed ONB and 291 four-setting hybrid orbits meet the stated exclusions. For Valentiner the 33 tails have a five-setting lower bound at I/3. KS13 has 58 all-state exclusions at m=5 and 70 at m=6 from empty viable sets. Point cliques cover one further m=5 orbit, three m=6 orbits and four m=7 orbits. Seven numerically identified live Val70 m=5 representatives have point cliques. With both parties projective in Val70, the two orthogonality-convention exclusions apply at maximal entanglement. The projective bounds concern min(m,n) <= 6 in Conv1 and both sides up to 70 in Conv2.",
        },

        # --- Section VI: Maximum Non-Maximal Deviation at m = 5, 6 ---
        {
            "id": "THM-N01",
            "section": "VI",
            "round": "R10",
            "title": "Hesse plus B1 singleton, two further E57 marginals and five rational Cayley deviation witnesses",
            "claim_label": "exact",
            "state_scope": "explicit_nonmax_G_in_W_C_and_W_R",
            "povm_scope": "exact_ONBs_and_3x4_Stiefel_rank1_POVM",
            "field": "Z[sqrt(-3)]_and_Q_and_Q(i)",
            "replay_cmd": "cd round10/nonmax_dev56 && bash verify_all.sh",
            "files": [
                "round10/nonmax_dev56/certs/cert_library_baselines_exact_r10.json.gz",
                "round10/nonmax_dev56/certs/cert_unconstrained_records_exact_r10.json.gz",
                "round10/nonmax_dev56/verify_nonmax_dev56_r10.py",
            ],
            "rational_bounds": {
                "e57_m5_dF2_exact": [2, 363],
                "e57_m6_dF2_exact": [1682209, 96000000],
                "rec_m5_SO3_dF2_exact": [953730493, 1500000000000],
                "rec_m5_SO3_WR_dF2_exact": [1601, 7500000],
                "rec_m5_U3_dF2_exact": [2460610129, 375000000000],
                "rec_m5_mix33334_dF2_exact": [2491979557, 375000000000],
                "rec_m6_SO3_dF2_exact": [278935441, 15000000000],
                "rec_m6_U3_dF2_exact": [959801, 30000000],
            },
            "statement_summary": "Hesse plus B1, E57 [0,1,10,12,14], has W={I_3/3}. E57 [0,10,11,16,21] admits the boundary point diag(3,4,4)/11. E57 [1,4,11,12,16,17] admits diag(1802,3099,3099)/8000 and excludes I_3/3. Five rational Cayley examples certify attained deviations and hence lower bounds on the respective suprema.",
        },

        # --- Section VII: Projective |Phi_3> Both-Sides KS Ray Bounds, R_min(k), Cores & Fixed-Skeleton LRAT ---
        {
            "id": "THM-P01",
            "section": "VII",
            "round": "R4",
            "title": "65 exact C^3 pure-orthogonality core certificates, 5x8 cross-party ray-equality incidence sum >= 2 necessity, and Reiman C_4-free bounds",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "projective_both_sides",
            "field": "Z_and_Q",
            "replay_cmd": "(cd round4/proj13 && bash verify_all.sh) && (cd round4/verify && python3 -B audit_proj13.py)",
            "files": [
                "round4/proj13/verify_proj13_certs.py",
                "round4/proj13/certs/r3_5x8_core0.json",
                "round4/proj13/certs/r3_6x7_core0.json",
            ],
            "rational_bounds": {
                "r4_unique_cores": [65, 1],
                "proj_5x8_min_cross_party_equality_incidence_sum": [2, 1],
            },
            "statement_summary": "Certifies 65 unique C^3 pure-orthogonality non-realizability cores down to 15v/26e (59 M_lp, 5 regamma_sdp, 1 pole_4basis) plus projective 5x8 cross-party ray-equality incidence sum >= 2 counted with multiplicity and Reiman bounds.",
        },
        {
            "id": "THM-P02",
            "section": "VII",
            "round": "R5/R6",
            "title": "Unconditional C^3 KS / projective PT ray bound R >= 18 and complete two-sided R_min(7..13) = 13, 15, 16, 17, 18, 20, 21",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "projective_both_sides",
            "field": "Z_and_Z[q]/(q^6+q^4-1)_and_LRAT",
            "replay_cmd": "(cd round6/proj13 && bash verify_all.sh) && (cd round5/proj13 && bash verify_all.sh)",
            "files": [
                "round5/proj13/verify_round5.py",
                "round6/proj13/verify_round6.py",
                "round6/proj13/certs/r6_dsos_01_13v_22e.json",
                "round6/proj13/certs/r6_dsos_12_14v_24e.json",
            ],
            "rational_bounds": {
                "ks_uncond_c3_R_lb": [18, 1],
                "Rmin_k07": [13, 1],
                "Rmin_k08": [15, 1],
                "Rmin_k09": [16, 1],
                "Rmin_k10": [17, 1],
                "Rmin_k11": [18, 1],
                "Rmin_k12": [20, 1],
                "Rmin_k13": [21, 1],
            },
            "statement_summary": "Pure-RUP LRAT proofs (3.75M total steps across R5+R6) proving unconditional C^3 complete-triple KS ray bound R = |A cup B*| >= 18 (zero distinct-basis assumption) and exact two-sided R_min(7..13) = 13,15,16,17,18,20,21 identically over R^3 and C^3 (+ 12 distinct_sos cores).",
        },
        {
            "id": "THM-P03",
            "section": "VII",
            "round": "R9",
            "title": "Fixed-skeleton projective 5x8/6x7 Farkas theorems (Thms T1, T2), 25 pure-RUP LRAT proofs, and 6 new M_lp cores",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "projective_both_sides",
            "field": "Z_and_LRAT",
            "replay_cmd": "cd round9/proj13_skel && bash verify_all.sh",
            "files": [
                "round9/proj13_skel/certs/thm_5x8_sab_ge3.json.gz",
                "round9/proj13_skel/certs/thm_a0star_4mask.json.gz",
                "round9/proj13_skel/verify_proj13_skel_r9.py",
            ],
            "rational_bounds": {
                "r9_lrat_proofs": [25, 1],
                "r9_new_mlp_cores": [6, 1],
                "r9_t1_leaves": [8633, 1],
                "r9_t2_leaves": [302, 1],
            },
            "statement_summary": "Proves all 23 m=5,6 unitary kill-table rows, Farkas Thms T1 (8,633 leaves) & T2 (302 leaves), enumeration of C_4-free seven-triangle skeletons with at most three ray mergers (R=18..21), 25 pure-RUP LRAT proofs (474,047 steps), and 6 new exact M_lp cores.",
        },
        {
            "id": "THM-P04",
            "section": "VII",
            "round": "R10",
            "title": "Unconditional 5x8 A_0-star (10/10, Thm R10-T1) and 24 complete canonical E-matrix strata (Thms R10-T2, R10-T3)",
            "claim_label": "exact",
            "state_scope": "Phi3",
            "povm_scope": "projective_both_sides",
            "field": "Z_and_Z[omega]_and_LRAT",
            "replay_cmd": "cd round10/proj13_complete && bash verify_all.sh",
            "files": [
                "round10/proj13_complete/verify_proj13_complete_r10.py",
                "round10/proj13_complete/verify_all.sh",
                "round10/proj13_complete/certs/r10_a0star_mlp_01_27v57e.json",
                "round10/proj13_complete/certs/r10_em_mlp_001_18v35e.json",
            ],
            "rational_bounds": {
                "a0star_5x8_closed": [10, 10],
                "canonical_5x8_closed_cum": [117, 21238],
                "canonical_6x7_closed_cum": [84, 25327],
                "r10_lrat_bundles": [26, 1],
                "r10_new_mlp_cores": [78, 1],
                "total_c3_cores_r4_to_r10": [164, 1],
            },
            "statement_summary": "Closes 10/10 projective 5x8 A_0-star patterns unconditionally across arbitrary A_1..A_4 & B-B sharing (Thm R10-T1), establishes exact A-A-disjoint universe census (21,238 5x8 & 25,327 6x7), and closes 24 complete max-S_AB strata (117/21,238 5x8, 84/25,327 6x7 cumulative, 700,871 pure-RUP steps, 847 lazy core lemmas, 78 new M_lp cores).",
        },
    ]

    theorems = []
    for sp in specs:
        entry = dict(sp)
        entry["pinned_files"] = pin_files(index, sp["files"])
        del entry["files"]
        theorems.append(entry)

    # Pin frozen top-level reference files too!
    results_prefix = (ROOT / "RESULTS.md").read_bytes()[:80910]
    assert len(results_prefix) == 80910, "Round-ten results truncated"
    handoff_p = ROOT / "HANDOFF.md"
    reg = {
        "kind": "round11_pc1816_exact_theorem_registry",
        "date": "2026-12-09",
        "frozen_manifest_count": len(manifest_counts),
        "frozen_entry_count": sum(manifest_counts.values()),
        "frozen_manifests": manifest_counts,
        "frozen_top_pins": {
            "RESULTS.md": {
                "bytes": len(results_prefix),
                "sha256": hashlib.sha256(results_prefix).hexdigest(),
                "prefix_69770_sha256": hashlib.sha256(results_prefix[:69770]).hexdigest(),
                "prefix_60774_sha256": hashlib.sha256(results_prefix[:60774]).hexdigest(),
            },
            "HANDOFF.md": {
                "bytes": handoff_p.stat().st_size,
                "sha256": hashlib.sha256(handoff_p.read_bytes()).hexdigest(),
            },
        },
        "theorem_count": len(theorems),
        "theorems": theorems,
    }
    return reg


def build_literature_refresh():
    return {
        "kind": "round11_literature_refresh_dec2026",
        "date": "2026-12-09",
        "prior_audit_date": "2026-12-07",
        "prior_audit_source": "round2/literature/results.json",
        "default_claim_label": "literature",
        "headline_verdict": {
            "new_lt45_two_qutrit_game_found": False,
            "new_exclusion_of_5x8_6x7_4x10_4x11_found": False,
            "arxiv_2612_hits_in_index": 0,
            "global_complex_record": {"shape": "5x9", "product": 45, "source": "Cabello, PRL 135, 190203 (2025) [arXiv:2508.07335]"},
            "next_best_external_record": {"shape": "4x12", "product": 48, "source": "Titov, OpenRSI #252 (Dec 2026)"},
            "best_all_real_repo_record": {"shape": "7x7", "product": 49, "source": "Round 8 Peres-33 7x7 = 49 (THM-G03, exact over Q(sqrt(2)))"},
            "new_complex_repo_record_tie": {"shape": "7x7", "product": 49, "source": "Round 8 P7(i) 7x7 = 49 (THM-G04, exact over Q(i*sqrt(2)))"},
        },
        "entries": [
            {
                "ref_id": "LIT-01", "status": "core_r2_reconfirmed", "year": 2025,
                "arxiv_id": "2508.07335", "venue": "PRL 135, 190203 (2025)",
                "authors": "A. Cabello", "title": "The simplest Kochen-Specker set",
                "claim_label": "literature",
                "summary": "14-basis / 33-vector KS set yielding the standing global two-qutrit record 5x9 = 45 (classical max 44/45) at |Phi_3>.",
                "comparison_vs_r1_r10": "Our exact theorems prove all-state min = 9 for Cabello-5, all-state min = 5 for Cabello-9 + all 91 E57 10/11-basis extensions (THM-L01), min >= 6 for all 9/9 8-of-9 subsets (THM-L02), all-state min >= 7 for 8-of-9 with integer optimum 9 and fractional optimum 7 at I_3/3 (THM-L07), pair-incidence alpha = 9 (THM-G05), and 100% 4D I_3/3 closure of the 4-param family F(U) containing Cabello-5 (THM-F03).",
            },
            {
                "ref_id": "LIT-02", "status": "core_r2_reconfirmed", "year": 2025,
                "arxiv_id": "2311.17735", "venue": "PRL 134, 010201 (2025)",
                "authors": "A. Cabello", "title": "Simplest bipartite perfect quantum strategies",
                "claim_label": "literature",
                "summary": "BPQS <-> bipartite KS correspondence at |Phi_d>, Peres-33 7x9 = 63 conjecture, and 3x3 maximal-observable impossibility.",
                "comparison_vs_r1_r10": "Our Round 8 THM-G03 cuts Peres-33 from projective 7x9 = 63 down to exact all-real 7x7 = 49 (using 1 regular tetrahedron 4-POVM), proves zero-gap all-state min = 7 for p7, and closes 100% of all 1,278 Peres-33 m=5..7 orbits (THM-L06).",
            },
            {
                "ref_id": "LIT-03", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "OpenRSI-252", "venue": "OpenRSI physics-commons #252 (Dec 2026)",
                "authors": "D. Titov", "title": "Hesse 4x12 = 48 game & unreviewed 3xB proof.md",
                "claim_label": "literature",
                "summary": "4x12 = 48 Hesse MUBs vs 12 4-outcome POVMs at |Phi_3>; unreviewed proof.md outlines arbitrary-POVM 3xB impossibility in d = 3.",
                "comparison_vs_r1_r10": "Strictly upgraded by our exact theorems: self-contained zero-float exact 3xB arbitrary-POVM proof in THM-U01; exact all-state min = 12 for Hesse-4; all 4,095 Titov-12 subsets (THM-R01); 100% 279/279 E57+Titov hybrid all-state closure (THM-L04); quantitative 24D/6D/w_min=0 Hesse local rigidity & full 6D MUB-triple uniqueness (THM-R02, THM-R03).",
            },
            {
                "ref_id": "LIT-04", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "2611.36617", "venue": "arXiv preprint (Nov 2026)",
                "authors": "E. Zambrini Cruzeiro, A. Cabello", "title": "Nature's simplest perfect strategy",
                "claim_label": "literature",
                "summary": "Proves 3xB impossibility in any dimension when the 3-input party uses <= 3-outcome measurements on at least two settings.",
                "comparison_vs_r1_r10": "Our THM-U01 (Round 7 t5_step6) provides a self-contained exact zero-float proof in C^3 for arbitrary finite complex POVMs with ANY outcome counts and ranks on all 3 settings (closing the arbitrary-POVM gap in d = 3).",
            },
            {
                "ref_id": "LIT-05", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "2604.26605", "venue": "arXiv preprint (Apr 2026)",
                "authors": "M. J. Renner, E. P. Lobo, A. Konderak, R. Augusiak, A. Acin", "title": "All pure entangled states can lead to fully nonlocal correlations",
                "claim_label": "literature",
                "summary": "Thm 2 equates full nonlocality with antidistinguishability of conditional states (= our W criterion); Sec. VI gives quantitative local-content thresholds s_1 > 2 s_2 (proj) and s_1 > 8 s_2 (POVM) in d = 3.",
                "comparison_vs_r1_r10": "Our exact universal bounds strictly surpass Sec. VI for zero-error pseudo-telepathy in d = 3: (i) s_1 < s_2 + s_3 (THM-U01), Thm U1 lambda_max <= 2/3 & lambda_min > 0 for all m >= 1 (THM-U08), and for 4xB our Thm W6c proves Tr(G^2) < 0.419295564, lambda_max <= 0.572724549, lambda_min >= 0.093942118, s_3/s_1 >= 0.447425887 (THM-U06).",
            },
            {
                "ref_id": "LIT-06", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "2603.16988", "venue": "arXiv preprint v10 (Nov 2026)",
                "authors": "M. Kernaghan", "title": "The Algebraic Landscape of Kochen-Specker Sets in Dimension Three",
                "claim_label": "literature",
                "summary": "Surveys algebraic d = 3 KS sets; App. A items C10-C11 explicitly withdraw v1-v9 bipartite cost tables as non-exhaustive.",
                "comparison_vs_r1_r10": "None of our exact proofs depend on Kernaghan; our THM-G01, THM-L01..L08 provide independent machine-checked exact all-state closures for specified E57, real2, Peres-33, gauss2 and Klein families. THM-L08 distinguishes Valentiner empty-W certificates from fixed-state cliques.",
            },
            {
                "ref_id": "LIT-07", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "2604.19947", "venue": "arXiv preprint (Apr 2026)",
                "authors": "Z. Li, C. Bright, S. Trandafir, A. Cabello, V. Ganesh", "title": "SAT + NAUTY: Orderly Generation of Small KS Sets Containing the Smallest SI-C Set",
                "claim_label": "literature",
                "summary": "SAT + NAUTY orderly generation of small d = 3 KS sets (complementing R^3 v_3 >= 24 from arXiv:2306.13319 & 2306.10427).",
                "comparison_vs_r1_r10": "Our THM-P01..P04 establish complementary pure-RUP LRAT + lazy-C^3-core theorems over C^3: unconditional complete-triple KS ray bound R >= 18 (zero distinct-basis assumption), exact two-sided R_min(7..13) = 13,15,16,17,18,20,21, 164 exact C^3 orthogonality cores, unconditional 10/10 5x8 A_0-star closure, and 24 complete canonical E-matrix strata.",
            },
            {
                "ref_id": "LIT-08", "status": "core_r2_reconfirmed", "year": 2025,
                "arxiv_id": "2410.17470", "venue": "PRA 111, 022408 (2025)",
                "authors": "S. Trandafir, A. Cabello", "title": "Optimal conversion of Kochen-Specker sets into bipartite perfect quantum strategies",
                "claim_label": "literature",
                "summary": "Algorithmic conversion of KS sets to BPQS at |Phi_d> and Cor. 1 |X|+|Y| >= v_d/d (>= 8 in d = 3).",
                "comparison_vs_r1_r10": "Our exact theorems extend well beyond |Phi_3> projective KS conversion to arbitrary non-maximal states and arbitrary finite complex POVMs across libraries and continuous families.",
            },
            {
                "ref_id": "LIT-09", "status": "core_r2_reconfirmed", "year": 2025,
                "arxiv_id": "2502.13787", "venue": "arXiv preprints 2502.13787 & 2512.10483 (2025)",
                "authors": "M. Pavicic", "title": "Comments on Trandafir-Cabello and the 14-basis KS set",
                "claim_label": "literature",
                "summary": "Definitional and priority commentary on 33-vector/14-basis KS sets; no smaller two-qutrit game claimed.",
                "comparison_vs_r1_r10": "No impact on PC-1816 bounds or game records.",
            },
            {
                "ref_id": "LIT-10", "status": "core_r2_reconfirmed", "year": 2026,
                "arxiv_id": "2608.05378", "venue": "arXiv preprints 2608.05378 (Aug), 2609.24349 (Sep), 2610.06512 (Oct 2026)",
                "authors": "O. Lalonde; R. Chen; L. Mancinska", "title": "Non-maximal entanglement games in d = 5, 6 (Inner Product & Flagged Magic Square)",
                "claim_label": "literature",
                "summary": "Constructs 4x3 games requiring non-maximal entanglement in local dimensions d = 6 (Lalonde) and d = 5 (Chen, Mancinska); Lalonde Sec. 4.1 found no {-1,0,1} inner-product game for d in {3,4,5}.",
                "comparison_vs_r1_r10": "In d=3, THM-N01 certifies attained viable deviations at five and six settings. Round 10 Phase 2D reports no alarms in its sampled paths. The global deviation suprema remain open.",
            },
            {
                "ref_id": "LIT-11", "status": "core_r2_reconfirmed_newly_checked", "year": 2025,
                "arxiv_id": "2311.17047", "venue": "Quantum 9, 1622 (2025)",
                "authors": "N. Johnston, V. Russo, J. Sikora", "title": "Tight bounds for antidistinguishability and circulant sets of pure quantum states",
                "claim_label": "literature",
                "summary": "Establishes equivalence of antidistinguishability and (n-1)-incoherence of Gram matrices, closed-form circulant criteria, and tight inner-product thresholds.",
                "comparison_vs_r1_r10": "Our exact single-word Hermitian separators and all-C^d / C^3 Born-averaged matrix-SOS bounds (THM-U03..U07) generalize Gram-matrix antidistinguishability obstructions to multi-setting state-marginal polyhedra W_C(A) and universal eigenvalue bounds.",
            },
            {
                "ref_id": "LIT-12", "status": "newly_surfaced_r11", "year": 2025,
                "arxiv_id": "2411.09919", "venue": "Physical Review Letters (arXiv:2411.09919)",
                "authors": "M. Srikumar, S. D. Bartlett, A. Karanjai", "title": "How contextuality and antidistinguishability are related",
                "claim_label": "literature",
                "summary": "Establishes an explicit equivalence between preparation/state contextuality and weak antidistinguishability as quantum information resources.",
                "comparison_vs_r1_r10": "Conceptual background connecting antidistinguishability (= our W_C feasibility) to contextuality; yields no tighter two-qutrit question-product bound or < 45 game.",
            },
            {
                "ref_id": "LIT-13", "status": "newly_surfaced_r11", "year": 2026,
                "arxiv_id": "2505.15599", "venue": "arXiv preprint (May 2025, rev. Feb 2026)",
                "authors": "A. Basak et al.", "title": "A Fully Device-Independent Ternary Quantum Key Distribution Protocol Based on the Impossible Colouring Game",
                "claim_label": "literature",
                "summary": "Device-independent ternary QKD application based on impossible-colouring / pseudo-telepathy games.",
                "comparison_vs_r1_r10": "Cryptographic application of existing qutrit coloring games; does not improve the 5x9 = 45 question-product record or prove new two-qutrit obstructions.",
            },
            {
                "ref_id": "LIT-14", "status": "newly_surfaced_r11", "year": 2025,
                "arxiv_id": "2512.02284", "venue": "Science (arXiv:2512.02284)",
                "authors": "Google Quantum AI and collaborators", "title": "Quantum-Classical Separation in Bounded-Resource Tasks Arising from Measurement Contextuality",
                "claim_label": "literature",
                "summary": "Experimental superconducting-processor demonstration of quantum-classical separation in bounded-resource tasks via magic square / GHZ contextuality.",
                "comparison_vs_r1_r10": "Bounded-resource experimental contextuality (d >= 4 / multiparty); does not address two-qutrit minimal question product PC-1816.",
            },
            {
                "ref_id": "LIT-15", "status": "newly_surfaced_r11", "year": 2025,
                "arxiv_id": "2512.09699", "venue": "arXiv preprint (Dec 2025)",
                "authors": "S. Majhi, G. Paul", "title": "Device Independent Quantum Secret Sharing Using Multiparty Pseudo-telepathy Game",
                "claim_label": "literature",
                "summary": "Multiparty pseudo-telepathy protocol for device-independent quantum secret sharing.",
                "comparison_vs_r1_r10": "Multiparty protocol application; does not bear on bipartite two-qutrit minimum question product.",
            },
            {
                "ref_id": "LIT-16", "status": "newly_surfaced_r11", "year": 2026,
                "arxiv_id": "2606.23577", "venue": "arXiv preprint (Jun 2026)",
                "authors": "M. Yang", "title": "Genuine Global Kochen-Specker Contextuality as Classical Coordination Cost",
                "claim_label": "literature",
                "summary": "Formulates classical coordination/simulation cost lower bounds for genuine global KS contextuality.",
                "comparison_vs_r1_r10": "Related complexity-theoretic perspective on KS contextuality; does not produce a < 45 two-qutrit strategy or exclude 5x8, 6x7, 4x10, 4x11.",
            },
        ],
        "coverage_caveats": [
            "Web search refresh conducted 2026-12-09 (zero arXiv:2612.* hits indexed); very recent preprints not yet indexed by search engines could exist.",
            "External paper metadata and summaries were verified via web search / abstract pages rather than full PDF line-by-line refereeing; theorem and section numbers attributed to secondary sources should be spot-checked directly in the published PDFs before journal submission.",
            "Kernaghan arXiv:2603.16988 v10 App. A C10-C11 withdraws earlier bipartite-cost tables as non-exhaustive; none of our Rounds 1-10 exact theorems rely on Kernaghan.",
            "Every external result is strictly labeled 'literature' and never mixed with our machine-checked 'exact' certificates.",
        ],
    }


def main():
    index, manifest_counts = load_all_frozen_manifests()
    assert len(manifest_counts) == 38, f"Expected 38 frozen manifests, got {len(manifest_counts)}"
    assert sum(manifest_counts.values()) == 884, f"Expected 884 frozen entries, got {sum(manifest_counts.values())}"

    (HERE / "certs").mkdir(parents=True, exist_ok=True)
    (HERE / "results").mkdir(parents=True, exist_ok=True)

    reg = build_theorem_registry(index, manifest_counts)
    reg_p = HERE / "certs" / "theorem_registry_r11.json"
    reg_p.write_text(json.dumps(reg, indent=2) + "\n", encoding="utf-8")

    lit = build_literature_refresh()
    lit_p = HERE / "results" / "literature_refresh_r11.json"
    lit_p.write_text(json.dumps(lit, indent=2) + "\n", encoding="utf-8")

    print(
        f"OK: wrote {reg_p.name} ({reg_p.stat().st_size} B, {reg['theorem_count']} theorems, "
        f"{reg['frozen_entry_count']}/{reg['frozen_manifest_count']} frozen pins) and "
        f"{lit_p.name} ({lit_p.stat().st_size} B, {len(lit['entries'])} literature refs)."
    )


if __name__ == "__main__":
    main()
