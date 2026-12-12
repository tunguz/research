# Audit of claim C2 (track A3): are the 284 new exact cores rigorous?

**Verdict: not refuted. The substance is confirmed, but three phrases go further than the evidence (details below).**

The claim was checked four ways: by reproduction, by a from-scratch reimplementation whose proofs are re-checked step by step, by testing the rules on real configurations, and by an adversarial numerical search for counterexamples. All four agree with the claim.

## What was checked

**1. Reproduction (exact).**
- `summarize.py results/state.json` reproduces every number in the claim: 284 exact, 134 numerical; 5/61/218 on 3/4/5 settings; final rule positivity 177, distinct_rays 107; 26 also certified with coincident rays; preloaded cores 32 exact, 21 with coincident rays; 0 of 134 numerical cores certified.
- The CLI `check_metric_power_cores.py 5 results/state.json` gives 284. With `--allow-coincident` it gives 26, at power limit 4 and at 6.
- Every stored certificate equals a fresh `find_obstruction(5, C, 6, True)` result (0 mismatches).
- All edges are valid and cross-setting, with no duplicates, and `settings_used` agrees with the edges.
- Every exact core is single-edge minimal at L = 6.
- All three run segments used `power_limit` 6.
- The followup SHA256SUMS still verify, so Astra's checker is unmodified.

**2. Independent reimplementation (exact).** `indep_check.py` is written from scratch and does not import `find_obstruction`.
- It records a justification for every derived fact.
- `verify_proof` re-checks each step of each contradiction against the rule definitions and the hypotheses. These are: HSET, K-orthogonality within a setting; HEDGE, the input edges; and DISTINCT.
- Results at L = 4, 6, 8 and 12: it certifies exactly the 284 cores labelled exact (identical index set) and none of the 134 numerical ones. All proofs pass verification (longest: 167 facts).
- With coincident rays allowed, it certifies exactly the same 26 indices.
- On the preloaded cores it finds 32 exact (the same indices) and 21 with coincident rays.
- On the archived cores, `find_obstruction` gives 7 + 25 exact and 6 + 15 with coincident rays at L = 4, 6 and 12.
- `example_proofs.txt` gives readable proofs for two cores, both checked by hand:
  - Core 5 is a distinct-ray argument: the pole rule gives A0 ∝ K⁻¹E0 and E0 ∝ K B0, so A0 ∝ B0.
  - Core 9 is a pure positivity argument: it derives A1 ∝ K²A2, while A1* K A2 = 0, which would make A2* K³ A2 = 0.

**3. Soundness of the rules (exact argument, plus a numerical test).**
- Each rule was re-derived by hand:
  - transport (TR): P(a,b,k) and O(b,c,q) give O(a,c,q−k);
  - composition (CMP): exponents add;
  - common perpendicular (CP): K^m a and K^p d both lie in span{b, K^t c}⊥. The two spanning vectors are independent either because O(b,c,s) holds for some s (then b = μK^j c would give c* K^(j+s) c = 0), or because t = 0 and the rays are distinct;
  - positivity, POS: O(a,b,m) and P(a,b,k) give b* K^(m+k) b = 0.
- Numerical test (`rule_soundness_test.py`): 12 random distinct-dependent exact cores were realized with coincident rays allowed (residual² ≤ 4e-27, cond G between 1.8 and 11).
  - Neither checker reports a contradiction there in coincident mode, as soundness requires.
  - Every derived fact holds at the realization: worst O violation 2.5e-13, worst P violation 4.4e-16.
- Monotonicity in the edge set: argued exactly (all rules are monotone, and the result depends only on whether the least fixpoint contains a contradiction). Tested empirically (`monotone_test.py`):
  - 1,420 random supersets of exact cores all stay obstructed;
  - 670 random subsets of numerical cores all stay unobstructed;
  - `find_obstruction` certifies 0 of 134 numerical cores at L = 6, 9 and 12.

**4. Adversarial realization search (numerical; a negative search).** `attack_realize.py` covers 24 exact cores: all 5 three-setting cores, 6 of the 26 coincident-certified cores, and 13 random distinct-dependent cores. It allows any positive-definite metric G (diagonal is WLOG) with cond G ≤ e^10, and runs 32 plain starts and 32 starts with a distinctness barrier (δ = 0.05).
- Distinct-dependent cores: every plain solution with residual² < 1e-20 has coincident rays (largest cross-setting ray distance 1.7e-14).
- With the barrier, the best residual² is at least 1.7e-10, with the barrier active.
- Coincident-certified cores: there is no realization at all (best residual² between 3e-12 and 5e-9, with cond G pushed up).
- No counterexample to any certificate was found.

## Where the claim is worded too strongly (minor)
- **The rule counts depend on scan order.** "Final rule positivity 177 / distinct_rays 107" is the first contradiction `find_obstruction` meets in its own scan order. On the same 284 cores, the reimplementation reports 145 positivity and 139 distinct as the first contradiction it meets. Also, 151 of the 177 positivity-final certificates still use distinct rays inside the common-perpendicular step; only the 26 coincident-certified cores avoid them.
- **"Certified non-exact at power limit 6" is loose wording.** What was shown is that none of the 134 numerical cores has a metric-power (find_obstruction) certificate at L = 6, nor at 9 or 12. That is not a proof that no exact unrealizability argument exists.
- **The L = 4 recheck is not independent.** It is the same `find_obstruction` code at a lower power limit, so it does not independently test that code's logic. `indep_check.py` supplies that independence.

## Files
- `indep_check.py`: reimplementation and proof verifier. Output: `indep_report.json` and `indep_check.log`.
- `print_proof.py`, `example_proofs.txt`: readable proofs.
- `rule_soundness_test.py`: output `rule_soundness_test.json` and `.log`.
- `monotone_test.py`: output `monotone_test.json`.
- `attack_realize.py`: output `attack_realize.json` and `.log`; `summarize_attack.py` condenses the log. `attack_realize_run1_crashed.log` is from a first run that stopped on a JSON int64 bug; the rerun repeats its cores.
- `rerun_summary.json`: rerun of the track's `summarize.py`.

To reproduce, from this folder (python = the venv interpreter):

    python -B indep_check.py ../../../state/cegar5x8/results/state.json indep_report.json ../../../state/cegar5x8/preload_cores.json
    python -B monotone_test.py ../../../state/cegar5x8/results/state.json monotone_test.json
    python -B rule_soundness_test.py ../../../state/cegar5x8/results/state.json rule_soundness_test.json 12
    python -B attack_realize.py ../../../state/cegar5x8/results/state.json attack_realize.json 32 420
