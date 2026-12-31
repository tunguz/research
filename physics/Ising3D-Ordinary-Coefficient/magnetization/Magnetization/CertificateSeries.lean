import Magnetization.CertificateDegree

/-!
# The activity series along plus cubes

The finite logarithmic derivative is a finite sum over zeros with
multiplicities. Geometric expansion gives the actual series on the
zero-free disk. The uniform estimate of Section 5 permits summation to
commute with the thermodynamic limit everywhere inside that disk.
-/

noncomputable section
namespace Magnetization.Certificate

open Ising3D IsingGalois Polynomial Filter Topology

private theorem pole_sum (z : ℂ) (S : Multiset ℂ) (h : ∀ r ∈ S, ‖z‖ < ‖r‖) :
    HasSum (fun j : ℕ ↦ -(S.map (fun r ↦ r⁻¹ ^ (j+1))).sum * z^(j+1))
      (z * (S.map (fun r ↦ 1 / (z-r))).sum) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    have hr := h r (Multiset.mem_cons_self ..)
    have hr0 : r ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hr)
    have hz : z - r ≠ 0 := sub_ne_zero.mpr (fun he ↦ hr.ne (congrArg norm he))
    have hq : ‖z/r‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hr0)]
      exact hr
    have hs := ((hasSum_geometric_of_norm_lt_one hq).mul_right (z/r)).neg
    have ht := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    convert hs.add ht using 1
    · funext j
      rw [Multiset.map_cons, Multiset.sum_cons, ← pow_succ, div_eq_mul_inv, mul_pow]
      ring
    · rw [Multiset.map_cons, Multiset.sum_cons, mul_add]
      congr 1
      rw [show 1 - z/r = -(z-r)/r by field_simp; ring]
      field_simp

/-- The normalized finite Euler derivative of the partition polynomial. -/
def eulerMean (A : Finset Site) (Y z : ℂ) : ℂ :=
  z * ((derivative (activity A Y)).eval z / (activity A Y).eval z) / A.card

private theorem frequency_series {A : Finset Site} {Y z : ℂ}
    (hf : ∀ w : ℂ, ‖w‖ ≤ ‖z‖ → (activity A Y).eval w ≠ 0) :
    HasSum (fun j : ℕ ↦ frequency A (j+1) Y * z^(j+1)) (eulerMean A Y z) := by
  have h0 : (activity A Y).coeff 0 = 1 := by
    rw [activity, coeff_map, Inner.boxQ_coeff_zero, map_one]
  rw [eulerMean, (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero (hf z le_rfl)]
  have ht := pole_sum z (activity A Y).roots
    (fun r hr ↦ lt_of_not_ge (fun he ↦ hf r he (isRoot_of_mem_roots hr)))
  convert ht.div_const (A.card : ℂ) using 1
  funext j
  rw [frequency, Outer.logDerivCoeff_eq_sum _ h0 (Nat.succ_pos _), div_mul_eq_mul_div]

theorem cubic_series {A : Finset Site} (hA : A.Nonempty) {Y z : ℂ} (hY : ‖Y‖ < 1)
    (hz : ‖z‖ < Real.exp (-(0.99 * diskGrowth Y))) :
    HasSum (fun j : ℕ ↦ frequency A (j+1) Y * z^(j+1)) (eulerMean A Y z) :=
  frequency_series (fun w hw ↦ (cubic_disk hA hY).2 w (hw.trans_lt hz))

/-- At fixed complex temperature the geometric majorant does not depend on
the volume, so the series passes to the limit in increasing plus cubes. -/
theorem cubic_series_limit {Y z : ℂ} (hY : ‖Y‖ < 1)
    (hz : ‖z‖ < Real.exp (-(0.99 * diskGrowth Y))) :
    Tendsto (fun L : ℕ ↦ eulerMean (lowT_cube L) Y z) atTop
      (𝓝 (∑' j : ℕ, -(exAE_q (j+1)).eval₂ (Int.castRingHom ℂ) Y * z^(j+1))) := by
  let r := ‖z‖ * Real.exp (0.99 * diskGrowth Y)
  have hr : r < 1 := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at hz
    exact hz
  have hs := (summable_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) hr).mul_right r
  have hA : ∀ᶠ L : ℕ in atTop, (lowT_cube L).Nonempty := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    rw [← Finset.card_pos, lowT_cube, card_box]
    positivity
  refine Tendsto.congr' ?_ (tendsto_tsum_of_dominated_convergence
    (f := fun L j ↦ frequency (lowT_cube L) (j+1) Y * z^(j+1)) hs ?_ ?_)
  · filter_upwards [hA] with L hL
    exact (cubic_series hL hY hz).tsum_eq
  · intro j
    exact (plus_eval_limit (Nat.succ_pos j) Y).mul_const _
  · filter_upwards [hA] with L hL
    intro j
    rw [norm_mul, norm_pow, ← pow_succ]
    refine (mul_le_mul_of_nonneg_right ((cubic_disk hL hY).1 _ (Nat.succ_pos j))
      (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    unfold r
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (‖z‖ ^ (j+1))]
    congr 2
    ring

end Magnetization.Certificate
