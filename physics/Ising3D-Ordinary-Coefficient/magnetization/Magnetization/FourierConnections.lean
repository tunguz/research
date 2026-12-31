import Magnetization.FourierPassage
import Magnetization.HotField
import Magnetization.Uniform

/-! # The Appendix A radius estimate on the full even sequence -/

open Ising3D Filter Topology Finset
noncomputable section
namespace Magnetization.Fourier

private theorem bound_list (hi : Quadratic) {K C h : ℝ} (hK : 0 < K)
    {N R : ℕ} (hb : ∀ u ∈ cube R, ∀ v ∈ cube R,
      green (infraEmbed (side N) (u-v)) ≤ (K*C) / (1 + dist u v))
    {ι : Type} (s : Finset ι) (p : ι → Site) (hp : ∀ i ∈ s, p i ∈ cube R) :
    (∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j)) ≤
      (∑ i ∈ s, ∑ j ∈ s, C / (1 + dist (p i) (p j))) +
        (s.card : ℝ)^2 * (deriv (torusMag K N) h / (side N : ℝ)^3) := by
  refine (list_infrared hi hK h N s p).trans (add_le_add_left ?_ _)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  refine (mul_le_mul_of_nonneg_left (hb _ (hp i hi) _ (hp j hj)) (by positivity : 0 ≤ K⁻¹)).trans_eq ?_
  rw [← mul_div_assoc, inv_mul_cancel_left₀ hK.ne']

/-- One bound controls all test vectors at radius R. The only error
term here is the contribution of the spatially constant mode. -/
private theorem connections (hi : Quadratic) (hc : Components)
    {K h C ε : ℝ} (hK : 0 < K) (hh : 0 < h) {N R : ℕ} (hR : 4*R < side N)
    (hb : ∀ u ∈ cube R, ∀ v ∈ cube R,
      green (infraEmbed (side N) (u-v)) ≤ (K*C) / (1 + dist u v))
    (he₁ : ((cube R).card : ℝ)^2 * (deriv (torusMag K N) h / (side N : ℝ)^3) ≤ ε)
    (he₂ : deriv (torusMag K N) h / (side N : ℝ)^3 ≤ ε) :
    Nonempty (Connections C h (torusMag K N h) (deriv (torusMag K N) h) ε R) := by
  obtain ⟨a, ha⟩ := hc.decompose hK hh hR
  refine ⟨{
    toCurrentData := a
    G := fun x y => C / (1 + dist x y)
    decay := fun _ _ => le_rfl
    infrared_cube := ?_
    infrared_path := ?_
  }⟩
  · rw [ha]
    exact (bound_list (h := h) hi hK hb (cube R) id (fun i hi => hi)).trans (add_le_add_right he₁ _)
  · intro i
    have hp (j : ℕ) (hj : j ∈ range (R+1)) : a.x i j ∈ cube R := by
      rw [cube_mem_norm, ← dist_zero_right, a.shell i j hj]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    rw [a.variance i, ha]
    have hx := bound_list (h := h) hi hK hb _ _ hp
    rw [card_range, Nat.cast_add, Nat.cast_one] at hx
    refine (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ ((R:ℝ)+1)^2)).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : ((R:ℝ)+1)^2 ≠ 0)]
    exact add_le_add_right he₂ _


theorem side_atTop : Tendsto side atTop atTop :=
  tendsto_atTop_mono (f := id) (by intro N; change N ≤ 2 * (N+2); omega) tendsto_id

/-- At fixed positive field we first take the volume limit with the
mass of the test vector fixed. -/
theorem constant_mode_of_limit {K h χ : ℝ}
    (hχ : Tendsto (fun N => deriv (torusMag K N) h) atTop (𝓝 χ)) (m : ℝ) :
    Tendsto (fun N => m^2 * (deriv (torusMag K N) h / (side N : ℝ)^3)) atTop (𝓝 0) := by
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp side_atTop
  have he : Tendsto (fun N => deriv (torusMag K N) h / (side N : ℝ)^3) atTop (𝓝 0) :=
    hχ.div_atTop (hd.atTop_pow₀ (by decide : 3 ≠ 0))
  simpa using he.const_mul (m^2)

/-- The bound from equation (chi) suffices to remove the constant mode,
before using convergence of the finite-volume derivatives. -/
theorem constant_mode (hc : Components) {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (m : ℝ) :
    Tendsto (fun N => m^2 * (deriv (torusMag K N) h / (side N : ℝ)^3)) atTop (𝓝 0) := by
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp side_atTop
  have he : Tendsto (fun N => (1 / h) / (side N : ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hd.atTop_pow₀ (by decide : 3 ≠ 0))
  have ht : Tendsto (fun N => deriv (torusMag K N) h / (side N : ℝ)^3) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
    · exact fun N => div_nonneg (hc.chi hK hh N).1 (by positivity)
    · exact fun N => div_le_div_of_nonneg_right
        ((le_div_iff₀' hh).mpr (hc.chi hK hh N).2) (by positivity)
  simpa using ht.const_mul (m^2)

private theorem eventually_connections (hi : Quadratic) (hc : Components)
    (hl : GreenLimit) {A : ℝ} (hd : Decay A) {K C h : ℝ} (hK : 0 < K)
    (hC : A+1 ≤ K*C) (hh : 0 < h)
    (R : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      Nonempty (Connections C h (torusMag K N h) (deriv (torusMag K N) h) ε R) := by
  intro ε hε
  have he : Tendsto (fun N => deriv (torusMag K N) h / (side N : ℝ)^3) atTop (𝓝 0) := by
    simpa using constant_mode hc hK hh 1
  filter_upwards [side_atTop.eventually (eventually_gt_atTop (4*R)), uniform_green hl hd R,
    (constant_mode hc hK hh ((cube R).card : ℝ)).eventually (gt_mem_nhds hε),
    he.eventually (gt_mem_nhds hε)] with N hr hb h₁ h₂
  exact connections hi hc hK hh hr
    (fun u hu v hv => (hb u hu v hv).trans (div_le_div_of_nonneg_right hC (by positivity)))
    (le_of_lt h₁) (le_of_lt h₂)

open IsingGalois

theorem radius_of_green (hi : Quadratic) (hc : Components) (hl : GreenLimit)
    {A : ℝ} (hA : 0 < A) (hd : Decay A) {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 0 < couplingOf y) (hh : 0 < h) (R : ℕ) (hR : 0 < R) :
    h * deriv (magnetization y) h ≤
      h * (1000 * ((A+1) / couplingOf y) * (R : ℝ)^2) +
      Real.sqrt ((A+1) / couplingOf y * (4 * (Real.log (Real.exp 1 * R) / R))) := by
  have hχ := tendsto_torusSusceptibility hy hh
  exact susceptibility_of_connections_precise (by positivity) hh (torusMag_pos hK.le hh)
    hχ R hR (eventually_connections hi hc hl hd hK (by rw [mul_div_cancel₀ _ hK.ne']) hh R)

private theorem cold (hi : Quadratic) (hc : Components) (hl : GreenLimit)
    {A : ℝ} (hA : 0 < A) (hd : Decay A) {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 1/6 ≤ couplingOf y) (hh : 0 < h) (R : ℕ) (hR : 0 < R) :
    h * deriv (magnetization y) h ≤
      1000 * (6*(A+1)) * (h * (R : ℝ)^2 + Real.sqrt (Real.log (Real.exp 1 * R) / R)) := by
  have hk : 0 < couplingOf y := by linarith
  have hχ := tendsto_torusSusceptibility hy hh
  refine susceptibility_of_connections (by linarith : 1 ≤ 6*(A+1)) hh
    (torusMag_pos hk.le hh) hχ R hR ?_
  exact eventually_connections hi hc hl hd hk (by nlinarith) hh R

theorem response_of_green (hi : Quadratic) (hc : Components) (hl : GreenLimit)
    {A : ℝ} (hA : 0 < A) (hd : Decay A) : FieldEstimate := by
  apply field_estimate_of_pointwise
  refine ⟨120 * (1000 * (6 * (A+1))), by positivity, fun y hy h hh => ?_⟩
  rcases le_total (couplingOf y) (1 / 6) with hK | hK
  · exact (hot_field_seven hy hK hh).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hh.1.le.trans (field_le_fieldRate hh)))
  · exact field_response (by positivity : 0 ≤ 1000 * (6 * (A+1)))
      (zero_field_remainder y hy.1 hy.2).1
      (fun _ ht => magnetization_differentiableAt hy ht.1)
      (fun _ ht => cold hi hc hl hA hd hy hK ht.1) hh

end Magnetization.Fourier
