import Magnetization

/-!
# Does the high-field series actually identify the signed polynomial?

Any family of real polynomials with the stated convergent expansion on the
open temperature interval agrees with the LLQS polynomials in positive orders.
The argument never assumes a degree bound or an arithmetic sign condition.
-/

open Polynomial Filter Topology IsingGalois
noncomputable section
namespace PaperAudit

private theorem head_zero {t : ℝ → ℝ} (hp : ∀ h > 0, 0 < t h)
    (ht : Tendsto t atTop (𝓝 0))
    (c : ℕ → ℝ) (hc : ∀ h > 0, HasSum (fun i => c i * t h ^ i) 0) :
    c 0 = 0 := by
  have hm := hp 1 zero_lt_one
  have hlim : Tendsto (fun h => ∑' i : ℕ, c i * t h ^ i) atTop
      (𝓝 (∑' i : ℕ, c i * (0:ℝ)^i)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun h i => c i * t h ^ i) (g := fun i => c i * (0:ℝ)^i)
      (hc 1 zero_lt_one).summable.norm (fun i => (ht.pow i).const_mul _) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (gt_mem_nhds hm)] with h hh hb i
    have hh' := hp h hh
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hh', abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh'.le (le_of_lt hb) _) (abs_nonneg _)
  rw [tsum_eq_single 0 (fun i hi => by simp [zero_pow hi]), pow_zero, mul_one] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  exact (hc h hh).tsum_eq.symm

private theorem zero_coeff {t : ℝ → ℝ} (hp : ∀ h > 0, 0 < t h)
    (ht : Tendsto t atTop (𝓝 0))
    (n : ℕ) (c : ℕ → ℝ) (hc : ∀ h > 0, HasSum (fun i => c i * t h ^ i) 0) :
    c n = 0 := by
  induction n generalizing c with
  | zero => exact head_zero hp ht c hc
  | succ n ih =>
    have h0 : c 0 = 0 := by
      exact head_zero hp ht c hc
    apply ih (fun i => c (i+1))
    intro h hh
    have hs := (hasSum_nat_add_iff' 1).mpr (hc h hh)
    rw [Finset.sum_range_one, h0, zero_mul, sub_zero] at hs
    have hd := hs.div_const (t h)
    rw [zero_div] at hd
    exact hd.congr_fun fun i => by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (hp h hh).ne']

def Expansion (P : ℕ → ℝ[X]) : Prop :=
  ∀ y ∈ Set.Ioo (0:ℝ) 1, ∀ h > (0:ℝ),
    HasSum (fun i : ℕ => (P (i+1)).eval y * ((1-y)/(4 * Real.cosh h ^ 2))^(i+1))
      ((magnetization y h / Real.tanh h - 1)/2)

theorem llqs_expansion : Expansion (fun n => (Bpoly n).map (algebraMap ℚ ℝ)) := by
  intro y hy h hh
  obtain ⟨hs, he⟩ := Magnetization.high_field_expansion ⟨hy.1, hy.2.le⟩ hh
  simp only [eval_map_algebraMap]
  rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hs.hasSum

theorem polynomial_unique {P : ℕ → ℝ[X]} (hP : Expansion P) {n : ℕ} (hn : 0 < n) :
    P n = (Bpoly n).map (algebraMap ℚ ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono ?_)
  intro y hy
  let t := fun h : ℝ => (1-y)/(4 * Real.cosh h ^ 2)
  have hp : ∀ h > (0:ℝ), 0 < t h := by
    intro h _
    exact div_pos (sub_pos.mpr hy.2) (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) _))
  have hcosh : Tendsto Real.cosh atTop atTop := by
    apply tendsto_atTop_mono _ (Real.tendsto_exp_atTop.const_mul_atTop
      (show (0:ℝ) < 1/2 by norm_num))
    intro h
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-h)]
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hcosh).const_mul_atTop
      (by norm_num : (0:ℝ) < 4))
  let c := fun i : ℕ =>
    (P (i+1)).eval y - ((Bpoly (i+1)).map (algebraMap ℚ ℝ)).eval y
  suffices c m = 0 from sub_eq_zero.mp this
  apply zero_coeff hp ht
  intro h hh
  have hd := ((hP y hy h hh).sub (llqs_expansion y hy h hh)).div_const (t h)
  rw [sub_self, zero_div] at hd
  refine hd.congr_fun fun i => ?_
  change c i * t h^i = (_ * t h^(i+1) - _ * t h^(i+1)) / t h
  rw [← sub_mul, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (hp h hh).ne']

end PaperAudit

#print axioms PaperAudit.llqs_expansion
#print axioms PaperAudit.polynomial_unique
