import Magnetization.RealModel
import Magnetization.GroupModel
import Magnetization.Temperature

/-! Section 4 for the concrete smooth cutoff in Groups.lean.
The index i = 0 is the initial group, since the ordinary window (1, 1.001²)
contains no positive integer. Empty windows at other scales are harmless. -/

open Magnetization Polynomial
noncomputable section
namespace PaperAudit

/-- The paper's L_a, with the scale a supplied separately. -/
def blockSize (n : ℕ) (a : ℝ) : ℝ :=
  Real.exp (-0.999 * n * entropy (a/n)) * scaleRatio n a * response (1 / Real.sqrt n)

/-- Both real block bounds with a common constant, including y = 1. -/
theorem real_block :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
      let a := (1.001:ℝ)^i
      sSup ((fun y => |(frequencyGroup amplitude n i).eval y|) '' Set.Icc (0:ℝ) 1)
        ≤ C * blockSize n a ∧
      (∑ j ∈ Finset.Icc 1 n, |groupCoeff n i j|) ≤
        C * a * Real.exp (-0.999 * n * entropy (a/n)) := by
  obtain ⟨A,hA,hr⟩ := real_groups
  let C := max A 24000
  have hC : A ≤ C := le_max_left _ _
  refine ⟨C, hA.trans_le hC, fun n hn i hi => ?_⟩
  intro a
  have hd := response_at_scale_nonneg n hn
  have hs := scaleRatio_pos (n := (n:ℝ)) (a := a) (by positivity) (by unfold a; positivity)
  constructor
  · refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hc : IsClosed {x : ℝ | |(frequencyGroup amplitude n i).eval x| ≤ C * blockSize n a} :=
      isClosed_le (frequencyGroup amplitude n i).continuous.abs continuous_const
    rw [← closure_Ico zero_ne_one] at hy
    refine closure_minimal ?_ hc hy
    intro x hx
    apply (hr n hn i hi x hx).trans
    rw [blockSize, ← mul_assoc, ← mul_assoc]
    change A * _ * scaleRatio n a * _ ≤ _
    gcongr
  · apply (groupCoeff_sum_le hn i).trans
    have : (24000:ℝ) ≤ C := le_max_right _ _
    unfold a
    gcongr

/-- Interpolation on the full open disk for each actual group. -/
theorem complex_block :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
      let a := (1.001:ℝ)^i
      ∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y (frequencyGroup amplitude n i)‖ ≤
        C * blockSize n a * Real.exp (0.995 * a * diskGrowth Y) := by
  obtain ⟨A,hA,hr⟩ := real_groups
  obtain ⟨B,hB,h⟩ := interpolate_polynomial
  let C := max A 96000
  have hC : A ≤ C := le_max_left _ _
  have hp := hA.trans_le hC
  refine ⟨B*C, by positivity, fun n hn i hi => ?_⟩
  intro a Y hY
  have hn' : (0:ℝ) < n := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hs := scaleRatio_pos hn' ha
  have hd := response_at_scale_nonneg n hn
  have hL : 0 ≤ C * blockSize n a := by unfold blockSize; positivity
  rw [mul_assoc B C]
  refine h ha.le hL (fun x hx => ?_) (fun Z hZ => ?_) Y hY
  · apply (hr n hn i hi x hx).trans
    rw [blockSize, ← mul_assoc, ← mul_assoc]
    change A * _ * scaleRatio n a * _ ≤ _
    gcongr
  · have hc : 48000 / (1/2:ℝ) ≤ C := by norm_num; exact le_max_right _ _
    rw [blockSize, ← mul_assoc C, ← mul_assoc C]
    exact frequencyGroup_growth_scaled hn i hZ
      (fun j hj => complex_temperature j (Finset.mem_Icc.mp hj).1 Z hZ)
      (Real.sqrt_pos.mpr hn') (by norm_num : 0 < (1/2:ℝ)) (response_at_scale n hn) hc

/-- TaylorBounds spells out the two derivative bounds on the closed disk
and real interval, with the entropy factor included in the exponential. -/
theorem block_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
      let a := (1.001:ℝ)^i
      TaylorBounds (frequencyGroup amplitude n i) n a
        (C * response (1 / Real.sqrt n) * a^2 * scaleRatio n a) := by
  obtain ⟨A,hA,hg⟩ := complex_block
  obtain ⟨B,hB,h⟩ := disk_derivative_bound
  refine ⟨B*A, by positivity, fun n hn i hi => ?_⟩
  intro a
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hs := scaleRatio_pos (n := (n:ℝ)) (by positivity) (zero_lt_one.trans_le ha)
  have hd := response_at_scale_nonneg n hn
  have hL : 0 ≤ A * blockSize n a := by unfold blockSize; positivity
  refine TaylorBounds.of_complex (by positivity) fun z hz => ?_
  have H := h ha hL (hg n hn i hi) z hz
  rw [diskGrowth, norm_pow] at H
  refine H.trans_eq ?_
  rw [sub_eq_add_neg _ (0.999 * n * entropy (a/n)), Real.exp_add]
  unfold blockSize
  ring_nf

/-- The derivative estimates with the paper's prefactor and supremum. -/
theorem derivative_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
      let a := (1.001:ℝ)^i
      let T := frequencyGroup amplitude n i
      (∀ w : ℂ, ‖w‖ ≤ Real.sqrt (3/4) →
        ‖aeval w (T.comp (X^2)).derivative.derivative‖ ≤
          C * a^2 * blockSize n a * Real.exp (0.995 * a * diskGrowth (w^2))) ∧
      sSup ((fun r => |T.derivative.eval r|) '' Set.Icc (0:ℝ) (3/4)) ≤
        C * a^2 * blockSize n a := by
  obtain ⟨C,hC,h⟩ := block_derivatives
  refine ⟨C,hC,fun n hn i hi => ?_⟩
  intro a T
  have ht := h n hn i hi
  constructor
  · intro w hw
    refine (ht.complex_deriv w ((Real.le_sqrt (norm_nonneg w) (by norm_num)).mp hw)).trans_eq ?_
    rw [diskGrowth, norm_pow, sub_eq_add_neg _ (0.999 * n * entropy (a/n)), Real.exp_add]
    unfold blockSize a
    ring_nf
  · refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨r,hr,rfl⟩
    refine (ht.real_deriv r hr).trans_eq ?_
    unfold blockSize a
    ring

/-- Inversion and rounding for each actual group, including column zero. -/
theorem block_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, (1.001:ℝ)^i ≤ n →
      ∀ y ∈ Set.Icc (0:ℝ) (3/4),
        |extract n (column n y) (frequencyGroup amplitude n i) -
          (frequencyGroup amplitude n i).eval y| ≤
            C * response (1 / Real.sqrt n) * blockCost n (1.001^i) := by
  obtain ⟨A,hA,hd⟩ := block_derivatives
  obtain ⟨B,hB,h⟩ := inversion_bound
  refine ⟨B*A, by positivity, fun n hn i hi y hy => ?_⟩
  rw [mul_assoc B A]
  exact h hn (by positivity) hi (mul_nonneg hA.le (response_at_scale_nonneg n hn))
    hy (hd n hn i hi)

#print axioms real_block
#print axioms complex_block
#print axioms block_derivatives
#print axioms derivative_sup
#print axioms block_inversion

end PaperAudit
