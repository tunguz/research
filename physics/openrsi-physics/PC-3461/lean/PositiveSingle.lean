import PositiveProfiles

/- The single-spin boundary of the normalized positive family.
   The collapsing direction at +1 is the first Gram vector. -/
open Set Matrix BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveSingle
open PositiveProfiles

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

/-- Cancellation before evaluating at the axis gives a smooth second
    diagonal coefficient even though P and Q both vanish at +1. -/
def single (Λ s : ℝ) : OrbitData where
  gamma := fun x => 1+s*x
  g11 := angular Λ (Λ*(s-1)) 1 s
  g12 := fun _ => 0
  g22 := fun x => (1+x)/(s*(1-s))

variable {Λ s : ℝ}

/-- The smooth coefficient agrees on the entire interior with Q/(GP). -/
theorem g22_eq (hl : 0 < Λ) (hs : 0 < s) (hs1 : s < 1) {x : ℝ} (hx : x ∈ J) :
    (single Λ s).g22 x = ((1-x^2)*(Λ*(s-1)+3*Λ+Λ*s*x)/(1+s*x)) /
      angular Λ (Λ*(s-1)) 1 s x := by
  have am : |s| < 1 := by rwa [abs_of_pos hs]
  have pos : 0 < Λ*(s-1) + Λ*1 := by linarith [mul_pos hl hs]
  have edge : Λ*|s| ≤ Λ*(s-1) + Λ*1 := by
    rw [abs_of_pos hs]
    exact le_of_eq (by ring)
  obtain ⟨g, _, p, _⟩ := admissible hl am pos edge
  apply (eq_div_iff (p x hx).ne').mpr
  have g0 := (g x (Ioo_subset_Icc_self hx)).ne'
  have s0 := (sub_pos.mpr hs1).ne'
  simp only [single, angular]
  field_simp
  ring

private theorem norm_factor {D P : ℝ} (hp : 0 < D*P) :
    ∃ t : ℝ, 0 < t ∧ D * (t^2 * P) = 4 := by
  have ht := Real.sqrt_pos.mpr hp
  refine ⟨2/Real.sqrt (D*P), by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hp.le]
  calc
    _ = (D*P)*(2^2/(D*P)) := by ring
    _ = 4 := by rw [mul_div_cancel₀ _ hp.ne']; norm_num

/-- Opposite diagonal entries collapse at the two ends. Normalize each
    primitive vector by the corresponding one-sided derivative product. -/
private theorem diagonal {d : OrbitData}
    (hG : ContDiffOn ℝ ∞ d.gamma I) (hP : ContDiffOn ℝ ∞ d.g11 I)
    (hS : ContDiffOn ℝ ∞ d.g22 I) (hz : d.g12 = fun _ => 0)
    (g : ∀ x ∈ I, 0 < d.gamma x)
    (p : ∀ x ∈ J, 0 < d.g11 x) (r : ∀ x ∈ J, 0 < d.g22 x)
    (pl : 0 < d.g11 (-1)) (sl : d.g22 (-1) = 0)
    (pr : d.g11 1 = 0) (sr : 0 < d.g22 1)
    (ds : 0 < derivWithin d.g22 I (-1)) (dp : derivWithin d.g11 I 1 < 0) :
    RegularSphericalData (-1) 1 d := by
  have hab : (-1:ℝ) < 1 := by norm_num
  have lo : (-1:ℝ) ∈ I := by norm_num
  have hi : (1:ℝ) ∈ I := by norm_num
  have uniq := uniqueDiffOn_Icc hab
  have det : d.determinant = (fun x => d.g11 x * d.g22 x) := by
    funext x
    simp [OrbitData.determinant, hz]
  have hd {x : ℝ} (hx : x ∈ I) :
      derivWithin d.determinant I x =
        derivWithin d.g11 I x * d.g22 x + d.g11 x * derivWithin d.g22 I x := by
    rw [det]
    exact (((hP.differentiableOn (by simp) x hx).hasDerivWithinAt).fun_mul
      (hS.differentiableOn (by simp) x hx).hasDerivWithinAt).derivWithin (uniq x hx)
  have dl : 0 < derivWithin d.determinant I (-1) := by
    rw [hd lo, sl, mul_zero, zero_add]
    exact mul_pos pl ds
  have dr : derivWithin d.determinant I 1 < 0 := by
    rw [hd hi, pr, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos dp sr
  refine ⟨hab, hG, hP, hz.symm ▸ contDiffOn_const, hS, g, ?_, ?_, ⟨dl, dr⟩, ?_⟩
  · intro x hx
    rw [det]
    exact ⟨p x hx, mul_pos (p x hx) (r x hx)⟩
  · rw [det]
    simp [sl, pr]
  obtain ⟨t, ht, hl⟩ := norm_factor (mul_pos dl ds)
  obtain ⟨u, hu, hr⟩ := norm_factor (mul_pos_of_neg_of_neg dr dp)
  refine ⟨![0, t], ![u, 0], ?_, ?_, ?_⟩
  · refine ⟨by simpa [sl] using pl, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [OrbitData.gram, hz, sl, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    · have hn : d.axisNormSquared ![0, t] = (fun x => t^2*d.g22 x) := by
        funext x
        simp [OrbitData.axisNormSquared, OrbitData.gram, dotProduct,
          Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        ring
      have hs := (hS.differentiableOn (by simp) (-1) lo).hasDerivWithinAt
      rw [hn, (hs.const_mul (t^2)).derivWithin (uniq _ lo)]
      exact hl
  · refine ⟨by simpa [pr] using sr, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [OrbitData.gram, hz, pr, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    · have hn : d.axisNormSquared ![u, 0] = (fun x => u^2*d.g11 x) := by
        funext x
        simp [OrbitData.axisNormSquared, OrbitData.gram, dotProduct,
          Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        ring
      have hp := (hP.differentiableOn (by simp) 1 hi).hasDerivWithinAt
      rw [hn, (hp.const_mul (u^2)).derivWithin (uniq _ hi)]
      exact hr
  · change (0:ℝ)*0 - t*u ≠ 0
    simpa using (mul_pos ht hu).ne'

theorem regular (hl : 0 < Λ) (hs : 0 < s) (hs1 : s < 1) :
    RegularSphericalData (-1) 1 (single Λ s) := by
  have am : |s| < 1 := by rwa [abs_of_pos hs]
  have pos : 0 < Λ*(s-1) + Λ*1 := by linarith [mul_pos hl hs]
  have edge : Λ*|s| ≤ Λ*(s-1) + Λ*1 := by
    rw [abs_of_pos hs]
    exact le_of_eq (by ring)
  obtain ⟨g, _, p, _⟩ := admissible hl am pos edge
  have hlx := axis hl am pos edge (i := -1) (Or.inl rfl)
  have hrx := axis hl am pos edge (i := 1) (Or.inr rfl)
  have h0 : angular Λ (Λ*(s-1)) 1 s 1 = 0 := by
    rw [hrx.1]
    ring
  have hG : ContDiffOn ℝ ∞ (fun x : ℝ => 1+s*x) I := by fun_prop
  have hP : ContDiffOn ℝ ∞ (angular Λ (Λ*(s-1)) 1 s) I := by
    unfold angular
    exact ((contDiffOn_const.mul (hG.pow 2)).add contDiffOn_const).div
      hG (fun x hx => (g x hx).ne')
  have hs0 := mul_pos hs (sub_pos.mpr hs1)
  have hS : ContDiffOn ℝ ∞ (fun x : ℝ => (1+x)/(s*(1-s))) I :=
    (contDiffOn_const.add contDiffOn_id).div contDiffOn_const (fun _ _ => hs0.ne')
  refine diagonal hG hP hS rfl g p ?_ ?_ ?_ h0 ?_ ?_ ?_
  · intro x hx
    exact div_pos (by linarith [hx.1]) hs0
  · change 0 < angular Λ (Λ*(s-1)) 1 s (-1)
    rw [hlx.1]
    linarith [mul_pos hl hs]
  · simp [single]
  · exact div_pos (by norm_num) hs0
  · have hd := (((hasDerivAt_id' (-1:ℝ)).const_add 1).div_const (s*(1-s))).hasDerivWithinAt
        (s := I)
    change 0 < derivWithin (fun x : ℝ => (1+x)/(s*(1-s))) I (-1)
    rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) _ (by norm_num))]
    exact div_pos one_pos hs0
  · have gd := (g 1 (by norm_num)).ne'
    have hf : DifferentiableAt ℝ (angular Λ (Λ*(s-1)) 1 s) 1 := by
      unfold angular
      fun_prop (disch := exact gd)
    change derivWithin (angular Λ (Λ*(s-1)) 1 s) I 1 < 0
    rw [hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) _ (by norm_num))]
    simpa using hrx.2.2.2 h0

#print axioms g22_eq
#print axioms regular
end PC3461.PositiveSingle
end
