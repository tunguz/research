import PositiveClassification

/-! Normalize the genuine volume coordinate [0,b] to [-1,1].
The second Killing basis vector scales inversely to the volume change.
The rods transform contravariantly, preserving their angular periods. -/
open Set Matrix BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.PositiveGlobal

local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1

def half (b : ℝ) := b/2
def back (b x : ℝ) := half b * (x+1)
def resize (b : ℝ) (d : OrbitData) : OrbitData where
  gamma := d.gamma ∘ back b
  g11 := d.g11 ∘ back b
  g12 := fun x => (half b)⁻¹ * d.g12 (back b x)
  g22 := fun x => ((half b)⁻¹)^2 * d.g22 (back b x)

def rod (b : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0,half b * u 1]

variable {b x Λ : ℝ} {d : OrbitData}

theorem half_pos (hb : 0 < b) : 0 < half b := by unfold half; positivity

theorem back_left (b : ℝ) : back b (-1) = 0 := by simp [back]
theorem back_right (b : ℝ) : back b 1 = b := by unfold back half; ring

theorem back_closed (hb : 0 < b) : MapsTo (back b) I (Icc 0 b) := by
  intro y hy
  rw [mem_Icc] at hy ⊢
  unfold back half
  constructor <;> nlinarith

theorem back_open (hb : 0 < b) : MapsTo (back b) J (Ioo 0 b) := by
  intro y hy
  rw [mem_Ioo] at hy ⊢
  unfold back half
  constructor <;> nlinarith

theorem det_change (b : ℝ) (d : OrbitData) :
    (resize b d).determinant = fun x => ((half b)⁻¹)^2 * d.determinant (back b x) := by
  funext t
  simp only [OrbitData.determinant,resize,Function.comp_apply]
  ring

theorem norm_change (hb : 0 < b) (d : OrbitData) (u : Fin 2 → ℝ) :
    (resize b d).axisNormSquared (rod b u) = d.axisNormSquared u ∘ back b := by
  funext t
  have hn := (half_pos hb).ne'
  simp [OrbitData.axisNormSquared, OrbitData.gram, mulVec_apply_eq_sum, dotProduct,
    Fin.sum_univ_two,resize,rod]
  field_simp

theorem within_change (hb : 0 < b) {f : ℝ → ℝ}
    (h : DifferentiableOn ℝ f (Icc 0 b)) (hx : x ∈ I) :
    HasDerivWithinAt (f ∘ back b) (derivWithin f (Icc 0 b) (back b x) * half b) I x := by
  have h1 : HasDerivAt (back b) (half b) x := by
    exact (((hasDerivAt_id' x).add_const 1).const_mul (half b)).congr_deriv (by ring)
  exact (h _ (back_closed hb hx)).hasDerivWithinAt.comp x h1.hasDerivWithinAt (back_closed hb)

theorem det_end (h : RegularSphericalData 0 b d) (hx : x ∈ I) :
    derivWithin (resize b d).determinant I x =
      derivWithin d.determinant (Icc 0 b) (back b x) / half b := by
  have hn := (half_pos h.interval_nonempty).ne'
  have a := within_change h.interval_nonempty
    ((PositiveReduction.smoothD h).differentiableOn (by simp)) hx
  rw [det_change]
  refine ((a.const_mul ((half b)⁻¹^2)).congr_deriv ?_).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) x hx)
  field_simp

theorem rod_change (h : RegularSphericalData 0 b d) (hx : x ∈ I)
    (hz : d.determinant (back b x) = 0)
    {u : Fin 2 → ℝ} (hr : RegularAxis 0 b (back b x) d u) :
    RegularAxis (-1) 1 x (resize b d) (rod b u) := by
  have hs := half_pos h.interval_nonempty
  have hn := hs.ne'
  constructor
  · have hp := hr.positive_trace
    have hq : 0 ≤ d.g11 (back b x) * d.g22 (back b x) := by
      unfold OrbitData.determinant at hz
      nlinarith [sq_nonneg (d.g12 (back b x))]
    have h₁ : 0 ≤ d.g11 (back b x) := by
      by_contra! hl
      nlinarith
    have h₂ : 0 ≤ d.g22 (back b x) := by
      by_contra! hl
      nlinarith
    change 0 < d.g11 (back b x) + ((half b)⁻¹)^2 * d.g22 (back b x)
    rcases h₁.eq_or_lt with he|hl
    · rw [← he,zero_add]
      exact mul_pos (by positivity) (by linarith)
    exact add_pos_of_pos_of_nonneg hl (by positivity)
  · have a := congrFun hr.collapses 0
    have c := congrFun hr.collapses 1
    simp [OrbitData.gram,mulVec_apply_eq_sum,Fin.sum_univ_two] at a c
    funext i
    fin_cases i <;> simp [OrbitData.gram,mulVec_apply_eq_sum,Fin.sum_univ_two,resize,rod]
    · field_simp
      exact a
    · field_simp
      rw [mul_zero]; exact c
  · have hnrm : DifferentiableOn ℝ (d.axisNormSquared u) (Icc 0 b) := by
      have hp := h.smooth_g11.differentiableOn (by simp)
      have hy := h.smooth_g12.differentiableOn (by simp)
      have hz' := h.smooth_g22.differentiableOn (by simp)
      change DifferentiableOn ℝ (fun t => d.axisNormSquared u t) _
      simp [OrbitData.axisNormSquared,OrbitData.gram,mulVec_apply_eq_sum,dotProduct,Fin.sum_univ_two]
      fun_prop
    rw [norm_change h.interval_nonempty,det_end h hx,
      (within_change h.interval_nonempty hnrm hx).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) x hx)]
    convert hr.no_conical_defect using 1
    field_simp

theorem regular (h : RegularSphericalData 0 b d) : RegularSphericalData (-1) 1 (resize b d) := by
  have hb := h.interval_nonempty
  have ha := back_closed hb
  have hs : ContDiffOn ℝ ∞ (back b) I := by unfold back; fun_prop
  have hp := half_pos hb
  have hl : (-1:ℝ) ∈ I := by norm_num
  have hu : (1:ℝ) ∈ I := by norm_num
  refine ⟨by norm_num,h.smooth_gamma.comp hs ha,h.smooth_g11.comp hs ha,
    contDiffOn_const.mul (h.smooth_g12.comp hs ha),
    contDiffOn_const.mul (h.smooth_g22.comp hs ha),
    fun _ hx => h.gamma_positive _ (ha hx),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := h.angular_positive _ (back_open hb hy)
    rw [det_change]
    exact ⟨h₁,mul_pos (by positivity) h₂⟩
  · simp only [det_change,back_left,back_right,h.determinant_zero,mul_zero,and_self]
  · rw [det_end h hl,det_end h hu,back_left,back_right]
    exact ⟨div_pos h.simple_zeros.1 hp,div_neg_of_neg_of_pos h.simple_zeros.2 hp⟩
  · obtain ⟨u,v,hu',hv,hi⟩ := h.independent_axes
    refine ⟨rod b u,rod b v,rod_change h hl ?_ ?_,rod_change h hu ?_ ?_,?_⟩
    · rw [back_left]; exact h.determinant_zero.1
    · rw [back_left]; exact hu'
    · rw [back_right]; exact h.determinant_zero.2
    · rw [back_right]; exact hv
    simp [rod]
    rw [show u 0 * (half b * v 1) - half b * u 1 * v 0 = half b * (u 0 * v 1 - u 1 * v 0) by ring]
    exact mul_ne_zero hp.ne' hi

#print axioms norm_change
#print axioms rod_change
#print axioms regular
end PC3461.PositiveGlobal
end
