import EvansReflectEuler

/-! Smoothness of the scaled twenty-dimensional system at the conformal
end. Applying the indicial operator reduces the singular contribution
to the scalar Euler equation of weight three. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace PC3461.Evans.Reflect
open Pack

theorem smooth_system (A : Vec →L[ℝ] Vec) (ha : ∀ v, A (A v) = (-2:ℝ) • A v)
    (Y R : ℝ → Vec) (hy : ContinuousOn Y (Ico 0 1))
    (hr : ∀ n : ℕ, ContDiffOn ℝ n Y (Ico 0 1) → ContDiffOn ℝ n R (Ico 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Y (x⁻¹ • A (Y x) + R x) x) :
    ContDiffOn ℝ ∞ Y (Ico 0 1) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => rwa [Nat.cast_zero,contDiffOn_zero]
  | succ n ih =>
    have hR := hr n ih
    have hG := A.contDiff.comp_contDiffOn hR
    have hZ := A.continuous.comp_continuousOn hy
    refine contDiffOn_pi.mpr fun i => ?_
    let f (x : ℝ) := A (Y x) i
    let g (x : ℝ) := A (R x) i
    let S (x : ℝ) := if x = 0 then g 0 / 3 else f x / x
    have he (x : ℝ) (hx : 0 < x) : S x = f x / x := ite_eq_right hx.ne'
    have hf : ContinuousOn f (Ico 0 1) := continuousOn_pi.mp hZ i
    have hg : ContDiffOn ℝ n g (Ico 0 1) := contDiffOn_pi.mp hG i
    have hS : ContDiffOn ℝ n S (Ico 0 1) := by
      refine euler_regular n 3 (by decide) hg (by norm_num [S]) ?_ ?_
      · have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have ht := (hz.pow 2).mul (right_limit hf)
        norm_num at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hp : 0 < x := hx
        rw [he _ hp]
        field_simp
      · intro x hx
        have hp := hx.1
        have hF : HasDerivAt f (x⁻¹*(-2*f x)+g x) x := by
          have h := hasDerivAt_pi.mp (A.hasFDerivAt.comp_hasDerivAt x (hd x hx)) i
          simpa only [map_add,map_smul,ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
            Function.comp_apply] using h
        refine ((hF.div (hasDerivAt_id' x) hp.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
        · rw [he x hp]
          norm_num
          field_simp
          ring
        filter_upwards [Ioi_mem_nhds hp] with t ht
        exact he t ht
    refine smooth_step n (continuousOn_pi.mp hy i) ?_
      (hS.add (contDiffOn_pi.mp hR i))
    intro x hx
    have ht := hasDerivAt_pi.mp (hd _ hx) i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he x hx.1,div_eq_inv_mul] using! ht

#print axioms smooth_system
end PC3461.Evans.Reflect
