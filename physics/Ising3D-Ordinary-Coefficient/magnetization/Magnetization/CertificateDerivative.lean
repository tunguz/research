import Ising.Shared.Foundations.Prelude

/-!
The stationary choice of the outer-circle bound in §5. The two differentiated
terms have opposite coefficients of d′, using d² = 24sd + 25.
-/

noncomputable section

namespace Magnetization.Certificate.Outer

open Real

def d (s : ℝ) : ℝ := 12 * s + √(25 + 144 * s ^ 2)

def L (s : ℝ) : ℝ := arsinh (√(s * d s)) + 5 * arsinh (√(s / d s))

theorem d_pos {s : ℝ} (hs : 0 ≤ s) : 0 < d s := by
  unfold d
  positivity

theorem continuousOn_L : ContinuousOn L (Set.Icc (0 : ℝ) 1) := by
  have hd : Continuous d := by unfold d; fun_prop
  have he : ∀ x ∈ Set.Icc (0 : ℝ) 1, d x ≠ 0 := fun _ hx => (d_pos hx.1).ne'
  exact (continuous_id.mul hd).sqrt.arsinh.continuousOn.add
    (continuousOn_const.mul (continuousOn_id.div hd.continuousOn he).sqrt.arsinh)

theorem d_sq (s : ℝ) : d s ^ 2 = 24 * s * d s + 25 := by
  unfold d
  linarith [sq_sqrt (show 0 ≤ 25 + 144 * s ^ 2 by positivity)]

private theorem arsinh_sqrt {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) (h : 0 < f s) :
    HasDerivAt (fun x => arsinh (√(f x))) (f' / (2 * √(f s * (1 + f s)))) s := by
  have H := (hf.sqrt h.ne').arsinh
  rw [smul_eq_mul, sq_sqrt h.le] at H
  rw [sqrt_mul h.le, ← mul_assoc, ← div_div, div_eq_inv_mul]
  exact H

/-- The outer-circle derivative, with the second term's contribution
cancelling the dependence on the derivative of the auxiliary function d. -/
theorem hasDerivAt_L {s : ℝ} (hs : 0 < s) :
    HasDerivAt L (5 / √(s * d s + s ^ 2)) s := by
  have hd : 0 < d s := d_pos hs.le
  have hn : 25 + 144 * s ^ 2 ≠ 0 := by positivity
  have hd' : DifferentiableAt ℝ d s := by
    unfold d
    fun_prop
  have h₁ : √(s * d s * (1 + s * d s)) = d s / 5 * √(s * d s + s ^ 2) := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [mul_pow, div_pow, sq_sqrt (by positivity)]
    linarith only [congrArg (fun x : ℝ => (s * d s) * x) (d_sq s)]
  have h₂ : √(s / d s * (1 + s / d s)) = √(s * d s + s ^ 2) / d s := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  have hT := arsinh_sqrt ((hasDerivAt_id' s).mul hd'.hasDerivAt) (mul_pos hs hd)
  have hJ := arsinh_sqrt ((hasDerivAt_id' s).fun_div hd'.hasDerivAt hd.ne') (div_pos hs hd)
  have h := hT.add (hJ.const_mul 5)
  simp only [Pi.mul_apply, one_mul, h₁, h₂] at h
  convert h using 1
  · rfl
  · field_simp
    ring

theorem strictMonoOn_L : StrictMonoOn L (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_L fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' : 0 < s := hs.1
  have hd := d_pos hs'.le
  rw [(hasDerivAt_L hs').deriv]
  positivity

theorem L_one : L 1 = arsinh 5 + 5 * arsinh (1 / 5) := by
  have hd : d 1 = 25 := by
    have h : √(25 + 144 * (1:ℝ)^2) = 13 :=
      (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [d, h]
    norm_num
  have h₁ : √(1 * (25:ℝ)) = 5 :=
    (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h₂ : √(1 / (25:ℝ)) = 1 / 5 :=
    (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [L, hd, h₁, h₂]

/-- The boundary value of the harmonic majorant on the upper semicircle. -/
def U (s : ℝ) : ℝ := 4.2 * arsinh (√s) - 0.275 * (2 * s - 1) * √(s * (1 + s))

def m (s : ℝ) : ℝ := 4.2 - 0.275 * (8 * s ^ 2 + 4 * s - 1)

theorem hasDerivAt_U {s : ℝ} (hs : 0 < s) :
    HasDerivAt U (m s / (2 * √(s * (1 + s)))) s := by
  have hp : 0 < s * (1 + s) := by positivity
  have hi := hasDerivAt_id' s
  have h₁ := (arsinh_sqrt hi hs).const_mul 4.2
  have h₂ := (((hi.const_mul 2).sub_const 1).const_mul 0.275).mul
    ((hi.mul (hi.const_add 1)).sqrt hp.ne')
  have h := h₁.sub h₂
  simp only [Pi.mul_apply, one_mul, mul_one] at h
  convert h using 1
  · rfl
  · unfold m
    field_simp
    linarith only [sq_sqrt hp.le]

end Magnetization.Certificate.Outer
