import DefDefs
import MagMGF
import PerCosh

/-! The zero-field susceptibility is controlled by the finite-volume pressure increment. -/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open private part_cosh cosh_tail from PerCosh
open private exp_pressure from MagMGF

private theorem cosh_quadratic (x : ℝ) : x^2 / 2 ≤ Real.cosh x - 1 := by
  simpa only [zero_add, mul_one, Nat.factorial_two, Nat.cast_ofNat] using
    le_hasSum (cosh_tail x) 0 (fun k _ =>
      div_nonneg (Even.pow_nonneg (even_two_mul _) x) (Nat.cast_nonneg _))

private theorem cosh_sum_bound {Ω : Type} [Fintype Ω] (w s : Ω → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (h : ℝ) :
    let f := fun t : ℝ => ∑ σ, w σ * Real.cosh (t * s σ)
    h^2 * deriv (deriv f) 0 ≤ 2 * (f h - f 0) := by
  intro f
  let g := fun t : ℝ => ∑ σ, w σ * (Real.sinh (t * s σ) * s σ)
  have df : deriv f = g := by
    funext t
    apply HasDerivAt.deriv
    refine HasDerivAt.fun_sum fun σ _ => ?_
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (s σ)).cosh.const_mul (w σ))
  have dg : HasDerivAt g (∑ σ, w σ * (s σ)^2) 0 := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    simpa only [one_mul, zero_mul, Real.cosh_zero, sq] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (s σ)).sinh.mul_const (s σ)).const_mul (w σ))
  rw [df, dg.deriv]
  unfold f
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [zero_mul, Real.cosh_zero]
  linarith only [mul_le_mul_of_nonneg_left (cosh_quadratic (h * s σ)) (hw σ)]

/-- Retaining the quadratic term of the spin-reversal average bounds the
zero-field susceptibility at any real probe field. -/
theorem chi_bound (n : ℕ) [NeZero n] (h : ℝ) :
    (n : ℝ)^3 * h^2 * chi n ≤
      2 * (Real.exp ((n : ℝ)^3 * (pressure h n - pressure 0 n)) - 1) := by
  have hn : (n : ℝ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hz : 0 < Z n 0 := part_pos _ _
  rw [exp_pressure, chi, dite_eq_right (NeZero.ne n), mul_comm ((n : ℝ)^3),
    mul_assoc, mul_div_cancel₀ _ hn, var0, div_sub_one hz.ne',
    ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hz.le
  have hZ : Z n = fun t => ∑ σ : T n → Bool, mass (J n) 0 σ *
      Real.cosh (t * ∑ i, sgn (σ i)) := by
    funext t
    rw [Z, part_cosh]
    exact Finset.sum_congr (congrArg (@Finset.univ (T n → Bool)) (Subsingleton.elim _ _))
      (fun _ _ => rfl)
  rw [hZ]
  exact cosh_sum_bound (mass (J n) 0) (fun σ => ∑ i, sgn (σ i))
    (fun σ => (mass_pos _ _ σ).le) h

end Ising3D.Per
