import Turns.ReversalMixedAuxSolutionU
import Turns.ReversalMixedAuxSolutionEmit

/-!
# Integral Euler rows along a formal axis solution

The finite diagonal in perturbation degree, thermal Euler derivative and
coefficient embedding commute. A polynomiality statement over the fraction
field is therefore sufficient to annihilate both grouped readings over the
valuation ring itself.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open PowerSeries Reversal.Poles Projection.Mixed Finset.HasAntidiagonal

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def axisRow (B Q e b : R) (P : R⟦X⟧) (N : ℕ) : R⟦X⟧ :=
  ∑ v ∈ Finset.range (N+1), ∑ i ∈ antidiagonal v,
    C (e^i.1*b^i.2) * slice (N-v) (row 1 (C B) P 1 (C Q) 1 (i.1,i.2,0))

theorem coeff_axisRow (B Q e b : R) (P : R⟦X⟧) (N n : ℕ) :
    coeff n (axisRow B Q e b P N) =
    ∑ v ∈ Finset.range (N+1), ∑ i ∈ antidiagonal v,
      e^i.1 * b^i.2 * coeff (N-v) (coeff n (row 1 (C B) P 1 (C Q) 1 (i.1,i.2,0))) := by
  simp only [axisRow,map_sum,coeff_C_mul,slice_coeff]

omit [Algebra ℚ R] in
theorem slice_euler (j : ℕ) (F : R⟦X⟧⟦X⟧) :
    slice j (X * d⁄dX F) = X * d⁄dX (slice j F) := by
  ext1 n
  rw [slice_coeff]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_derivative,coeff_derivative,slice_coeff]
    simp [mul_add,coeff_mul_natCast]

omit [Algebra ℚ R] in
theorem slice_euler_C (c : R) (j : ℕ) (F : R⟦X⟧⟦X⟧) :
    C c * slice j (X * d⁄dX F) = X * d⁄dX (C c * slice j F) := by
  rw [slice_euler,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero]
  ring

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

def axisDiag (x z e b : integers K) (Y : (integers K)⟦X⟧) (n : ℕ) :=
  ∑ v ∈ Finset.range (n+1), ∑ i ∈ antidiagonal v,
    C (e^i.1*b^i.2) * axisU x z Y i (n-v)

theorem axisDiag_map (x z e b : integers K) (Y : (integers K)⟦X⟧) (n : ℕ) :
    let φ := (integers K).subtype
    PowerSeries.map φ (axisDiag x z e b Y n) =
      X * d⁄dX (axisRow (φ (1+z)) (φ (1+x)) (φ e) (φ b)
        (PowerSeries.map φ (2+Y)) n) := by
  dsimp only
  simp only [axisDiag,axisU,axisRow,map_sum,map_mul,map_C,map_pow,map_slice,axisSub_eq_formal,
    coeffSeries_eval_series,eRow,Finset.mul_sum,map_add,map_one]
  simp only [← map_pow C,← map_mul C,slice_euler_C]

omit [CharZero K] in
theorem polynomial_right {f : (integers K)⟦X⟧} {q : Polynomial K}
    (h : PowerSeries.map (integers K).subtype f = X * d⁄dX (q:K⟦X⟧)) :
    f ∈ (Match.g₁ K).split.right := by
  apply (Match.g₁ K).right_iff.mpr
  refine ⟨1,(Match.g₁ K).away.one_mem,?_⟩
  unfold Decay.Regular
  rw [Polynomial.coe_one,mul_one]
  rw [derivative_coe,← Polynomial.coe_X,← Polynomial.coe_mul] at h
  apply Decay.FiniteTail.polynomial
  refine ⟨(Polynomial.X * Polynomial.derivative q).natDegree + 1,fun n hn => ?_⟩
  apply (integers K).subtype_injective
  rw [← coeff_map,h,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hn,map_zero]

end Turns.ReversalMixed.Implicit
