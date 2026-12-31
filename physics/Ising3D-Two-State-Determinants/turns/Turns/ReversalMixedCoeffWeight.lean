import Turns.ReversalMixedCoeffDiag
import Turns.ReversalProjectionMomentsHomogeneous

/-!
# Extracting weighted Euler rows from the homogeneous logarithm

The grading parameter of the homogeneous formula is an indeterminate.
Extracting exactly its N-th coefficient gives a finite sum over the three
small parameter degrees. The unrelated formal curve used in the next
step is kept inside the coefficient ring in this calculation.
-/
noncomputable section
namespace Turns.Projection.Mixed
open PowerSeries Finset Reversal.ProjectionMoments.Pole Explicit

variable {R : Type*} [CommRing R]

section
variable [Algebra ℚ R] (M B P Q E ρ ℓ : R)

theorem diag3_packed (N m : ℕ) :
    PowerSeries.map (diag3 E ℓ ρ) (packed M B P 1 Q N m) =
      C (X^N) * PowerSeries.map C (nonnegative M B ρ ℓ (E*P) E (E*Q) N m) := by
  rw [packed,Jet.origin_map,Jet.origin_map]
  simp only [map_mul,diag3_X,diag3_CX,diag3_CCX,diag3_CCC,map_one,mul_one,mul_assoc]
  exact nonnegative_homogeneous (C M) (C B) (C ρ) (C ℓ) (C E * C P) (C E)
    (C E * C Q) X N m

theorem weighted_row (N m : ℕ) :
    nonnegative M B ρ ℓ (E*P) E (E*Q) N m =
      ∑ a ∈ antidiagonal N, ∑ b ∈ antidiagonal a.2,
        C (E^a.1 * ℓ^b.1 * ρ^b.2) * row M B P 1 Q m (a.1,b.1,b.2) := by
  ext1 n
  have h := congrArg (coeff n) (diag3_packed M B P Q E ρ ℓ N m)
  rw [coeff_map,coeff_C_mul,coeff_map] at h
  have g := congrArg (coeff N) h
  rw [diag3_coeff,coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul] at g
  rw [← g,map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [map_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [coeff_C_mul,row,slice_coeff,slice_coeff,slice_coeff]
  have eq : a.1+b.1+b.2 = N := by
    rw [add_assoc,mem_antidiagonal.mp hb,mem_antidiagonal.mp ha]
  rw [eq]

theorem weighted_eRow (N m : ℕ) :
    X * d⁄dX (nonnegative M B ρ ℓ (E*P) E (E*Q) N m) =
      ∑ a ∈ antidiagonal N, ∑ b ∈ antidiagonal a.2,
        C (E^a.1 * ℓ^b.1 * ρ^b.2) * eRow M B P 1 Q m (a.1,b.1,b.2) := by
  rw [weighted_row]
  simp only [map_sum,mul_sum,Derivation.leibniz,derivative_C,smul_eq_mul,mul_zero,add_zero,eRow]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

end

theorem slice_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → R⟦X⟧⟦X⟧) :
    slice d (∑ i ∈ s, f i) = ∑ i ∈ s, slice d (f i) := by
  ext1 n
  simp only [slice_coeff,map_sum]

theorem slice_scale (d : ℕ) (a : R) (f : R⟦X⟧⟦X⟧) :
    slice d (C (C a) * f) = C a * slice d f := by
  ext1 n
  simp only [slice_coeff,coeff_C_mul]

theorem eRow_diagonal [Algebra ℚ R] (B P Q : R⟦X⟧) (E ρ ℓ : R) (m n : ℕ) :
    X * d⁄dX (∑ i ∈ antidiagonal n, slice i.1
      (nonnegative 1 B (C ρ) (C ℓ) (C E*P) (C E) (C E*Q) i.2 m)) =
      ∑ i ∈ antidiagonal n, ∑ a ∈ antidiagonal i.2, ∑ b ∈ antidiagonal a.2,
        C (E^a.1 * ℓ^b.1 * ρ^b.2) * slice i.1 (eRow 1 B P 1 Q m (a.1,b.1,b.2)) := by
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [slice_deriv,weighted_eRow]
  simp only [slice_sum,← map_pow,← map_mul,slice_scale]

end Turns.Projection.Mixed
