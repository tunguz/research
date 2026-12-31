import Turns.ReversalStraightGrowthTensor

/-! # Expansion of a Laurent row at the second straight scale

The power series variable represents ρ. The factor ρⁿ prepaying the growth
at infinity clears the pole of every nonnegative Laurent monomial. Negative
powers use the unit ρ−x directly.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries
open scoped LaurentPolynomial PowerSeries

variable {K R : Type*} [CommRing K] [CommRing R]

def units (x : Rˣ) : R⟦X⟧ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (X-C x.val)) by simp [x.isUnit])).unit

theorem units_val (x : Rˣ) : (units x).val = X - C x.val := IsUnit.unit_spec _

def lift (φ : K →+* R) (x : Rˣ) (n : ℕ) : K[T;T⁻¹] →+ R⟦X⟧ where
  toFun f := f.coeff.sum fun k a =>
    C (φ a) * ((units x)^k : R⟦X⟧ˣ).val * X^((n:ℤ)-k).toNat
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intro; simp) (by intros; simp only [map_add,add_mul])

theorem lift_single (φ : K →+* R) (x : Rˣ) (n : ℕ) (k : ℤ) (a : K) :
    lift φ x n (AddMonoidAlgebra.single k a) =
      C (φ a) * ((units x)^k : R⟦X⟧ˣ).val * X^((n:ℤ)-k).toNat := by
  change (AddMonoidAlgebra.single k a : K[T;T⁻¹]).coeff.sum
    (fun j b => C (φ b) * ((units x)^j : R⟦X⟧ˣ).val * X^((n:ℤ)-j).toNat) = _
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem reconstruct (f : K[T;T⁻¹]) :
    f = ∑ k ∈ f.coeff.support, AddMonoidAlgebra.single k (f.coeff k) := by
  apply LaurentPolynomial.ext
  intro j
  rw [AddMonoidAlgebra.coeff_sum,Finset.sum_apply',sum_eq_single j]
  · rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]
  · intro i _ hi
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hi.symm]
  · intro hj
    rw [Finsupp.notMem_support_iff.mp hj,AddMonoidAlgebra.single_zero,
      AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

end Turns.Reversal.Straight.Infinity.Jet.Transform
