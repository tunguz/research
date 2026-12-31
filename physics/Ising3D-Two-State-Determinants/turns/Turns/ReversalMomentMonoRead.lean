import Turns.ReversalMomentResidueSingle
import Turns.ReversalMomentResidueActive

/-!
# One-dimensional reading of a bounded Laurent face

The weighted sum over exponents is supported on a polynomial's finite
support. This allows us to interchange this operation with the expansion
into individual Laurent monomials.
-/
noncomputable section
namespace Turns.ReversalMoment.Mono
open PowerSeries
open scoped Polynomial

variable {R B : Type*} [CommRing R] [CommRing B] (ct : B →+ R)

theorem read_finite (F : B[X]) :
    (Function.support (fun j : ℕ => (Nat.centralBinom (j-1) : R) * ct (F.coeff j))).Finite := by
  refine F.support.finite_toSet.subset fun j hj => ?_
  rw [Finset.mem_coe, Polynomial.mem_support_iff]
  intro he
  exact hj (by simp [he])

def read : B[X] →+ R where
  toFun F := ∑ᶠ j : ℕ, (Nat.centralBinom (j-1) : R) * ct (F.coeff j)
  map_zero' := by simp
  map_add' F G := by
    simp only [Polynomial.coeff_add,map_add,mul_add]
    exact finsum_add_distrib (read_finite ct F) (read_finite ct G)

theorem read_C_mul_X_pow (a : B) (n : ℕ) :
    read ct (Polynomial.C a * Polynomial.X ^ n) =
      (Nat.centralBinom (n-1) : R) * ct a := by
  dsimp only [read, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [finsum_eq_single _ n, Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i hi
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega),map_zero,mul_zero]

def readSeries (k : ℕ) : B[X]⟦X⟧ →+ R where
  toFun s := read ct (coeff k s)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem readSeries_C (a b c : B) (m n l w k : ℕ) :
    readSeries ct k (C (Polynomial.C a) *
      (C (Polynomial.X^m * (Polynomial.C b)^n * (Polynomial.C c)^l) * X^w)) =
      if k = w then (Nat.centralBinom (m-1) : R) * ct (a * b^n * c^l) else 0 := by
  dsimp only [readSeries, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← mul_assoc,← map_mul, coeff_C_mul_X_pow]
  split
  · rw [show Polynomial.C a * (Polynomial.X^m * (Polynomial.C b)^n * (Polynomial.C c)^l) =
      Polynomial.C (a*b^n*c^l)*Polynomial.X^m by simp [mul_assoc,mul_comm,mul_left_comm],
      read_C_mul_X_pow]
  · rw [map_zero]

end Turns.ReversalMoment.Mono
