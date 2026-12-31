import Turns.ReversalRepeatDegreeValid
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The bond parameter made invertible on both sides of the spatial constant term -/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree

variable (K : Type*) [CommRing K]
abbrev L := Localization.Away (X : K⟦X⟧)
abbrev L3 := L (LaurentPolynomial (LaurentPolynomial (LaurentPolynomial K)))
def inc : K⟦X⟧ →+* L K := algebraMap K⟦X⟧ (L K)
def inc3 : Three K →+* L3 K := inc _
def inv : L K := IsLocalization.Away.invSelf (X : K⟦X⟧)
def inv3 : L3 K := inv _
def emb := PowerSeries.map (LaurentPolynomial.C.comp
  (LaurentPolynomial.C.comp (LaurentPolynomial.C (R := K))))
theorem X_inv : inc K X * inv K = 1 := IsLocalization.Away.mul_invSelf (S:=L K) (X : K⟦X⟧)
theorem X_inv3 : inc3 K X * inv3 K = 1 := X_inv _
theorem X_unit : IsUnit (inc K X) := IsUnit.of_mul_eq_one _ (X_inv K)
theorem X_unit3 : IsUnit (inc3 K X) := IsUnit.of_mul_eq_one _ (X_inv3 K)
def extRing : L K →+* L3 K :=
  IsLocalization.Away.lift (S:= L K) (X : K⟦X⟧) (g := (inc3 K).comp (emb K)) (by
    rw [RingHom.comp_apply,emb,map_X]; exact X_unit3 K)
theorem extRing_inc (a : K⟦X⟧) : extRing K (inc K a) = inc3 K (emb K a) := by
  exact IsLocalization.Away.lift_eq _ _ _
theorem extRing_X : extRing K (inc K X) = inc3 K X := by rw [extRing_inc,emb,map_X]
theorem extRing_inv : extRing K (inv K) = inv3 K := by
  apply (X_unit3 K).mul_left_cancel
  rw [X_inv3, ← extRing_X, ← map_mul, X_inv, map_one]
end Turns.Reversal.Spatial
