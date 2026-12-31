import Turns.ReversalPolesBridge
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The six straight variables in the common Laurent expansion -/
noncomputable section
namespace Turns.Reversal.Straight.Flux

variable (K : Type*) [CommRing K]

/-- The last variable records the radial degree. The other five variables
contribute weight two to the inner Laurent series. -/
def polymap : MvPolynomial (Fin 6) K →+* Graded (Phase K) :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp (scal K))
    (fun j => if h : j.val < 5 then PowerSeries.C (param K ⟨j.val,h⟩) else PowerSeries.X)

theorem polymap_X (i : Fin 5) :
    polymap K (MvPolynomial.X i.castSucc) = PowerSeries.C (param K i) := by
  rw [polymap, MvPolynomial.eval₂Hom_X', Fin.val_castSucc, dite_eq_left i.isLt]

theorem polymap_last : polymap K (MvPolynomial.X 5) = PowerSeries.X := by
  rw [polymap, MvPolynomial.eval₂Hom_X', dite_eq_right (by decide)]

theorem polymap_C (a : K) :
    polymap K (MvPolynomial.C a) = PowerSeries.C (scal K a) :=
  MvPolynomial.eval₂Hom_C _ _ _

end Turns.Reversal.Straight.Flux
