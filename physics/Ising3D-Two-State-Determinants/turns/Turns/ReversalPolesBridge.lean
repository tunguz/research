import Turns.ReversalPolesFlux
import Turns.ReversalProjectionMomentsCost
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# A common coefficient ring for the two straight-pole formulas

The inner variable measures half-powers of the longitudinal coordinate.
The five matrix parameters carry two of these units each, independent
of the three Laurent phases and of the outer radial variable.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux

abbrev Phase (K : Type*) [CommRing K] := ProjectionMoments.Phases (MvPolynomial (Fin 5) K)

variable (K : Type*) [CommRing K]

def x : (LaurentSeries (Phase K))ˣ where
  val := HahnSeries.single 2 1
  inv := HahnSeries.single (-2) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]

def W (j : Fin 3) : LaurentSeries (Phase K) :=
  HahnSeries.single 1 (ProjectionMoments.V j + ProjectionMoments.W j)

def U (j : Fin 3) : LaurentSeries (Phase K) :=
  HahnSeries.single 1 (ProjectionMoments.V j)

def Ui (j : Fin 3) : LaurentSeries (Phase K) :=
  HahnSeries.single (-1) (ProjectionMoments.W j)

def param (i : Fin 5) : LaurentSeries (Phase K) :=
  HahnSeries.single 2 (ProjectionMoments.const (MvPolynomial.X i))

def scal : K →+* LaurentSeries (Phase K) :=
  HahnSeries.C.comp (AddMonoidAlgebra.singleZeroRingHom.comp MvPolynomial.C)

theorem scal_apply (c : K) : scal K c =
    HahnSeries.single 0 (ProjectionMoments.const (MvPolynomial.C c)) := rfl

theorem x_val : (x K).val = HahnSeries.single 2 1 := rfl
theorem x_inv_val : ((x K)⁻¹).val = HahnSeries.single (-2) 1 := rfl

theorem U_mul_Ui (j : Fin 3) : U K j * Ui K j = 1 := by
  rw [U,Ui,HahnSeries.single_mul_single,add_neg_cancel,ProjectionMoments.VW,
    HahnSeries.single_zero_one]

theorem Ui_mul_U (j : Fin 3) : Ui K j * U K j = 1 :=
  (mul_comm _ _).trans (U_mul_Ui _ _)

theorem W_eq (j : Fin 3) : W K j = U K j + (x K).val * Ui K j := by
  rw [W,U,Ui,x_val,HahnSeries.single_mul_single,one_mul,show (2:ℤ)+ -1=1 by norm_num]
  simp

end Turns.Reversal.Straight.Flux
