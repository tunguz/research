import Turns.ReversalNormCalcDigit
import Turns.Walk
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Integral Laurent lifts of the seven isolated determinants -/

noncomputable section
namespace Turns.ReversalNorm
open PowerSeries

def ax (i : Fin 3) : Phase :=
  AddMonoidAlgebra.single (Walk.step (i,true)) 1 +
    AddMonoidAlgebra.single (Walk.step (i,false)) 1

def liftCoeff (j : Fin 7) (n : ℕ) : Phase :=
  ((row j.val n).map (fun ⟨a,b,c,v⟩ => (v:Phase) * (ax 0)^a * (ax 1)^b * (ax 2)^c)).sum

def liftDet (j : Fin 7) : PowerSeries Phase := 1 - PowerSeries.mk (liftCoeff j)

theorem liftCoeff_zero (j : Fin 7) : liftCoeff j 0 = 0 := by
  fin_cases j <;> rfl

theorem liftCoeff_large (j : Fin 7) (n : ℕ) (hn : 12 < n) : liftCoeff j n = 0 := by
  have hg : row j.val n = [] := by
    unfold row
    split <;> first | rfl | omega
  rw [liftCoeff, hg]
  rfl

theorem liftDet_one (j : Fin 7) : constantCoeff (liftDet j) = 1 := by
  rw [liftDet, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
    liftCoeff_zero, sub_zero]

end Turns.ReversalNorm
