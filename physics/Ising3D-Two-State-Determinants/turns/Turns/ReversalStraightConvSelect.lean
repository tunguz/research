import Turns.ReversalStraightFirstFaceLinear
import Turns.ReversalProjectionRows

/-! # Extracting the grading, explicit power and shift

Keep both the phase exponents and the moment variable in the selected row.
The outer Y-degree is unchanged.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole

variable {R : Type*} [CommRing R]

def select (F : Double (Explicit.A (R⟦X⟧))) (t a r : ℕ) : PS R :=
  PowerSeries.mk fun y => AddMonoidAlgebra.ofCoeff
    ((coeff t (coeff y F)).coeff.mapRange
      (fun f => PowerSeries.mk fun s => coeff r (coeff a (coeff s f)))
      (by ext1 s; simp))

theorem select_coeff (F : Double (Explicit.A (R⟦X⟧))) (t a r y : ℕ)
    (e : Exponents) (s : ℕ) :
    coeff s ((coeff y (select F t a r)).coeff e) =
      coeff r (coeff a (coeff s ((coeff t (coeff y F)).coeff e))) := by
  rw [select,coeff_mk,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.mapRange_apply,coeff_mk]

private theorem ps_ext {P Q : PS R}
    (h : ∀ y e s, coeff s ((coeff y P).coeff e) = coeff s ((coeff y Q).coeff e)) :
    P = Q := by
  ext1 y
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  exact h y e s

theorem select_poly (F : Double (Explicit.A (R⟦X⟧))) (h : Pole.Poly F) (t a r : ℕ) :
    Pole.Poly (select F t a r) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n, fun y hy => ?_⟩
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  rw [select_coeff,hn y hy]
  simp

theorem select_sub (F G : Double (Explicit.A (R⟦X⟧))) (t a r : ℕ) :
    select (F-G) t a r = select F t a r - select G t a r := by
  apply ps_ext
  intro y e s
  simp only [select_coeff,map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]

theorem select_add (F G : Double (Explicit.A (R⟦X⟧))) (t a r : ℕ) :
    select (F+G) t a r = select F t a r + select G t a r := by
  apply ps_ext
  intro y e s
  simp only [select_coeff,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

theorem select_mul_X (F : Double (Explicit.A (R⟦X⟧))) (t a r : ℕ) :
    select (F*X) t a r = select F t a r * X := by
  apply ps_ext
  intro y e s
  rw [select_coeff,← pow_one (X : Double (Explicit.A (R⟦X⟧))),coeff_mul_X_pow',
    ← pow_one (X : PS R),coeff_mul_X_pow']
  split
  · rw [select_coeff]
  · simp

theorem select_mul_V (F : Double (Explicit.A (R⟦X⟧))) (i : Fin 3) (t a r : ℕ) :
    select (F*C (C (V i))) t a r = select F t a r * C (V i) := by
  apply ps_ext
  intro y e s
  simp only [select_coeff,coeff_mul_C,V,AddMonoidAlgebra.coeff_mul_single_apply,mul_one]

end Turns.Reversal.Straight.First.Face.Linear
