import Turns.ReversalStraightMark

/-!
# Homogeneous terms of the Laurent model of the second straight chart
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open scoped Polynomial
variable {K : Type*} [CommRing K]

def layer (m : Finset (Fin 3)) (w : ℤ) (F : Rep K[X]) : Rep K :=
  .ofCoeff ((F.coeff.mapRange (Polynomial.eval 1) Polynomial.eval_zero).filter
    fun t => cost m t = w)

theorem layer_coeff (m : Finset (Fin 3)) (w : ℤ) (F : Rep K[X]) (t : Deg) :
    (layer m w F).coeff t = if cost m t = w then (F.coeff t).eval 1 else 0 := by
  simp [layer,Finsupp.filter_apply]

def cost0 (m : Finset (Fin 3)) (F : Rep K[X]) : Rep K := layer m 0 F

theorem cost0_coeff (m : Finset (Fin 3)) (F : Rep K[X]) (t : Deg) :
    (cost0 m F).coeff t = if cost m t = 0 then (F.coeff t).eval 1 else 0 :=
  layer_coeff ..

end Turns.Reversal.Straight.Mark
