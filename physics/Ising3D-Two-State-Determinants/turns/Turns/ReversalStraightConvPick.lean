import Turns.ReversalStraightTaylorGerm
import Turns.ReversalStraightFirstFaceSimple
import Turns.ReversalStraightFirstFaceMap

/-!
# Pulling a simple pole back to the straight Taylor coefficient

A parameter coefficient with exponent zero in coordinate 3 is unchanged
by setting that coordinate to zero. After this retraction the mixed
one-axis bound applies at arbitrary moment order. The linear factor
clearing the pole commutes with coefficient extraction.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments Turns.Projection

variable {R : Type*} [CommRing R]

private theorem pick_times_X (e : Taylor.Mon) (f : (Taylor.Vars R)⟦X⟧) :
    Taylor.pick e (f * X) = Taylor.pick e f * X := by
  ext1 n
  cases n with
  | zero =>
    rw [Taylor.pick_coeff,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      map_mul,map_mul,constantCoeff_X,constantCoeff_X,mul_zero,mul_zero]
    rfl
  | succ n =>
    rw [Taylor.pick_coeff,coeff_succ_mul_X,coeff_succ_mul_X,Taylor.pick_coeff]

theorem pick_clear (e : Taylor.Mon) (a : Taylor.Vars R) {f : (Taylor.Vars R)⟦X⟧}
    (h : Pole.Poly (f * (1-X))) : Pole.Poly (Taylor.pick e (C a * f) * (1-X)) := by
  have he : Taylor.pick e (C a * f) * (1-X) = Taylor.pick e (C a * (f * (1-X))) := by
    rw [← mul_assoc,mul_sub,mul_one,mul_sub,mul_one,map_sub,pick_times_X]
  rw [he]
  obtain ⟨n,hn⟩ := (Pole.Poly.const a).mul h
  refine ⟨n, fun j hj => ?_⟩
  rw [Taylor.pick_coeff,hn j hj]
  rfl

theorem linear_simple_of (K : Type*) [NormedField K] [CharZero K] (d : Exp) (h : d 3 = 0)
    (r : ℕ) (hs : ∀ (p E q : Taylor.Vars K), Pole.Poly (Mixed.row 1 0 p E q 1 (1,0,r) * (1-X))) :
    Pole.Poly (Taylor.pick (Finsupp.equivFunOnFinite.symm d)
      (C (Taylor.select (1,r,0) * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K (1,r,0) 1) * (1-X)) := by
  let w : Fin 6 → K := fun i => if i = 3 then 0 else 1
  have hw (j : Fin 6) (hj : d j ≠ 0) : w j = 1 :=
    ite_eq_right (fun (he : j = 3) => hj (by rw [he,h]))
  have hB : mark w (MvPolynomial.X 3) = 0 := by simp [mark_X,w]
  rw [← pick_mark w d hw,map_mul,map_C,Taylor.face,row_map,hB]
  exact pick_clear _ _ (hs _ _ _)

end Turns.Reversal.Straight.First.Face
