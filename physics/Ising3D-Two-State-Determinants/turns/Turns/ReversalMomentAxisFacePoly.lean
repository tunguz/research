import Turns.ReversalMomentAxisFaceCT

/-! # Polynomial in the degree marker for the two-axis log -/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open scoped LaurentPolynomial Polynomial
open AddMonoidAlgebra (single)

variable {R A : Type*} [CommRing R] [CommRing A]

private theorem bare_div (x y c u d t : R) :
    t ∣ 1 - LastPole.bare x y (c*t^2) (u*t) (d*t^2) := by
  refine ⟨-(x*c*t+y*c*t+x*y*c^2*t^3) + x*y*u^2*t +
    d*t*(x+y+x*y*(2*(c*t^2)+2*(u*t))), ?_⟩
  unfold LastPole.bare
  ring

namespace Face
variable (f : Face R A)

def pc (p : R) : Polynomial A⟦X⟧ := Polynomial.C (C (f.ι p)) * Polynomial.X

def delta (p e g b : R) : Polynomial A⟦X⟧ :=
  let t := Polynomial.C (X : A⟦X⟧)
  1 - LastPole.bare (Polynomial.C (C f.x)) (Polynomial.C (C f.y))
    ((2*f.pc p+8*f.pc e)*t^2) ((2*f.pc g*t+f.pc b)*t)
    (f.pc e*Polynomial.C (C f.z)*t^2)

theorem delta_zero (p e g b : R) : (f.delta p e g b).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [delta, pc, LastPole.bare]

theorem delta_dvd (p e g b : R) : Polynomial.C X ∣ f.delta p e g b :=
  bare_div _ _ _ _ _ _

theorem delta_coe (p e g b : R) :
    1-(↑(f.delta p e g b) : A⟦X⟧⟦X⟧) = f.reduced p e g b := by
  have h2 : (↑(2 : Polynomial A⟦X⟧) : A⟦X⟧⟦X⟧) = 2 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  have h8 : (↑(8 : Polynomial A⟦X⟧) : A⟦X⟧⟦X⟧) = 8 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 8
  simp only [delta, pc, LastPole.bare, reduced, center, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, h2,h8]
  ring

end Face

theorem phase_scalar (e : R) :
    LaurentPolynomial.C e * phaseD R =
      single 0 (2*e) + single 1 (-e) + single (-1) (-e) := by
  rw [phaseD, LaurentPolynomial.single_eq_C, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.single_eq_C_mul_T, map_neg, map_mul, map_ofNat]
  ring

theorem actual_eval (p e g b : R) :
    let σ := PowerSeries.map (mapVars R[T;T⁻¹])
    1 - ((actualFace R).delta p e g b).eval 1 =
      LastPole.bare (C (leftVar R[T;T⁻¹])) (C (rightVar R[T;T⁻¹]))
        (σ (LastPole.shift p e)) (σ (LastPole.middle b (2*g))) (σ (LastPole.inactiveD e)) := by
  dsimp only
  rw [LastPole.inactiveD, ← phase_scalar]
  simp only [Face.delta, Face.pc, actualFace, RingHom.comp_apply, LastPole.bare,
    LastPole.shift, LastPole.middle, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, sub_sub_cancel,
    LaurentPolynomial.single_eq_C, map_mul, map_C, map_X, map_pow,
    map_ofNat, map_add]
  ring

end Turns.ReversalMoment.Cone
