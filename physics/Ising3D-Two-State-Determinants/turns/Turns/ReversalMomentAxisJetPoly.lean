import Turns.ReversalMomentAxisJetSymbol
import Turns.ReversalMomentAxisDualRead
import Turns.ReversalMomentExactTraceSum

/-!
# Removing the single-axis marker

Every term of this first-order symbol carries positive weight. Hence
the sum over total degrees is a finite sum at each requested weight,
even before the two inactive Laurent coefficient extractions.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries TrivSqZeroExt

namespace Jet
variable {R A : Type*} [CommRing R] [CommRing A] (f : Jet R A)

def pc (p : R) : Polynomial A⟦X⟧ := Polynomial.C (C (f.ι p)) * Polynomial.X

def delta (p e g b : R) : Polynomial A⟦X⟧ :=
  complement (f.pc p) (f.pc e) (f.pc g) (f.pc b)
    (Polynomial.C (C f.y)) (Polynomial.C (C f.z)) (Polynomial.C (C f.ε)) (Polynomial.C X)

theorem delta_zero (p e g b : R) : (f.delta p e g b).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [delta, pc, complement]

theorem delta_dvd (p e g b : R) : Polynomial.C X ∣ f.delta p e g b := by
  unfold delta complement
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _)

theorem delta_coe (p e g b : R) :
    1-(↑(f.delta p e g b) : A⟦X⟧⟦X⟧) = f.reduced p e g b := by
  have h₂ : (↑(2 : Polynomial A⟦X⟧) : A⟦X⟧⟦X⟧) = 2 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  have h₄ : (↑(4 : Polynomial A⟦X⟧) : A⟦X⟧⟦X⟧) = 4 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 4
  have h₈ : (↑(8 : Polynomial A⟦X⟧) : A⟦X⟧⟦X⟧) = 8 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 8
  simp only [delta, pc, complement, reduced, center, eps, Polynomial.coe_sub,
    Polynomial.coe_neg, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, h₂,h₄,h₈]

theorem delta_eval (p e g b : R) :
    (f.delta p e g b).eval 1 = C (-(2*f.ι p + 8*f.ι e) + f.ι e*(f.y+f.z) +
      f.ε * (2*f.ι p + 8*f.ι e - 2*(f.ι b)^2)) * X^2 +
      C (f.ε * (-(f.ι b) * (f.ι e * (f.y+f.z) + 4*f.ι g))) * X^3 := by
  simp only [delta, pc, complement, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat,
    map_neg,map_add,map_mul,map_pow,map_sub,map_ofNat,mul_one]

end Jet

variable {K : Type*} [Field K]

def actualJet (v : K⟦X⟧) : Jet K (DualNumber (Inactive K)) :=
  ⟨(inlHom _ _).comp (inactiveC K), inr 1, by rw [sq, inr_mul_inr],
   inl (inactiveD v (1,0)), inl (inactiveD v (0,1))⟩

variable [CharZero K]

private theorem jet_identity {R : Type*} [CommRing R] (p e g b y z : R) :
    let ι := inlHom R R
    let ε := (inr 1 : DualNumber R);
    -(2*ι p + 8*ι e) + ι e*(ι y+ι z) + ε * (2*ι p + 8*ι e - 2*(ι b)^2) =
      inl (-(2*p + 8*e) + e*(y+z)) + inr (2*p+8*e-2*b^2) ∧
      ε * (-(ι b) * (ι e * (ι y+ι z) + 4*ι g)) =
      inr (-b * ((-(2*p + 8*e) + e*(y+z)) + (2*p+8*e+4*g))) := by
  dsimp only
  constructor <;> apply TrivSqZeroExt.ext <;>
    simp [show (2:DualNumber R) = inl (2:R) from (map_ofNat (inlHom R R) 2).symm,
      show (4:DualNumber R) = inl (4:R) from (map_ofNat (inlHom R R) 4).symm,
      show (8:DualNumber R) = inl (8:R) from (map_ofNat (inlHom R R) 8).symm]
  ring

theorem jet_eval (p e g b : K) (v : K⟦X⟧) :
    logOf (1-((actualJet v).delta p e g b).eval 1) =
      dualLog (rootA p e v) (thirdB p e b) (thirdC p e g b v) := by
  have h := jet_identity (inactiveC K p) (inactiveC K e) (inactiveC K g)
    (inactiveC K b) (inactiveD v (1,0)) (inactiveD v (0,1))
  dsimp only at h
  erw [(actualJet v).delta_eval p e g b]
  simp only [actualJet, RingHom.comp_apply]
  erw [h.1,h.2]
  simp only [dualLog, thirdB, thirdC, rootA_eq, map_mul (inactiveC K),
    map_pow (inactiveC K), map_ofNat (inactiveC K), map_add (inactiveC K), map_sub (inactiveC K)]

end Turns.ReversalMoment.Cone
