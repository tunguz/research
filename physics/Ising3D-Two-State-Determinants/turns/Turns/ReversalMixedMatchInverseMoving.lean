import Turns.ReversalMixedMatchInverseDouble
import Turns.ReversalMixedRationalRow

/-!
# Explicit moving-pole test for the second leading row

Work over the valuation ring. The only unit hypotheses needed after the
choice of pole are those on the center and complementary denominator.
-/

noncomputable section
namespace Turns.ReversalMixed.Match

open scoped Polynomial PowerSeries
open Decay Decay.PoleGroup Implicit Reversal.Poles

variable {R : Type*} [CommRing R]

section
open PowerSeries

private theorem shifted_slope {B P Q : R} {L Z : R⟦X⟧}
    (hz : C (1+B)*Z = 1-X)
    (h : L*(1-C (1-B)*Z)^2 =
      -Z^2 * (C (B*P)*Z - (1-C 1*Z)*C Q - Z*(1-C (1-B)*Z))^2) :
    dden B * (4 * coeff 1 L) = dnum B P Q := by
  apply dformula
  have hf : C (1+B) * (1-C (1-B)*Z) = C (2*B)+C (1-B)*X := by
    simp only [map_add,map_mul,map_sub,map_one,map_ofNat] at hz ⊢
    linear_combination -(1-C B)*hz
  have hg : C (1+B)*(1-C 1*Z) = C B+X := by
    simp only [map_add,map_one] at hz ⊢
    linear_combination -hz
  rw [map_pow,← hf,← hz]
  rw [show (1+B)*B*P = (1+B)*(B*P) by ring, map_mul _ (1+B) (B*P),
    map_mul _ (1+B) Q,← hg]
  linear_combination C (1+B)^6 * h

end
section
open Polynomial hiding factor
variable [Nontrivial R]

theorem moving_test (G : PoleGroup R) (B P Q : R)
    (hu : IsUnit (1+B)) (h2 : IsUnit (2*B))
    (hp : factor (1+B) ∈ G.pole) (hd : factor (1-B) ∈ G.away)
    {g : R⟦X⟧}
    (hg : g * ↑((factor (1-B)*factor (1+B))^2 : R[X]) =
        (↑(-X^2 * (C (B*P)*X - factor 1*C Q - X*factor (1-B))^2 : R[X]) : R⟦X⟧)) :
    dden B * (4*(1+B)*PowerSeries.coeff 1 (G.test (PowerSeries.X * d⁄dX g))) =
      dnum B P Q := by
  obtain ⟨r,hr⟩ := hu.exists_left_inv
  let Z := C r * (1-X)
  let A := -X^2 * (C (B*P)*X - factor 1*C Q - X*factor (1-B))^2
  let D := factor (1-B)^2
  have hZ : PowerSeries.C (1+B) * (↑Z : R⟦X⟧) = 1-PowerSeries.X := by
    rw [show Z = C r*(1-X) from rfl,coe_mul,coe_C,coe_sub,coe_one,coe_X,
      ← mul_assoc, mul_comm (PowerSeries.C _), ← map_mul,hr,map_one,one_mul]
  have hs : IsUnit (↑(D.comp Z) : R⟦X⟧) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have h₀ : IsUnit (1-(1-B)*r) := by
      have he : 1-(1-B)*r = (2*B)*r := by linear_combination -hr
      rw [he]
      exact h2.mul (isUnit_iff_exists_inv.mpr ⟨_,hr⟩)
    simp only [D,Z,factor,pow_comp,sub_comp,mul_comp,one_comp,C_comp,X_comp,coe_pow,
      coe_sub,coe_one,coe_mul,coe_C,coe_X,map_pow,map_mul,map_sub,map_one,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, sub_zero, mul_one]
    exact h₀.pow 2
  obtain ⟨v,hv⟩ := hs.exists_left_inv
  let L := (↑(A.comp Z):R⟦X⟧) * v
  have hl : L * ↑(D.comp Z) = ↑(A.comp Z) := by
    change (↑(A.comp Z):R⟦X⟧) * v * _ = _
    rw [mul_assoc,hv,mul_one]
  rw [mul_pow] at hg
  rw [mul_assoc 4,double_pole G hr hp (G.away.pow_mem hd 2) hg hl]
  apply shifted_slope hZ
  simp only [A,D,factor,pow_comp,sub_comp,mul_comp,one_comp,C_comp,X_comp,neg_comp,
    coe_pow,coe_sub,coe_one,coe_mul,coe_C,coe_neg] at hl
  exact hl
end

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- Leading moving-pole reading, with no denominator in the valuation ring. -/
theorem moving_zero (h₃ : ‖(3:K)‖ < 1) (x y z : integers K) (hz : residue z = 0) :
    dden (1+z) * (readings K h₃).moving (0,0,0) x y z = dnum (1+z) (2+y) (1+x) := by
  have hB : residue (1+z) = 1 := by rw [map_add,map_one,hz,add_zero]
  have h2 : (2:ClosedResidue K) ≠ 0 := by
    let _ := residue_char h₃
    exact (show ((2:ℕ) : ClosedResidue K) ≠ 0 by
      rw [Ne,CharP.cast_eq_zero_iff]
      decide)
  have hb : 1+residue (1+z) ≠ 0 := by rw [hB,one_add_one_eq_two]; exact h2
  have hu : IsUnit (1+(1+z)) := unit_lift _ (by rw [map_add,map_one]; exact hb)
  have hv : IsUnit (2*(1+z)) :=
    unit_lift _ (by rw [map_mul,map_ofNat,hB,mul_one]; exact h2)
  have hp : factor (1+(1+z)) ∈ (g₂ (1+z) hb).pole :=
    factor_mem residue unit_lift hb (by rw [map_add,map_one])
  have hd : factor (1-(1+z)) ∈ (g₂ (1+z) hb).away :=
    factor_away residue unit_lift hb (by
      rw [map_sub,map_one,hB,sub_self,one_add_one_eq_two]
      exact Ne.symm h2)
  obtain ⟨g,hg,he⟩ := liftRow_second (1+z) (2+y) (1+x)
  simp only [readings,dite_eq_left hb,d,he]
  exact moving_test (g₂ (1+z) hb) _ _ _ hu hv hp hd hg

end Turns.ReversalMixed.Match
