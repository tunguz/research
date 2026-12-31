import Turns.ReversalMixedMatch
import Turns.ReversalMixedMatchInverse

/-!
# Principal coefficients of the first mixed logarithm at zero parameters

At order one the primitive splits over the integral ring as
`y - 2 X - y/(1-X)`. The polynomial contributes nothing at the selected
pole. Its complement has just a simple pole, with principal coefficient
`y` in the local coordinate `X-1`.
-/
noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Projection Decay.PoleGroup PowerSeries
open scoped Polynomial

section
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

private theorem lift_first (φ : R →+* K) (hinj : Function.Injective φ) (x y z : R) :
    ∃ f : R⟦X⟧, f * (1-C 1*X)^1 = C (-y) ∧
      Mixed.liftRow φ 1 (1+z) (2+y) 1 (1+x) 1 (1,0,0) =
        X * derivative (C y - 2*X + f) := by
  have hu : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨a,ha⟩ := hu.exists_left_inv
  let f := C (-y)*a
  have hf : f * (1-X) = C (-y) := by rw [show f = C (-y)*a from rfl,mul_assoc,ha,mul_one]
  refine ⟨f, by simpa only [map_one,one_mul,pow_one] using hf, ?_⟩
  apply PowerSeries.map_injective φ hinj
  have hmap (g : R⟦X⟧) :
      PowerSeries.map φ (X * derivative g) = X * derivative (PowerSeries.map φ g) := by
    rw [map_mul,map_X]
    congr 1
    ext1 n
    rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]
  rw [Mixed.liftRow_map,hmap,Mixed.thermal,Mixed.eRow]
  congr 2
  apply (hu.map (PowerSeries.map φ)).mul_right_cancel
  have h := Mixed.linear (φ 1) (φ (1+z)) (φ (2+y)) (φ 1) (φ (1+x))
  simp only [factor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_neg,Polynomial.coe_pow] at h
  rw [← map_mul,add_mul,hf]
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,map_one,map_X,map_C,one_mul,mul_one] at h ⊢
  rw [h]
  ring

end
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem readings_at_zero (h₃ : ‖(3:K)‖ < 1) (x y z : integers K) :
    (readings K h₃).first (0,0,0) x y z = y ∧
    (readings K h₃).second (0,0,0) x y z = 0 := by
  let G := g₁ K
  have hp : factor 1 ∈ G.pole := factor_mem residue unit_lift one_ne_zero (map_one _)
  obtain ⟨f,hf,he⟩ := lift_first (integers K).subtype (integers K).subtype_injective x y z
  have hr : C y - 2*X ∈ G.split.right := by
    have hz : (↑(Polynomial.C y - Polynomial.C 2 * Polynomial.X :
        (integers K)[X]) : (integers K)⟦X⟧) = C y - 2*X := by
      simp only [Polynomial.coe_sub,Polynomial.coe_C,Polynomial.coe_mul,Polynomial.coe_X]
      rw [map_ofNat]
    rw [← hz]
    exact G.right_iff.mpr ⟨1,G.away.one_mem,Decay.Regular.polynomial _⟩
  have ht := fraction G isUnit_one hp (by decide : 0 < 1) hf
  have hm := fraction_mem G isUnit_one hp (by decide : 0 < 1) hf
  have hv := G.right_euler hr
  simp only [one_mul,one_pow,ite_true,show (1:ℕ) ≠ 2 by decide,ite_false] at ht
  dsimp only [readings,l₁,l₂]
  rw [he,map_add,mul_add,G.test_add (G.split.rmem hv) hm,G.test_right hv,zero_add]
  constructor
  · rw [ht.1,neg_neg]
  · linear_combination half h₃ * ht.2 - coeff 1 (G.test (X * derivative f)) * half_eq h₃
end Turns.ReversalMixed.Match
