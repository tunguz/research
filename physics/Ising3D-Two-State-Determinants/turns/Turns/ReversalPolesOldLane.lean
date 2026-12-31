import Turns.ReversalPolesOldCommon

/-! # Reading a single transformed row of the finite logarithm

The radial power shifts the outer coefficient. Each active and passive
power of the longitudinal variable shifts the Laurent exponent by two
in opposite directions.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet PowerSeries

variable {K : Type*} [NormedField K]

private theorem lane_shift (m n : ℕ) (b : Exp) (u : Index) (a : Extra)
    (F : Graded (Phase K)) :
    peek (C (scal K ((Mark.Projection.factor m : K) * ((∏ j, phaseWeight m u a j : ℤ) : K))) *
      (C ((x K).val ^ waveCount m a * ((x K)⁻¹).val ^ activeCount m a) * F) *
      X ^ (2 * activeCount m a)) (b 5) (pick n b 0 0) 0 b =
      lane K m u a b n F := by
  rw [lane,peek,coeff_mul_X_pow']
  split
  · rw [coeff_C_mul,coeff_C_mul,scal_apply,HahnSeries.coeff_single_mul,sub_zero,
      x_val,x_inv_val,HahnSeries.single_pow,HahnSeries.single_pow,
      HahnSeries.single_mul_single,one_pow,one_pow,mul_one,HahnSeries.coeff_single_mul,
      one_mul,ProjectionMoments.const,AddMonoidAlgebra.coeff_single_mul_apply,
      neg_zero,zero_add,MvPolynomial.coeff_C_mul]
    rw [show pick n b 0 0 - (waveCount m a • (2:ℤ) + activeCount m a • (-2:ℤ)) =
        pick n b 0 0 + 2*(activeCount m a:ℤ) - 2*(waveCount m a:ℤ) by
      simp only [nsmul_eq_mul]
      omega]
    rfl
  · simp

private theorem collect_factors {A : Type*} [CommMonoid A] (p m t l w v c r : A) :
    p * (m * (t * l * (w * (v * c)) * r)) =
      m * t * (w * c * (p * (v * l))) * r := by
  ac_rfl

theorem lane_of_row [CharZero K] (m n : ℕ) (b d : Exp) (u : Index) (a : Extra) (f : Jet.Ring K) :
    peek (polymap K (block K d) * ((Mark.Projection.factor m : Graded (Phase K)) *
      Transform.rowTerm (scal K) (x K) m d f u a)) (b 5) (pick n b 0 0) 0 b =
      if index u a = d then lane K m u a b n (core K f u) else 0 := by
  rw [Transform.rowTerm]
  split
  · rename_i h
    subst d
    have hb : block K (index u a) = block K (floorExp u) := rfl
    rw [← lane_shift,hb,core]
    apply congrArg (fun F : Graded (Phase K) => peek F (b 5) (pick n b 0 0) 0 b)
    rw [pow_add]
    simp only [map_mul (scal K),map_mul C,map_natCast,map_intCast]
    exact collect_factors _ _ _ _ _ _ _ _
  · simp [peek]

end Turns.Reversal.Straight.Flux
