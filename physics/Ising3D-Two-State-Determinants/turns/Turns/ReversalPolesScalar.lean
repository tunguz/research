import Turns.ReversalPolesSpatialShift
import Turns.ReversalPolesSpecialize
import Turns.ReversalPolesMirror
import Turns.ReversalPolesSpatialTensor
import Turns.ReversalPolesSigned
import Turns.ReversalProjectionAll

/-!
# Equality of the spatially projected trace and the integral row

We perform the comparison at fixed perturbation degree m, before passing
to coefficients in the amplitude, radial and free parameters. There is no
evaluation of a Laurent tail at the reciprocal length. Both substitutions
of the phase factors are applied only to finite polynomials.
-/
noncomputable section
namespace Turns.ReversalMixed
open PowerSeries Reversal.ProjectionMoments Reversal.Spatial RepeatDegree
open Universal
open scoped Polynomial

namespace Universal

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem scalar_spatial (r : K) :
    scalarMap (eval K) r = inc3 K (RepeatDegree.scalar K r) :=
  eval_C K r

omit [CharZero K] in
theorem coefficient_spatial :
    coeffMap (eval K) Polynomial.X = (inv3 K)^2 :=
  eval_X K

set_option maxHeartbeats 900000 in
theorem spatial_diagonal (M B ρ ℓ P E Q : K) (m : ℕ) :
    signedCT (diagonal ρ m (H M B ρ ℓ P E Q)) = (RHS.rhs M B ρ ℓ P E Q m : K⟦X⟧) := by
  have hh := tensor_value M B ρ ℓ P E Q (mark (eval K))
    (by rw [mark_const,baseMap,a,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      RingHom.comp_apply,coefficient_spatial,map_pow])
    (by rw [mark_const,baseMap,t,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      coefficient_spatial])
    (fun r => by rw [mark_const,baseMap,k,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,RingHom.comp_apply]; exact congrArg C (scalar_spatial r))
    (fun j => by rw [mark_V,eval_V])
  apply ct_transfer
  rw [diagonal_eval,scalar_spatial,hh,ct_shift_log _ (RHS.tensor_one _ _ _ _ _ _ _),
    RHS.rhs_eval]

end Universal

theorem Raw.scalarLaw (K : Type*) [Field K] [CharZero K] : Raw.ScalarLaw K := by
  intro M B ρ ℓ p E q hρ n N hn
  have ht := congrArg (PowerSeries.coeff N) (spatial_diagonal M B ρ ℓ p E q (n+N))
  rw [signed_coeff,Polynomial.coeff_coe,RHS.rhs_coeff] at ht
  apply mul_left_cancel₀ (pow_ne_zero n hρ)
  rw [mul_left_comm,ht,RHS.pressure_coeff _ _ _ _ _ _ _ _ _ hn,
    ite_eq_left (by omega), Nat.add_sub_cancel_left]
  ring

end Turns.ReversalMixed

namespace Turns.ReversalMixed
open Reversal.Poles

theorem Raw.scalarOver (K : Type*) [CommRing K] [Algebra ℚ K] [IsDomain K] :
    Raw.ScalarOver K := by
  let _ := Raw.cubeCharZero K
  exact Raw.scalarOver_of_law K (Raw.scalarLaw _)

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {c : ℚ}

/-- The leading projection exists, with all its coefficients, for every
normalized secondary tuple in residue characteristic three. -/
theorem leadingInput (x : RepeatScaled c K) (h₃ : ‖(3:K)‖ < 1) : LeadingInput x := by
  let v : integers K := ⟨(2:K)⁻¹, show ‖(2:K)⁻¹‖ ≤ 1 by
    rw [norm_inv, Turns.Leading.norm_two h₃]; simp⟩
  apply LeadingInput.ofScalarOver (Raw.scalarOver K) (v:=v)
  apply (integers K).subtype_injective
  rw [map_mul,map_ofNat,map_one]
  exact mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0)

end Turns.ReversalMixed
