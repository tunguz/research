import Turns.ReversalPolesOldWeight

import Turns.ReversalPolesOldCommon
import Turns.ReversalPolesOldPhase
import Turns.ReversalPolesOldWaveCoeff

/-! # Contraction of a single graded jet monomial

The scalar and parameter factors carry no spatial Fourier exponents.
Consequently only the active signed pitch can survive, with the central
binomial coefficients contributed by the inactive axes.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset ProjectionMoments
variable {K : Type*} [NormedField K] [CharZero K] {m : ℕ} {u : Index} {f : Jet.Ring K}

omit [CharZero K] in
theorem core_quiet (hf : Good f) (u : Index) : Quiet (core K f u) :=
  base_quiet _ _ _ _ (hf u)

omit [CharZero K] in
theorem jetMono_finsum (hf : Good f) (h : Valid m u) (b : Exp) (n r : ℕ) :
    ∑ᶠ e : Exponents, slice m b n (jetMono K f u) r e =
      slice m b n (jetMono K f u) r (pitch u) := by
  apply finsum_eq_single
  intro e he
  rw [slice]
  split
  · rename_i hp
    have hw : (wave K u).coeff e = MvPolynomial.C 0 := by
      rw [wave_coeff h hp,ite_eq_right he,map_zero]
    rw [jetMono,quiet_peek (core_quiet hf u) _ _ _ _ _ _ _ hw,zero_mul,mul_zero]
  · rfl


/-- For a fixed jet exponent, regroup the finite axis contraction by
the total active degree. The spectral shift from the inactive waves
is exactly the sum of their degrees, even before dividing by two. -/
theorem jetMono_lanes (hf : Good f) (h : Valid m u) (b d : Exp) (n : ℕ)
    (hd : b 5 + (∑ j, u (wi j)/2) ≤ d 5) :
    ct m b n (jetMono K f u) =
      ∑ a ∈ window d, lane K m u a b n (core K f u) := by
  rw [lane_weight m n b d u h _ hd, ct_apply, read]
  refine sum_congr rfl fun r _ => ?_
  split
  · have hp := pitch_passive h
    have hw : (wave K u).coeff (pitch u) =
        MvPolynomial.C (∏ j : Fin 3, (central (u (wi j)) : K)) := by
      rw [wave_coeff_C h hp, ite_eq_left rfl]
    rw [jetMono_finsum hf h, slice, ite_eq_left hp, jetMono,
      quiet_peek (core_quiet hf u) _ _ _ _ _ _ _ hw, ← mul_assoc]
    have hi : pick n b r (pitch u) - waveIndex u =
        pick n b 0 0 + 2*(r:ℤ) - ((∑ j, u (wi j) : ℕ):ℤ) := by
      simp only [pick,waveIndex,Prod.fst_zero,Prod.snd_zero]
      omega
    rw [hi]
  · rfl

end Turns.Reversal.Straight.Flux
