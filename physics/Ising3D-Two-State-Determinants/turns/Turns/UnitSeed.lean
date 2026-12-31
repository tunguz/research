import Turns.UnitCoeffs
import Turns.UnitSeedTrace
import Turns.Seed
import Turns.LiftBinary

/-!
# Evaluation of the universal unit at the triangular seed

The two scalar channels contribute additively to the logarithmic derivative.
Over the integers the exponential recurrence therefore identifies the evaluated
unit with the product of the two scalar units. Reduction modulo two commutes
with evaluating each integral polynomial.
-/

noncomputable section
namespace Turns.Unit

open MvPolynomial Seed

private lemma aeval_seed (P : Poly) :
    aeval (Lift.seed Binary.Packed.block74) P = (aeval seedInt P : ℤ) := by
  have h : aeval (Lift.seed Binary.Packed.block74) =
      (IsScalarTower.toAlgHom ℤ ℤ (ZMod 2)).comp (aeval seedInt) := by
    apply algHom_ext
    intro j
    simp [seedInt, Lift.seed, Binary.bit]
  rw [h]
  rfl

/-- The integer evaluation satisfies the combined recurrence at every order. -/
theorem seedInt_expJet (N : ℕ) : ExpJet (fun n => scalarD sBits n + scalarD qBits n)
    (fun n => aeval seedInt (unit n)) N := by
  refine ⟨by simp [unit_zero], ?_⟩
  rintro (_|n) _
  · simp [conv, scalarD]
  · rw [conv, Finset.sum_range_succ']
    have h := congrArg (aeval seedInt) (unit_rec n)
    simpa only [map_mul, map_natCast, map_sum, map_neg, Walk.map_moment, aeval_T,
      moment_seedInt, neg_add, scalarD, Nat.succ_ne_zero, ↓reduceIte, add_zero,
      zero_mul, Nat.succ_eq_add_one, Nat.add_sub_add_right] using h

/-- At any truncation order the integer evaluation is the product of the channels. -/
theorem unit_seedInt {a b : ℕ → ℤ} {N : ℕ} (ha : ExpJet (scalarD sBits) a N)
    (hb : ExpJet (scalarD qBits) b N) (n : ℕ) (hn : n ≤ N) :
    aeval seedInt (unit n) = conv a b n :=
  expJet_unique (by simp [scalarD]) (seedInt_expJet N) (ha.product hb) n hn

/-- The unit at the binary seed is the product of the two scalar channels. -/
theorem unit_seed {a b : ℕ → ℤ} (ha : ExpJet (scalarD sBits) a 74)
    (hb : ExpJet (scalarD qBits) b 74) (n : ℕ) (hn : n ≤ 74) :
    aeval (Lift.seed Binary.Packed.block74) (unit n) = (conv a b n : ZMod 2) := by
  rw [aeval_seed, unit_seedInt ha hb n hn]

end Turns.Unit
