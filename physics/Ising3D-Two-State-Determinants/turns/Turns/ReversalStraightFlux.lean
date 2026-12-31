import Turns.ReversalStraightGrowthPhysStable
import Turns.ReversalStraightFluxRecip
import Turns.ReversalStraightFluxTransfer
import Turns.ReversalStraightFluxFactorMap

/-!
# The adjusted logarithm computes the physical Taylor windows

Three free geometric symbols keep the determinant identities independent
of truncation. Their specializations satisfy the required inverse
identities in the projection quotient. First transfer a fixed logarithm
polynomial through that quotient. Then raise its degree using the charge
bound. Finally the signed parameter cost makes the adjusted logarithm
uniform in the Taylor order.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Filter Finset MvPolynomial
variable {K : Type*} [CommRing K]

namespace Flux

theorem formula_high (m : ℕ) (j : Fin 3) : High m 1 (formula K m j) := by
  rw [formula]
  split
  · rename_i h
    have hr : High m 0 (ratio K) := (High.c _).neg
    exact hr.mul (High.active j h)
  · rename_i h
    exact ((High.passive j h).mul High.invY).sub ((seed m).a.mono (by decide))

theorem down_factor (m : ℕ) :
    down m (formula K m) (left K m) = down m (formula K m) (right K m) :=
  down_eq m (down m (formula K m)) (down_y _ m) (down_v _ m)
    (inverse (formula_high _)) (down_ratio _ m)

theorem fixed_log [Algebra ℚ K] (m n : ℕ) (d : Exp) (N : ℕ) :
    ∀ᶠ L : ℕ in atTop, frontCoeff m d n (partialLog N (adjusted K m L * ground K m)) =
      frontCoeff m d n (partialLog N (raw K m L)) := by
  filter_upwards [transfer_log (down_factor (K:=K) m) d n N] with L h
  rw [readAt_left,readAt_right] at h
  exact h

end Flux

theorem Phys.toStable {F : Type*} [NormedField F] [CharZero F] {f : Exp → F[T;T⁻¹]}
    (h : Phys f) : Stable f :=
  h.stable Flux.fixed_log


end Turns.Reversal.Straight.Infinity.Jet
