import Turns.ReversalWalkTensorMap
import Turns.LaurentNorm

/-!
# Integral norm on the two straight strata

Over the residue field the ghost recurrence would only imply that the norm
is a series in the third powers of the formal variable. We first prove the
identity over the integer polynomial ring in trace and determinant, then
specialize the entire multiplicative constant term.
-/

noncomputable section
namespace Turns.ReversalTensor
open PowerSeries Walk LaurentNorm
variable {R S : Type*} [CommRing R] [CommRing S]

theorem ghost_det (T : Blocks R) (n : ℕ) :
    ghost (LogDet.detSeries (symbol T)) n = -moment T (n+1) := by
  rw [ghost, logarithmic, mul_comm, LogDet.coeff_logDerivative]
  rfl

theorem map_norm_series (φ : R →+* S) (r : Fin 8 → R) :
    PowerSeries.map φ (normSeries (series (restore r))) =
      normSeries (series (restore (φ ∘ r))) := by
  rw [map_normSeries, change, map_series, map_restore]

theorem straight_ghost {r : Fin 8 → R} (h : IsStraight r) (n : ℕ) :
    ghost (series (restore r)) n = 0 := by
  rw [restore_straight h, ← companion_det, ghost_det, straight_moment _ _ (Nat.succ_ne_zero n),
    neg_zero]

private theorem straight_norm_char_zero [IsDomain R] [CharZero R]
    {u : Fin 8 → R} (hu : IsStraight u) :
    normSeries (series (restore u)) = 1 := by
  apply (solves (constant_series _)).unique
  refine ⟨by simp, fun n => ?_⟩
  simp [straight_ghost hu]

private theorem straight_norm_spec [IsDomain S] [CharZero S]
    (φ : S →+* R) (a d : S) {r : Fin 8 → R} (h : IsStraight r)
    (ha : φ a = r 0) (hd : φ d = r 3) : normSeries (series (restore r)) = 1 := by
  let u : Fin 8 → S := ![a,0,0,d,0,0,0,0]
  have hu : IsStraight u := by simp [IsStraight, u]
  have h' : IsStraight (φ ∘ u) := by simp [IsStraight, u]
  have hspec := congrArg (PowerSeries.map φ) (straight_norm_char_zero hu)
  rw [map_norm_series, map_one, restore_straight h'] at hspec
  rw [restore_straight h]
  rw [show (φ ∘ u) 0 = r 0 from ha, show (φ ∘ u) 3 = r 3 from hd] at hspec
  exact hspec

theorem straight_norm {r : Fin 8 → R} (h : IsStraight r) :
    normSeries (series (restore r)) = 1 := by
  exact straight_norm_spec (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r 0,r 3])
    (MvPolynomial.X 0) (MvPolynomial.X 1) h (by simp) (by simp)

end Turns.ReversalTensor
