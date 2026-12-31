import Turns.ReversalStraightFluxQuot
import Turns.ReversalStraightFluxTruncate

/-!
# Transfer through a fixed logarithm polynomial

The polynomial is formed before specializing the geometric truncations.
Thus equality in the common quotient implies equality after projection
for each fixed logarithm cutoff.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Flux
open Filter

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private theorem shortLog_congr {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R]
    (φ : R →+* S) (N : ℕ) {f g : R} (h : φ f = φ g) :
    φ (shortLog N f) = φ (shortLog N g) := by
  simp only [shortLog, map_sum, map_mul, map_pow, map_sub, map_one, h]

set_option maxHeartbeats 900000 in
theorem transfer_log {m : ℕ} {x : Fin 3 → Ring K} {f g : Free K}
    (h : down m x f = down m x g) (d : Exp) (n N : ℕ) :
    ∀ᶠ L in atTop, frontCoeff m d n (partialLog N (readAt x L f)) =
      frontCoeff m d n (partialLog N (readAt x L g)) := by
  have he := shortLog_congr (R := Free K) (S := Realm m x) (down m x) N (f := f) (g := g) h
  filter_upwards [transfer (m := m) (x := x) (f := shortLog N f) (g := shortLog N g) he d n] with L hL
  have hm (u : Free K) := congrArg (frontCoeff m d n)
    (shortLog_map (R := Free K) (S := Ring K) (readAt x L) N u)
  exact (hm f).symm.trans (hL.trans (hm g))

end Turns.Reversal.Straight.Infinity.Jet.Flux
