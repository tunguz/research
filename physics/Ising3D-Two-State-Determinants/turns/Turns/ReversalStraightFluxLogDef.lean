import Turns.AxisLog

/-! # The logarithm window through power N -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

def shortLog (N : ℕ) (f : R) : R :=
  ∑ j ∈ range N, algebraMap ℚ R (-1 / (j+1 : ℚ)) * (1-f)^(j+1)

theorem shortLog_map (φ : R →+* S) (N : ℕ) (f : R) :
    φ (shortLog N f) = shortLog N (φ f) := by
  simp only [shortLog,map_sum,map_mul,map_pow,map_sub,map_one,RingHom.map_rat_algebraMap]

end Turns.Reversal.Straight.Infinity.Jet
