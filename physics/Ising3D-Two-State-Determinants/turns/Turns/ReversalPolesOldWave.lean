import Turns.ReversalPolesBridge
import Turns.ReversalStraightGrowthRows

/-! # Fourier phases of the finite straight-pole jet -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet ProjectionMoments

def wave (K : Type*) [CommRing K] (u : Index) : Phase K :=
  ∏ j : Fin 3, ((V j + ProjectionMoments.W j) ^ u (wi j) *
    V j ^ u (vi j) * ProjectionMoments.W j ^ u (zi j))

def pitch (u : Index) : Exponents :=
  ((u (vi 0):ℤ) - u (zi 0), (u (vi 1):ℤ) - u (zi 1), (u (vi 2):ℤ) - u (zi 2))

def central (n : ℕ) : ℕ := if n%2 = 0 then n.choose (n/2) else 0

end Turns.Reversal.Straight.Flux
