import Turns.ReversalSharedScale
import Turns.ReversalSharedUbRows

/-!
# Homogenizing the two shared-eigenvalue charts

The same sparse polynomial table suffices in both charts and at their
common boundary. The column j is the shifted variable i - 2Eθr. For
the unit-b chart E = 1. The exponent of E is fixed by the degree of
the original walk before rescaling.
-/
noncomputable section
namespace Turns.Reversal.Shared
open Ux (Mon)

def edeg (k : ℕ) (m : Mon) : ℕ :=
  (2*k + 4 + m.t - (2*m.e + m.r + 2*m.i)) / 2

variable {R : Type*} [CommRing R]

def term (θ D E r i : R) (k : ℕ) (m : Mon) : R :=
  (m.c:R) * D^m.e * θ^m.t * r^m.r * E^(edeg k m) * (i - 2*E*θ*r)^m.i

def homEval (θ D E r i : R) (k : ℕ) : R :=
  ((Ub.raw k).map (term θ D E r i k)).sum

/-- Only a finite set of exact Laurent polynomial identities. -/
def Tables (K : Type*) [NormedField K] : Prop :=
  ∀ θ D E r i : K, θ ≠ 0 → ∀ k ≤ 7, P θ D E r i k = homEval θ D E r i k

end Turns.Reversal.Shared
