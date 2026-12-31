import Turns.ReversalPolesCompare
import Turns.ReversalPolesActive
import Turns.ReversalPolesPassive
import Turns.ReversalPolesMarkStable

/-!
# Axis normalization and comparison of the straight expansions

An active-axis moment kills a power series in that phase. On an
inactive axis the two factors of the removed determinant have only
one nonzero phase sign each in their logarithms. This establishes the
normalization invariance independently of the determinant identity.
-/
noncomputable section
namespace Turns.Reversal.Straight
open Finset Filter

namespace Flux
variable {K : Type*} [NormedField K] [CharZero K]

theorem den_vanish : DenVanish K := by
  intro m N j b n hz
  by_cases hj : j.val < m
  · exact ct_oldDen_active K m N j hj b n
  rw [oldDen_passive K m N j hj]
  exact passive_log K m b n N j hj hz

end Flux

namespace Infinity.Jet
open Flux

variable {K : Type*} [NormedField K] [CharZero K]
    {P : Exp → ℕ → K} {x : Point K} {c : ℚ} {y : K} {a : Input x P c y}

theorem Stable.of_observations (h : Stable a.F) (hr : Ratio K)
    (ho : ∀ n N b, ∑ m ∈ range 4, ct m b n (old K m N) = readWindow K n N b)
    (hm : ∀ n N t (b : Exp), b 5 < N → ∑ m ∈ range 4, ct m b n (Flux.marked K m N t) =
      moment (Mark.Projection.row K N t) b n) :
    Infinity.Stable a :=
  h.transfer (Mark.Projection.row_stable_d K) (compare_windows den_vanish hr ho hm)

end Infinity.Jet
end Turns.Reversal.Straight

