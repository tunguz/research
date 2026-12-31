import Ising.Shared.Criticality.InfraredBounds.Flow

/-!
# A dyadic point source

Specialize the LLQS block flow to side length one. Its negative charge is
the uniform probability measure on the entire torus.
-/

namespace Magnetization

open Ising3D

/-- Divergence of the unit-source flow, including its constant mode. -/
theorem unit_flow {L k : ℕ} [NeZero L] (hL : L = 2^k) (x : InfraSite L) :
    infraDiv (infraFlow L 1 k) x =
      (if x = 0 then 1 else 0) - 1 / (Fintype.card (InfraSite L) : ℝ) := by
  have hmem : x ∈ infraBlock L 1 ↔ x = 0 := by
    simp [infraBlock, ZMod.val_eq_zero, funext_iff]
  have hc : Fintype.card (InfraSite L) = L ^ 3 := by
    simp [InfraSite, ZMod.card]
  rw [infraDiv_infraFlow L 1 k (by decide) (by simpa using hL), hc]
  simp only [hmem, Nat.cast_one, one_pow, div_one, Nat.cast_pow]

end Magnetization
