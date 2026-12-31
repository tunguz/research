import Turns.PressureOrbitEdges
import Turns.PressureSweep

/-!
# Counts for the quotient cubes

Twelve slots suffice for the two sweeps. Each entry has nine digits in
base `2^102`, retaining the terms up to and including the eighth power.
-/

namespace Turns.Pressure

open Ising3D

/-- Orbit label of the initial vertex. -/
def left (m : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := orbitLabel m (srcBond e).1

/-- Orbit label of the final vertex. -/
def right (m : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := orbitLabel m ((srcBond e).1 + unitVec (srcBond e).2)

/-- The base-`2^102` digit of index `2j` in the empty-boundary entry. -/
def readCount (m j : ℕ) : ℕ :=
  (Packed.lane 918 0 (Sweep.run (left m) (right m) 12 918 102 (sweepEdges m).reverse) /
    2 ^ (102 * (2 * j))) % 2 ^ 102

theorem valid_edges (m : ℕ) (hm : m = 4 ∨ m = 5) :
    Sweep.valid (left m) (right m) 12 (sweepEdges m).reverse = true := by
  rcases hm with rfl | rfl <;> decide +kernel

theorem size_edges (m : ℕ) (hm : m = 4 ∨ m = 5) : (sweepEdges m).length < 102 := by
  rcases hm with rfl | rfl <;> decide +kernel

theorem counts4 : [readCount 4 1, readCount 4 2, readCount 4 3, readCount 4 4] =
    [3, 49, 351, 2501] := by
  decide +kernel

theorem counts5 : [readCount 5 1, readCount 5 2, readCount 5 3, readCount 5 4] =
    [4, 102, 924, 10554] := by
  decide +kernel

end Turns.Pressure
