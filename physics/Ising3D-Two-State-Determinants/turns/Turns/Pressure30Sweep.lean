import Turns.Pressure30Orbit
import Turns.PressureSweep

/-!
# Counts for the quotient cubes

Fifteen slots suffice for the two sweeps. Each entry has eleven digits in
base `2^53`, retaining the terms up to and including the tenth power.
-/

namespace Turns.Pressure.Degree30

open Ising3D

set_option Elab.async false
set_option maxHeartbeats 10000000

/-- Orbit label of the initial vertex. -/
def left (m : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := orbitLabel m (srcBond e).1

/-- Orbit label of the final vertex. -/
def right (m : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := orbitLabel m ((srcBond e).1 + unitVec (srcBond e).2)

/-- The base-`2^53` digit of index `2j` in the empty-boundary entry. -/
def readCount (m j : ℕ) : ℕ :=
  (Packed.lane 583 0 (Sweep.run (left m) (right m) 15 583 53 (sweepEdges m).reverse) /
    2 ^ (53 * (2 * j))) % 2 ^ 53

theorem valid_edges (m : ℕ) (hm : m = 5 ∨ m = 6) :
    Sweep.valid (left m) (right m) 15 (sweepEdges m).reverse = true := by
  rcases hm with rfl | rfl <;> decide +kernel

theorem size_edges (m : ℕ) (hm : m = 5 ∨ m = 6) : (sweepEdges m).length ≤ 180 := by
  rcases hm with rfl | rfl <;> decide +kernel

theorem counts5 : [readCount 5 1, readCount 5 2, readCount 5 3, readCount 5 4, readCount 5 5] =
    [4, 102, 924, 10554, 103872] := by
  decide +kernel

theorem counts6 : [readCount 6 1, readCount 6 2, readCount 6 3, readCount 6 4, readCount 6 5] =
    [5, 182, 1906, 28843, 355987] := by
  decide +kernel

end Turns.Pressure.Degree30
