import Turns.CycleRowCompare
import Turns.CycleRowCompute

namespace Turns.CycleRow.Fast
open CycleFinite (deg rows)
open Residue (Poly row rootExponent)
open MvPolynomial (X)

theorem ordinary_congruent {B w k n : ℕ} (hn : n ≤ 24) (h3 : ¬ 3 ∣ n)
    (u : Slot) (h : Rep B w (deg n) u (rooted (X : Residue.Var → Poly) n))
    (hc : test B w k n u = true) :
    row rows n ^ rootExponent n = reduce (T n) := by
  rw [rootExponent, ite_eq_right h3, pow_one, reduce_T]
  exact Fast.compare hn u _ h hc

theorem orbit_congruent {B w k m : ℕ} (hn : m*3 ≤ 24)
    (u : Slot)
    (h : Rep B w (deg (m*3)) u
      (rooted (X : Residue.Var → Poly) m + lineRooted X m 1 + lineRooted X m 2))
    (hc : test B w k (m*3) u = true) :
    row rows (m*3) ^ rootExponent (m*3) = reduce (T (m*3)) := by
  rw [rootExponent, ite_eq_left (dvd_mul_left 3 m), reduce_T, rooted_cube]
  exact congrArg (fun z => z^3) (Fast.compare hn u _ h hc)

end Turns.CycleRow.Fast
