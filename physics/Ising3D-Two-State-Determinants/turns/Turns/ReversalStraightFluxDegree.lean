import Turns.ReversalStraightFluxDegreeAxis
import Turns.ReversalStraightFluxDegreeEntries

/-! # Positive charge of both determinant increments -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Charge

variable {K : Type*} [CommRing K]

theorem Tall.raw (m N : ℕ) : Tall m 1 (1-Jet.raw K m N) := by
  have h := parameters (K:=K) m
  have p := site (K:=K) m N
  have y := Tall.y (m:=m) (K:=K)
  have H j := h.rawH (p j) y
  have U j := (h.rawF (p j) y).diff (H j)
  have C j k := h.rawPair (p j) (p k) y
  exact tallTri (H 0) (H 1) (H 2) (U 0) (U 1) (U 2) (C 0 1) (C 1 2) (C 2 0)

theorem Tall.adjusted (m N : ℕ) : Tall m 1 (1-Jet.adjusted K m N) := by
  have h := parameters (K:=K) m
  have p := site (K:=K) m N
  have H j := h.diag (p j)
  have U j := h.U (p j)
  have C j k := h.pair (p j) (p k)
  exact tallTri (H 0) (H 1) (H 2) (U 0) (U 1) (U 2) (C 0 1) (C 1 2) (C 2 0)

end Turns.Reversal.Straight.Infinity.Jet

