import Turns.CycleResidueCoordinates
import Turns.CycleResidueSplit
import Turns.CycleScaleRows
import Turns.CycleScaleSwap
import Turns.StraightUnit
import Turns.CycleBothPole

/-!
# Reduction of a cyclic number-field realization to one active label

The finite hypotheses are the pressure input at 22, the eleven polynomial
trace reductions and the ideal memberships. From those data the passage
through every scale and both exceptional-point exclusions is uniform
in the choice of the original number field.
-/

namespace Turns.CycleResidue
open Residue CycleScale Walk CyclicDescent

theorem straight {q : ℚ} (hq : q ≠ 0) (h : CyclicOver q)
    {rows : ℕ → Poly} (hc : Certificates rows)
    (hr : ∀ (p : Fin 7 → O) (i : O) (z : Var → O),
      Coordinates p i z → TraceRows ρ rows p z)
    (h22 : Pressure.z 22 % 3 = 2) :
    ∃ (s : O) (p : Fin 7 → O) (i : O), s ≠ 0 ∧
      (s = 1 ∨ (¬ IsUnit s ∧ ∃ j, IsUnit (p j))) ∧ p 6 ≠ 0 ∧ i ^ 2 = -1 ∧
      p 3 = i * p 2 ∧ (∀ n : ℕ, 0 < n → ι (moment (model p) n) =
        6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n) ∧
      Euler.PressureRows s (PowerSeries.mk (fun n => if n = 0 then 0 else -moment (model p) n)) ∧
      ρ (p 2) = 0 ∧ ρ (p 3) = 0 ∧ ρ (p 4) = 0 ∧ ρ (p 5) = 0 ∧ ρ (p 6) = 0 := by
  obtain ⟨s,p,i,hs,hs',hp,hi',hrev,hm⟩ := normalized hq h
  have hm' := pressure_rows hq hm
  obtain ⟨z,hz⟩ := coordinates p (by simpa using hun 2 (by decide)) hi' hrev
  refine ⟨s,p,i,hs,hs',hp,hi',hrev,hm,hm',?_⟩
  exact straight_of_finite hz (CycleScale.split s) hm' hc
    (finite_match (hs'.imp_right And.left) h22 hm (hr p i z hz))

/-- Under the finite hypotheses, every cyclic solution reaches the one-unit
pole, with the first straight label active after exchanging the states. -/
theorem pole {q : ℚ} (hq : q ≠ 0) (h : CyclicOver q)
    {rows : ℕ → Poly} (hc : Certificates rows)
    (hr : ∀ (p : Fin 7 → O) (i : O) (z : Var → O),
      Coordinates p i z → TraceRows ρ rows p z)
    (h22 : Pressure.z 22 % 3 = 2) :
    ∃ (s : O) (p : Fin 7 → O), s ≠ 0 ∧ ¬ IsUnit s ∧ IsUnit (p 0) ∧
      (∀ j : Fin 7, j ≠ 0 → ρ (p j) = 0) ∧ p 6 ≠ 0 ∧
      ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
        6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n := by
  obtain ⟨s,p,_,hs,hs',hp,_,_,hm,hrows,h2,h3,h4,h5,h6⟩ := straight hq h hc hr h22
  have hn := (rho_zero _).mp (StraightUnit.cyclic ρ hrows h2 h3 h4 h5 h6)
  obtain ⟨_,hu⟩ := hs'.resolve_left (by rintro rfl; exact hn isUnit_one)
  have hsmall : ∀ j : Fin 7, 2 ≤ j.val → ρ (p j) = 0 := by
    intro j hj
    fin_cases j <;> first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | simp at hj
  rcases CycleBoth.one_active hq hs hn hu hsmall hm with ⟨hu,h1⟩ | ⟨hu,h0⟩
  · refine ⟨s,p,hs,hn,hu,?_,hp,hm⟩
    intro j hj
    by_cases h : j = 1
    · exact h.symm ▸ h1
    exact hsmall j (by omega)
  · refine ⟨s,CycleScale.swap p,hs,hn,hu,?_,hp,?_⟩
    · intro j hj
      fin_cases j <;> first | exact h0 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | simp at hj
    · intro n hpos
      rw [swap_moment]
      exact hm n hpos

end Turns.CycleResidue
