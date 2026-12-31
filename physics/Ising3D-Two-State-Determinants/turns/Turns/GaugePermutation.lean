import Turns.Gauge
import Turns.Permutation

/-!
# Cyclic reduction preserves the walk moments

The axis gauges in the permutation classification use one basis on both
signs. The two cyclic orders exhaust all pairs of distinct axes, so the
classification describes the whole transformed transition rule.
-/

noncomputable section

namespace Turns.Walk

/-- The blocks for the next and previous axes, respectively. The values on
the same axis are discarded by `rule`. -/
def cyclicTurns {R : Type*} (M N : Mat R) : Blocks R :=
  fun u v => if v.1 = u.1 + 1 then M else N

theorem cyclicTurns_same {R : Type*} (M : Mat R) :
    cyclicTurns M M = fun _ _ => M := by
  funext u v
  simp only [cyclicTurns, ite_self]

end Turns.Walk

namespace Turns.Permutation

open Walk (cyclicTurns gauge rule moment Matches)

variable {A C A' C' M N : Mat} {P Q : Fin 3 → Mat} {B : Walk.Blocks ℂ}

/-- Regard the explicit inverse pairs as units, one per ray. -/
def Gauge.units (g : Gauge A C B P Q A' C' M N) (u : Ray) : Matˣ :=
  ⟨P u.1, Q u.1, g.right u.1, g.left u.1⟩

theorem Gauge.rule_eq (g : Gauge A C B P Q A' C' M N) :
    gauge g.units (rule A C B) = rule A' C' (cyclicTurns M N) := by
  funext ⟨i, s⟩ ⟨j, t⟩
  change Q i * rule A C B (i,s) (j,t) * P j = _
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> simp [rule, Walk.rev, g.straight, g.reverse]
  simp only [rule, Walk.rev, Prod.mk.injEq, hij, false_and, ite_false, cyclicTurns]
  split
  · rename_i h
    subst j
    exact g.next i s t
  · rename_i h
    have prev : ∀ i j : Fin 3, i ≠ j → j ≠ i + 1 → j = i - 1 := by decide
    rw [prev i j hij h]
    exact g.prev i s t

theorem Gauge.moment_eq (g : Gauge A C B P Q A' C' M N) (n : ℕ) :
    moment (rule A C B) n = moment (rule A' C' (cyclicTurns M N)) n := by
  rw [← g.rule_eq, Walk.moment_gauge]

theorem Gauge.matches_iff (g : Gauge A C B P Q A' C' M N) (f : ℕ → ℚ) (l : ℂ) :
    Matches f l (rule A C B) ↔ Matches f l (rule A' C' (cyclicTurns M N)) := by
  rw [← g.rule_eq, Walk.matches_gauge_iff]

/-- Any matching rule in the reduced branch gives a matching uniform or
diagonal cyclic rule, with the same multiplier throughout. -/
theorem Reduced.matches {f : ℕ → ℚ} {l : ℂ} (hr : Reduced A C B)
    (hm : Matches f l (rule A C B)) :
    (∃ M, Matches f l (rule A C (fun _ _ => M))) ∨
    (∃ A' C' M : Mat, A'.IsDiag ∧ C'.IsDiag ∧
      Matches f l (rule A' C' (cyclicTurns M (D * M * D)))) := by
  rcases hr with ⟨_, _, M, g⟩ | ⟨_, _, A', C', M, ha, hc, g⟩
  · have h := (g.matches_iff f l).mp hm
    rw [Walk.cyclicTurns_same] at h
    exact Or.inl ⟨M, h⟩
  · exact Or.inr ⟨A', C', M, ha, hc, (g.matches_iff f l).mp hm⟩

end Turns.Permutation
