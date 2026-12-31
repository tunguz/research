import Magnetization.RCIdentification
import Magnetization.RCSwitch

/-!
# The connected coefficient of the two-spin insertion

For each fixed total multiplicity the sign projection, the factorial
weight and the labelled vacuum count give the same coefficient. The
formula is cross-multiplied so the isolated ghost needs no special case.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

/-- The contribution of a prescribed connected even union of total size
`l` is `2^(l + 1) / 2^|A|` times its factorial weight. -/
theorem labelled_weight (A : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A) (ha : A.Nonempty)
    (n : E → ℕ) (hc : conn A (currentGraph E n)) (_hn : currentSources E n = ∅) :
    currentWeight E J n * allocations E n ∅ =
      2 ^ ((∑ e, n e) + 1) / (2 : ℝ) ^ A.card * currentWeight E J n := by
  have he : 2 ^ A.card * allocations E n ∅ = 2 ^ ((∑ e, n e) + 1) := by
    rw [allocations, colour_choice_card]
    exact labelled_allocations A E hE ha n hc
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at he'
  rw [← he', mul_div_cancel_left₀ _ (by positivity), mul_comm]

/-- The spin coefficient of a ghost component is the connected vacuum
sum at doubled couplings times the number of physical spin assignments. -/
theorem ghost_doubled (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset V) :
    ghost E K h S = 2 ^ S.card * event (bonds E (full S)) (fun e => 2 * J K h e)
      ∅ (conn (full S)) := by
  have he := (U_eq_ghost E hE hK hh S).symm.trans (U_doubled E hE hK hh S)
  rw [pow_succ] at he
  field_simp at he
  apply mul_right_cancel₀ (by positivity : 2 ^ (S.card + 1) ≠ (0 : ℝ))
  rw [he, pow_succ]
  ring

open Classical in
/-- Restoring the spin-count normalizations gives the sum of the labelled
even colourings of every connected union. -/
theorem ghost_labelled (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset V) :
    ghost E K h S / (2 ^ S.card) ^ 2 = ∑' n : bonds E (full S) → ℕ,
      if conn (full S) (currentGraph (bonds E (full S)) n) ∧
          currentSources (bonds E (full S)) n = ∅ then
        currentWeight (bonds E (full S)) (J K h) n * allocations (bonds E (full S)) n ∅
      else 0 := by
  rw [← U_eq_ghost E hE hK hh, U, mixed_eq_doubleCurrentWeight,
    doubleCurrentWeight_labelled _ _ (fun e _ => J_nn hK hh e)]
  simp only [symmDiff_self, Set.bot_eq_empty]

end Magnetization.RC
