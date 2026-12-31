import Magnetization.RCCount
import Magnetization.RCSpin

/-!
# Source switching in the ghost graph

At fixed total multiplicities each labelled allocation has the same
weight. Exchanging colours on a path changes just the source pair.
After summation this identifies the connected sector with a product
of one-point numerators, even when both real marks coincide.
-/

namespace Magnetization.RC
open Ising3D Finset Classical SpinGraph

variable {V : Type} [DecidableEq V]

/-- All labels on each edge are distinct. Choose which of these belong
to the second current, with the indicated sources. -/
noncomputable def allocations (E : Finset (Sym2 V)) (m : E → ℕ) (B : Set V) : ℕ :=
  #{L : (e : E) → Finset (Fin (m e)) | currentSources E (fun e ↦ (L e).card) = B}

/-- With the total current fixed, the factorial weight depends only on
the total. The multiplicity is the exact number of labelled allocations. -/
theorem doubleCurrentWeight_labelled (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B P = ∑' m : E → ℕ,
      if P (currentGraph E m) ∧ currentSources E m = symmDiff A B then
        currentWeight E J m * allocations E m B else 0 := by
  simp_rw [allocations, colour_choice_card, sum_choose_sources_eq]
  exact doubleCurrentWeight_eq_tsum E J hJ A B P

/-- At fixed total current, exchanging colours on a path switches the two
sources. If there is no path, the source pair is impossible. -/
theorem allocations_switch (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (m : E → ℕ) (c d : V) (hcd : c ≠ d) :
    allocations E m {c, d} =
      if (currentGraph E m).Reachable c d then allocations E m ∅ else 0 := by
  simp_rw [allocations, colour_choice_card, sum_choose_sources_eq]
  rw [card_filter_sources_pair E hE _ c d hcd, ← currentGraph_eq_indCurrent]
  split <;> simp

/-- Complementary events partition the double-current weight. -/
theorem doubleCurrentWeight_compl (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B (fun G ↦ ¬ P G) =
      currentSum E J A * currentSum E J B - doubleCurrentWeight E J A B P := by
  rw [eq_sub_iff_add_eq, ← doubleCurrentWeight_true E J hJ]
  unfold doubleCurrentWeight
  rw [← (summable_doubleCurrent E J hJ _).tsum_add (summable_doubleCurrent E J hJ _)]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true]
  by_cases hp : P (currentGraph E (p.1 + p.2)) <;> simp [hp]

private theorem marks_ghost_symmDiff (i j g : V) (hi : i ≠ g) (hj : j ≠ g) :
    symmDiff (marks i g) {j, g} = marks i j := by
  by_cases h : i = j
  · subst j
    rw [marks_self, marks, ite_eq_right hi, symmDiff_self, Set.bot_eq_empty]
  rw [marks, ite_eq_right hi, marks, ite_eq_right h]
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- Switching the second ghost pair in the full graph. Repeated marks
in the first current give the vacuum sector. -/
theorem switch_ghost (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (i j g : V) (hi : i ≠ g) (hj : j ≠ g) :
    doubleCurrentWeight E J (marks i j) ∅ (fun G ↦ G.Reachable j g) =
      currentSum E J (marks i g) * currentSum E J (marks j g) := by
  rw [← doubleCurrentWeight_true E J hJ, show marks j g = {j, g} from ite_eq_right hj,
    doubleCurrentWeight_switch E J hE hJ _ j g hj, marks_ghost_symmDiff i j g hi hj]
  simp

/-- The unnormalised truncated correlation is the weight of the
disconnected sector. No division by a marked partition sum is needed. -/
theorem switch_disconnected (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (i j g : V) (hi : i ≠ g) (hj : j ≠ g) :
    doubleCurrentWeight E J (marks i j) ∅ (fun G ↦ ¬ G.Reachable j g) =
      currentSum E J (marks i j) * currentSum E J ∅ -
        currentSum E J (marks i g) * currentSum E J (marks j g) := by
  rw [doubleCurrentWeight_compl E J hJ _ _ (fun G ↦ G.Reachable j g),
    switch_ghost E J hE hJ i j g hi hj]

/-- The finite-field spin covariance is exactly the disconnected
two-current mass divided by the square of the vacuum partition sum. -/
theorem cov_disconnected (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset V) (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j =
      doubleCurrentWeight (bonds E (full A)) (J K h) (marks (some i) (some j)) ∅
          (fun G ↦ ¬ G.Reachable (some j) none) /
        (currentSum (bonds E (full A)) (J K h) ∅) ^ 2 := by
  have hJ : ∀ e ∈ bonds E (full A), 0 ≤ J K h e := fun e _ ↦ J_nn hK hh e
  have hz := currentSum_empty_pos _ _ hJ
  rw [switch_disconnected _ _ (fun e he ↦ (bonds_valid E hE _ e he).1)
      hJ (some i) (some j) none (by simp) (by simp), cov,
    ← pair_ratio E hE hK hh A i j hi hj, ← mean_ratio E hE hK hh A i hi,
    ← mean_ratio E hE hK hh A j hj]
  field_simp

end Magnetization.RC
