import Magnetization.RCIdentification
import Magnetization.RCSwitch
import Magnetization.RCUnit

/-!
# Mass and covariance from the integer-current sectors

Switching selects the event that the two real marks miss the ghost.
Resolve the ghost component in the pair first, then the marked component
of the first current on its complement. Interchanging the disjoint sets
recovers precisely the mixed law on the two exterior graphs.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

/-- Inequality (mass), obtained by keeping one unit on exactly one spoke. -/
theorem mass_bound (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V) (hi : i ∈ A) :
    h * (∑ T ∈ A.powerset, ∑ j ∈ T, w E K h A T i j) ≤ mean E K h A i := by
  rw [← mean_ratio E hE hK hh A i hi]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (unit_mass_full E hK hh A i) (Z_pos E hK hh (full A)).le)
  rw [mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun T ht => ?_
  rw [sum_div]
  exact sum_congr rfl fun j _ => w_eq_event_all E hE hK hh A T i j (mem_powerset.mp ht)

/-- Decomposition by the ghost component after switching, including equal marks. -/
theorem cov_ghost (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j = (∑ S ∈ (A \ {i,j}).powerset, U E K h S *
      currentSum (bonds E (sites (A \ S))) (J K h) (marks (some i) (some j)) *
      Z E K h (sites (A \ S))) / Z E K h (full A) ^ 2 := by
  have hsym : (fun G : SimpleGraph (Option V) => ¬ G.Reachable (some j) none) =
      fun G => ¬ G.Reachable none (some j) :=
    funext fun G => propext (not_congr ⟨fun h => h.symm, fun h => h.symm⟩)
  have hsites : sites ({i,j} : Finset V) = {some i, some j} := by
    ext (_|x) <;> simp
  have hm : marks (some i) (some j) ⊆ (sites ({i,j} : Finset V) : Set (Option V)) := by
    rw [hsites, coe_pair, marks]
    split
    · exact Set.empty_subset _
    · exact fun _ hx => hx
  rw [cov_disconnected E hE hK hh A i j hi hj, hsym, ← mixedMarked_eq_doubleCurrentWeight,
    mixedMarked_miss_pair _ _ _ _ _ _ (fun e he => (bonds_valid E hE _ e he).1),
    ← hsites, ghost_split E hE hK hh A A {i,j} Subset.rfl sdiff_subset _ hm]
  rfl

private theorem swap_components (A : Finset V) (i j : V) (f : Finset V → Finset V → ℝ) :
    (∑ S ∈ (A \ {i,j}).powerset, ∑ T ∈ (A \ S).powerset,
      if i ∈ T ∧ j ∈ T then f S T else 0) =
    ∑ T ∈ A.powerset, if i ∈ T ∧ j ∈ T then ∑ S ∈ (A \ T).powerset, f S T else 0 := by
  have hp (B : Finset V) : (A \ B).powerset = A.powerset.filter (fun S => Disjoint S B) := by
    ext
    simp only [mem_powerset, mem_filter, subset_sdiff]
  simp_rw [hp, sum_filter, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun S _ => ?_
  by_cases ht : i ∈ T ∧ j ∈ T
  · by_cases hd : Disjoint S T
    · have he : Disjoint S ({i,j} : Finset V) :=
        hd.mono_right (insert_subset_iff.mpr ⟨ht.1, singleton_subset_iff.mpr ht.2⟩)
      simp [hd, hd.symm, he, ht]
    · simp [hd, mt (fun h : Disjoint T S => h.symm) hd]
  · simp [ht]

private theorem L_sum_sites (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    currentSum (bonds E (sites A)) (J K h) (marks (some i) (some j)) =
      ∑ T ∈ A.powerset, if i ∈ T ∧ j ∈ T then
        L E K T i j * Z E K h (sites (A \ T)) else 0 := by
  have ht := L_sum E hE hK A i j hi
  simp only [pair_sites E hE hK le_rfl A i j hi hj, Z, Z_sites E hE hK le_rfl] at ht
  simpa only [pair_sites E hE hK hh A i j hi hj, Z, Z_sites E hE hK hh] using ht

/-- Equation (miss) in terms of the factorial-weighted currents, with
no spin cluster coefficients appearing in the sum. -/
theorem covariance (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j = ∑ T ∈ A.powerset, w E K h A T i j * D E K h A T := by
  let f (S T : Finset V) := L E K T i j * (U E K h S *
    Z E K h (sites (A \ S)) * Z E K h (sites ((A \ T) \ S)))
  rw [cov_ghost E hE hK hh A i j hi hj]
  refine Eq.trans (congrArg (fun x => x / Z E K h (full A)^2) (Eq.trans ?_
    (swap_components A i j f))) ?_
  · refine sum_congr rfl fun S hS => ?_
    have hd := (subset_sdiff.mp (mem_powerset.mp hS)).2
    have hi' : i ∈ A \ S := mem_sdiff.mpr ⟨hi, disjoint_right.mp hd (by simp)⟩
    have hj' : j ∈ A \ S := mem_sdiff.mpr ⟨hj, disjoint_right.mp hd (by simp)⟩
    rw [L_sum_sites E hE hK hh _ i j hi' hj', mul_sum, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : i ∈ T ∧ j ∈ T
    · rw [ite_eq_left ht, ite_eq_left ht, sdiff_sdiff_comm]
      unfold f
      ring
    · simp [ht]
  · rw [sum_div]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : i ∈ T ∧ j ∈ T
    · rw [w, ite_eq_left ht, ite_eq_left ht, D_sum E hE hK hh]
      unfold f
      rw [← mul_sum]
      have hp := Z_pos E hK hh (full A)
      have hq := Z_pos E hK hh (full (A \ T))
      field_simp
    · simp [w, ht]

/-- The form used in the finite-volume spin calculation, now derived
from switching and current-component factorization. -/
theorem cov_eq_miss (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j = ∑ T ∈ A.powerset, if j ∈ T then
      mass E K h A T i j * miss E K h A T else 0 := by
  rw [covariance E hE hK hh A i j hi hj]
  refine sum_congr rfl fun T ht => ?_
  by_cases hjt : j ∈ T
  · rw [ite_eq_left hjt, w_eq_mass E hE hK hh A T i j (mem_powerset.mp ht) hjt,
      D_eq_miss E hE hK hh]
  · simp [w, hjt]

theorem mass_sum (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V) (hi : i ∈ A) :
    h * (∑ T ∈ A.powerset, ∑ j ∈ T, mass E K h A T i j) ≤ mean E K h A i := by
  refine le_trans (le_of_eq ?_) (mass_bound E hE hK hh A i hi)
  congr 1
  exact sum_congr rfl fun T ht => sum_congr rfl fun j hj =>
    (w_eq_mass E hE hK hh A T i j (mem_powerset.mp ht) hj).symm

end Magnetization.RC
