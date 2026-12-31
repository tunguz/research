import Magnetization.SpinLaws
import Magnetization.Link
import Magnetization.Paired
import Magnetization.SpinPositive

/-!
# The covariance as a weighted sum of missed connections

In the two-copy identity, first expand the zero-field two-point numerator
left outside the ghost component. Interchanging the disjoint sets indexing
the two expansions isolates the component of the first marked site.
-/

namespace Magnetization.SpinGraph

open Finset Classical

variable {V : Type} [DecidableEq V]

private theorem powerset_diff (A S : Finset V) :
    (A \ S).powerset = A.powerset.filter (fun T => Disjoint T S) := by
  ext
  simp only [mem_powerset, mem_filter, subset_sdiff]

private theorem swap_disjoint (A : Finset V) (g : Finset V → Finset V → ℝ) :
    (∑ S ∈ A.powerset, ∑ T ∈ (A \ S).powerset, g S T) =
      ∑ T ∈ A.powerset, ∑ S ∈ (A \ T).powerset, g S T := by
  simp_rw [powerset_diff, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun S _ => ?_
  exact if_congr disjoint_comm rfl rfl

private theorem link_zero_of_notMem (E : Finset (V × V)) (K : ℝ)
    (T : Finset V) (i j : V) (hi : i ∉ T) : link E K T i j = 0 := by
  exact sum_eq_zero fun F hF => (hi ((mem_filter.mp hF).2.1 (mem_singleton_self i))).elim

theorem mass_nn (E : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) (h : ℝ)
    (A T : Finset V) (i j : V) : 0 ≤ mass E K h A T i j :=
  div_nonneg (mul_nonneg (link_nn E hK T i j) (part_pos E K h _).le) (part_pos E K h _).le

/-- Inserting one unit of field at a site of a rooted component gives
a lower bound on the first spin's magnetization. -/
theorem mass_sum (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset V) (i : V) (hi : i ∈ A) :
    h * (∑ T ∈ A.powerset, ∑ j ∈ T, mass E K h A T i j) ≤ mean E K h A i := by
  simp only [mass, mean, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (link_mass E hK hh A i hi) (part_pos E K h A).le

/-- Expand the two-point function on the complement of the ghost component
`S`, allowing all `S` since a term meeting either mark vanishes. -/
private theorem cov_expanded (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j * (part E K h A)^2 =
      ∑ S ∈ A.powerset, ∑ T ∈ (A \ S).powerset, if j ∈ T then
        link E K T i j * (ghost E K h S * part E K 0 (A \ S) * part E K 0 ((A \ T) \ S))
        else 0 := by
  rw [paired_cov_all E K h A i j hi hj]
  refine Eq.trans ?_ (sum_subset
    (show (A \ {i,j}).powerset ⊆ A.powerset from powerset_mono.mpr sdiff_subset) ?_)
  · refine sum_congr rfl fun S hS => ?_
    have hd := (subset_sdiff.mp (mem_powerset.mp hS)).2
    have hi' : i ∈ A \ S := mem_sdiff.mpr ⟨hi, disjoint_right.mp hd (by simp)⟩
    have hj' : j ∈ A \ S := mem_sdiff.mpr ⟨hj, disjoint_right.mp hd (by simp)⟩
    rw [link_sum E K _ i j hi' hj', mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : j ∈ T
    · have he : (A \ S) \ T = (A \ T) \ S := sdiff_sdiff_comm
      rw [ite_eq_left ht, ite_eq_left ht, he]
      ring
    · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
  · intro S hS hbad
    refine sum_eq_zero fun T hT => ?_
    by_cases ht : j ∈ T
    · have hnot : i ∉ T := by
        intro hit
        apply hbad
        refine mem_powerset.mpr (subset_sdiff.mpr ⟨mem_powerset.mp hS, ?_⟩)
        have hd := (subset_sdiff.mp (mem_powerset.mp hT)).2
        apply disjoint_right.mpr
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact disjoint_left.mp hd hit
        · exact disjoint_left.mp hd ht
      rw [ite_eq_left ht, link_zero_of_notMem _ _ _ _ _ hnot, zero_mul]
    · rw [ite_eq_right ht]

/-- The covariance of two marked spins, allowing coincident sites, is a sum over the
component of the first mark weighted by the missed-connection probability. -/
theorem cov_eq_miss_all (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j = ∑ T ∈ A.powerset,
      if j ∈ T then mass E K h A T i j * miss E K h A T else 0 := by
  have ha := part_pos E K h A
  apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
  rw [cov_expanded E K h A i j hi hj, swap_disjoint, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : j ∈ T
  · simp only [ht, ↓reduceIte, ← mul_sum, mass, miss]
    have hb := part_pos E K h (A \ T)
    field_simp
  · simp [ht]

/-- Off-diagonal specialization for the long-range sum. -/
theorem cov_eq_miss (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) (_hne : i ≠ j) :
    cov E K h A i j = ∑ T ∈ A.powerset,
      if j ∈ T then mass E K h A T i j * miss E K h A T else 0 :=
  cov_eq_miss_all E K h A i j hi hj

/-- Cauchy–Schwarz bounds the missed-connection weight by one.
The squared norms use the two-copy identity with no pinned spins. -/
theorem miss_mem (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) : miss E K h A T ∈ Set.Icc (0 : ℝ) 1 := by
  let w (B S : Finset V) := ghost E K h S * part E K 0 (B \ S) ^ 2
  have hw (B S : Finset V) : 0 ≤ w B S := mul_nonneg (ghost_nn E hK hh S) (sq_nonneg _)
  have hn (B : Finset V) : ∑ S ∈ B.powerset, w B S = (part E K h B) ^ 2 := by
    have hm (a : ℝ) (B : Finset V) : marg E K a B ∅ ∅ = part E K a B := by
      simp [marg, part]
    simpa only [w, hm, part_neg, sdiff_empty, sq] using (two_copy E K h B ∅ ∅ (empty_subset _)).symm
  have hp := mul_pos (part_pos E K h A) (part_pos E K h (A \ T))
  have ha := sum_le_sum_of_subset_of_nonneg
    (show (A \ T).powerset ⊆ A.powerset from powerset_mono.mpr sdiff_subset)
    (f := w A) (fun S _ _ => hw A S)
  unfold miss
  constructor
  · exact div_nonneg (sum_nonneg fun S _ => mul_nonneg
      (mul_nonneg (ghost_nn E hK hh S) (part_pos E K 0 _).le) (part_pos E K 0 _).le) hp.le
  · rw [div_le_one hp]
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow, ← hn, ← hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sum_nonneg fun S _ => hw _ S))
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun S _ => hw _ S) (fun S _ => hw _ S)
      (fun S _ => le_of_eq ?_)
    unfold w
    ring

/-- The finite-volume susceptibility bound applies on any finite graph,
without translation invariance. -/
theorem graph_susceptibility_bound (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset V) (i : V) (hi : i ∈ A) :
    h * (∑ j ∈ A, cov E K h A i j) ≤ mean E K h A i := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh) (mass_sum E hK hh A i hi)
  rw [sum_congr rfl (fun j hj => cov_eq_miss_all E K h A i j hi hj), sum_comm]
  refine sum_le_sum fun T hT => ?_
  rw [sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hT)]
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (mass_nn E hK h A T i j)
    (miss_mem E hK hh A T).2

end Magnetization.SpinGraph
