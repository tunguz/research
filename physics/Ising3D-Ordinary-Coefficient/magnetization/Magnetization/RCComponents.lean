import Magnetization.RCBase
import Magnetization.RCGraph
import Magnetization.RCCutPadding

/-!
# Exact components of random currents

A component is specified by the vertices reachable from a marked vertex. To
use cut factorization, we characterize this event by closure across the cut
and connectivity within it. The component expansion below applies to a single
current or to two currents on possibly different edge sets.
-/

namespace Magnetization.RC

open Ising3D Finset

variable {V : Type}

/-- A walk starting in a closed set stays there. In particular its endpoints are
connected using just the internal edges. -/
theorem closed.reachable {S : Finset V} {G : SimpleGraph V} (hc : closed S G)
    {i j : V} (hi : i ∈ S) (hr : G.Reachable i j) :
    j ∈ S ∧ (internal S G).Reachable i j := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨hi, .rfl⟩
  | @cons a b c hab _ ih =>
    have hb := (hc a b hab).mp hi
    have h : (internal S G).Adj a b := by
      rw [internal, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
      refine ⟨hab, ?_, hab.ne⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hi
      · exact hb
    exact ⟨(ih hb).1, h.reachable.trans (ih hb).2⟩

/-- The component of the first mark is exactly `S` iff it has no exiting edges
and its internal graph is connected. This includes the singleton case. -/
theorem component_iff (i : V) (S : Finset V) (G : SimpleGraph V) (hi : i ∈ S) :
    component i S G ↔ closed S G ∧ conn S (internal S G) := by
  constructor
  · intro h
    have hc : closed S G := by
      intro x y hxy
      rw [← h x, ← h y]
      exact ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩
    exact ⟨hc, fun x hx y hy =>
      (hc.reachable hx (((h x).mpr hx).symm.trans ((h y).mpr hy))).2⟩
  · rintro ⟨hc, hk⟩ x
    exact ⟨fun hr => (hc.reachable hi hr).1, fun hx => (hk i hi x hx).mono inf_le_left⟩

/-- All edges of the current lie in the underlying finite vertex set. -/
theorem closed_currentGraph (E : Finset (Sym2 V)) (A : Finset V)
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ A) (n : E → ℕ) : closed A (currentGraph E n) := by
  intro x y h
  rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨he, -⟩, -⟩ := h
  exact iff_of_true (hE _ he x (Sym2.mem_mk_left _ _)) (hE _ he y (Sym2.mem_mk_right _ _))

variable [DecidableEq V]

/-- A summable family of graphs with a common finite closed region decomposes
by the root component. Avoidance of `T` requires exactly that this component
lie in the complement of `T`. -/
private theorem sum_components {ι : Type} (w : ι → ℝ) (Q : ι → Prop)
    (G : ι → SimpleGraph V) (A T : Finset V) (i : V) (hi : i ∈ A)
    (hw : Summable w) (hc : ∀ n, closed A (G n)) :
    (∑' n : ι, Set.indicator {n | Q n ∧ ∀ x ∈ T, ¬ (G n).Reachable i x} w n) =
      ∑ S ∈ (A \ T).powerset, if i ∈ S then
        ∑' n : ι, Set.indicator {n | Q n ∧ component i S (G n)} w n else 0 := by
  classical
  let D := (A \ T).powerset.filter (fun S => i ∈ S)
  let f := fun S : Finset V => Set.indicator {n | Q n ∧ component i S (G n)} w
  have hs : ∀ S ∈ D, HasSum (f S) (∑' n, f S n) := fun S _ => (hw.indicator _).hasSum
  rw [← sum_filter, ← (hasSum_sum hs).tsum_eq]
  refine tsum_congr fun n => ?_
  by_cases h : Q n ∧ ∀ x ∈ T, ¬ (G n).Reachable i x
  · let C := A.filter ((G n).Reachable i)
    have hC : component i C (G n) := by
      intro x
      exact Iff.trans ⟨fun hr => ⟨((hc n).reachable hi hr).1, hr⟩, And.right⟩ mem_filter.symm
    have hD : C ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, (hC i).mp .rfl⟩
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hxt => ?_⟩
      exact h.2 x hxt ((hC x).mpr hx)
    rw [Set.indicator_of_mem h, sum_eq_single_of_mem C hD]
    · exact (Set.indicator_of_mem (s := {n | Q n ∧ component i C (G n)})
        (a := n) ⟨h.1, hC⟩ w).symm
    · intro S _ hne
      exact Set.indicator_of_notMem (fun hs => hne (Finset.ext fun x =>
        (hs.2 x).symm.trans (hC x))) _
  · rw [Set.indicator_of_notMem h]
    symm
    refine sum_eq_zero fun S hS => Set.indicator_of_notMem ?_ _
    intro hn
    apply h
    refine ⟨hn.1, fun x hx hr => ?_⟩
    have hsub := mem_powerset.mp (mem_filter.mp hS).1
    exact (mem_sdiff.mp (hsub ((hn.2 x).mp hr))).2 hx

/-- Partition the current sector, with arbitrary sources, over the component of `i`. -/
theorem event_components (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (M : Set V)
    (A : Finset V) (i : V) (hi : i ∈ A) (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ A)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    currentSum E J M = ∑ S ∈ A.powerset, if i ∈ S then event E J M (component i S) else 0 := by
  simpa [currentSum, event] using
    sum_components (currentWeight E J) (fun n => currentSources E n = M) (currentGraph E)
      A ∅ i hi (summable_currentWeight E J hJ) (closed_currentGraph E A hE)

/-- Exact decomposition of a missed connection in the union of one marked
and one sourceless current. The edge sets may differ. -/
theorem mixedMarked_components (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ) (M : Set V)
    (A T : Finset V) (i : V) (hi : i ∈ A)
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ A) (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ A)
    (hJE : ∀ e ∈ E, 0 ≤ J e) (hJF : ∀ e ∈ F, 0 ≤ J e) :
    mixedMarked E F J M (fun G => ∀ x ∈ T, ¬ G.Reachable i x) =
      ∑ S ∈ (A \ T).powerset, if i ∈ S then mixedMarked E F J M (component i S) else 0 := by
  let G := fun p : (E → ℕ) × (F → ℕ) => currentGraph E p.1 ⊔ currentGraph F p.2
  have hc : ∀ p, closed A (G p) := by
    intro p x y h
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
    · exact closed_currentGraph E A hE p.1 x y h
    · exact closed_currentGraph F A hF p.2 x y h
  have h := sum_components (ι := (E → ℕ) × (F → ℕ))
      (fun p => currentWeight E J p.1 * currentWeight F J p.2)
      (fun p => currentSources E p.1 = M ∧ currentSources F p.2 = ∅) G A T i hi
      ((summable_currentWeight E J hJE).mul_of_nonneg (summable_currentWeight F J hJF)
        (currentWeight_nonneg E J hJE) (currentWeight_nonneg F J hJF)) hc
  simp only [and_assoc] at h
  exact h

/-- In particular the two vacuum currents can be taken on different graphs. -/
theorem mixed_components (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A T : Finset V) (i : V) (hi : i ∈ A)
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ A) (hF : ∀ e ∈ F, ∀ v ∈ e, v ∈ A)
    (hJE : ∀ e ∈ E, 0 ≤ J e) (hJF : ∀ e ∈ F, 0 ≤ J e) :
    mixed E F J (fun G => ∀ x ∈ T, ¬ G.Reachable i x) =
      ∑ S ∈ (A \ T).powerset, if i ∈ S then mixed E F J (component i S) else 0 :=
  mixedMarked_components E F J ∅ A T i hi hE hF hJE hJF

omit [DecidableEq V] in
/-- On one graph this agrees with the ordinary double current weight. -/
theorem mixedMarked_eq_doubleCurrentWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (M : Set V) (P : SimpleGraph V → Prop) :
    mixedMarked E E J M P = doubleCurrentWeight E J M ∅ P := by
  simp only [mixedMarked, doubleCurrentWeight, graph_add]

omit [DecidableEq V] in
theorem mixed_eq_doubleCurrentWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (P : SimpleGraph V → Prop) : mixed E E J P = doubleCurrentWeight E J ∅ ∅ P :=
  mixedMarked_eq_doubleCurrentWeight E J ∅ P

/-- A component contains an even number of sources, so when the only sources
are two marks they are necessarily connected. -/
theorem pair_reachable (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (i j : V) (n : E → ℕ) (h : currentSources E n = {i,j}) :
    (currentGraph E n).Reachable i j := by
  classical
  have hpar := even_card_sources_reachable E hE n {i,j} (by rw [h, coe_pair]) i
  by_contra hn
  rw [filter_insert, ite_eq_left (SimpleGraph.Reachable.refl i),
    filter_singleton, ite_eq_right hn] at hpar
  simp at hpar

theorem marks_reachable (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (i j : V) (n : E → ℕ) (h : currentSources E n = marks i j) :
    (currentGraph E n).Reachable i j := by
  by_cases hij : i = j
  · subst j
    exact .rfl
  · rw [marks, ite_eq_right hij] at h
    exact pair_reachable E hE i j n h

/-- No component carrying the first source can omit the second. -/
theorem event_component_zero (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (i j : V) (S : Finset V)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hj : j ∉ S) :
    event E J {i,j} (component i S) = 0 := by
  unfold event
  refine Eq.trans (tsum_congr ?_) tsum_zero
  exact fun n => Set.indicator_of_notMem (fun h =>
    hj ((h.2 j).mp (pair_reachable E hE i j n h.1))) _

/-- Repeated marks cancel in the source set, while the component still contains
their common vertex. -/
theorem event_marks_component_zero (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (i j : V) (S : Finset V) (hE : ∀ e ∈ E, ¬ e.IsDiag) (hj : j ∉ S) :
    event E J (marks i j) (component i S) = 0 := by
  unfold event
  refine Eq.trans (tsum_congr ?_) tsum_zero
  exact fun n => Set.indicator_of_notMem (fun h =>
    hj ((h.2 j).mp (marks_reachable E hE i j n h.1))) _

/-- In the marked sector the ghost misses one mark iff it misses both. -/
theorem mixedMarked_miss_pair (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (i j g : V) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    mixedMarked E F J (marks i j) (fun G => ¬ G.Reachable g j) =
      mixedMarked E F J (marks i j) (fun G => ∀ x ∈ ({i,j} : Finset V), ¬ G.Reachable g x) := by
  classical
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h, hv, hj⟩
    have hr := (marks_reachable E hE i j p.1 h).mono
      (le_sup_left (b := currentGraph F p.2))
    refine ⟨h, hv, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact fun hxg => hj (hxg.trans hr)
    · rwa [mem_singleton.mp hx]
  · exact fun h => ⟨h.1, h.2.1, h.2.2 j (by simp)⟩

end Magnetization.RC
