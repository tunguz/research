import Magnetization.RCLink

/-!
# Stopping at the first entrance to the marked component

The first current has marks `i,j`. Its component `S` at `i` already connects
every vertex in `S` to `j`. A path from the ghost that hits `S` can be stopped
at its first entrance. Consequently all edges internal to `S` of the first
current can be discarded when testing for such a path. This gives an
identity separately for each term in the covariance decomposition.
-/

namespace Magnetization.RC

open Ising3D Finset

variable {V : Type}

/-- If all edges of `H` lie in `S`, then adding them cannot create a first
entrance into `S`. The walk induction maintains that `G` alone cannot reach
`S` from the current vertex. -/
theorem first_entrance (S : Finset V) (G H : SimpleGraph V) (g : V)
    (hH : ∀ x y, H.Adj x y → x ∈ S) :
    (∀ x ∈ S, ¬ (G ⊔ H).Reachable g x) ↔ ∀ x ∈ S, ¬ G.Reachable g x := by
  constructor
  · exact fun h x hx hr => h x hx (hr.mono le_sup_left)
  · rintro h x hx ⟨p⟩
    induction p with
    | nil => exact h _ hx .rfl
    | @cons a b c hab _ ih =>
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with hab | hab
      · exact ih (fun y hy hr => h y hy (hab.reachable.trans hr)) hx
      · exact h a (hH a b hab) .rfl

/-- On an internally connected set a missed connection to one marked
vertex is equivalent to no entrance into the entire set. -/
theorem miss_iff_no_entrance (S : Finset V) (G H : SimpleGraph V) (j g : V)
    (hj : j ∈ S) (hH : ∀ x y, H.Adj x y → x ∈ S) (hc : conn S H) :
    ¬ (G ⊔ H).Reachable j g ↔ ∀ x ∈ S, ¬ G.Reachable g x := by
  rw [← first_entrance S G H g hH]
  exact ⟨fun h x hx hr => h (((hc j hj x hx).mono le_sup_right).trans hr.symm),
    fun h hr => h j hj hr.symm⟩

variable [DecidableEq V]

noncomputable section

/-- The numerator for one fixed value of the first marked component. -/
def markedPiece (B : Finset (Sym2 V)) (J : Sym2 V → ℝ) (S : Finset V) (i j g : V) : ℝ :=
  ∑' p : (B → ℕ) × (B → ℕ),
    Set.indicator {p : (B → ℕ) × (B → ℕ) |
      currentSources B p.1 = marks i j ∧ currentSources B p.2 = ∅ ∧
      component i S (currentGraph B p.1) ∧ ¬ (currentGraph B (p.1 + p.2)).Reachable j g}
      (fun p => currentWeight B J p.1 * currentWeight B J p.2) p

/-- The contribution to the covariance from the first marked component `T`. -/
def piece (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) (i j : V) : ℝ :=
  markedPiece (bonds E (full A)) (J K h) (sites T) (some i) (some j) none /
    Z E K h (full A) ^ 2

/-- Assemble the connected part of the first current, the untouched second
current and the exterior of the first current. -/
private def pieceJoin (B : Finset (Sym2 V)) (S : Finset V) :
    ((inner B S → ℕ) × ((B → ℕ) × (outer B S → ℕ))) ↪ ((B → ℕ) × (B → ℕ)) where
  toFun p := (cutJoin B S (p.1, p.2.2), p.2.1)
  inj' p q h := by
    have h1 := (cutJoin B S).injective (congrArg Prod.fst h)
    exact Prod.ext (Prod.mk.inj h1).1 (Prod.ext (congrArg Prod.snd h) (Prod.mk.inj h1).2)

private theorem cut_miss (B : Finset (Sym2 V)) (S : Finset V) (j g : V)
    (hj : j ∈ S) (u : inner B S → ℕ) (v : B → ℕ) (w : outer B S → ℕ)
    (hc : conn S (currentGraph (inner B S) u)) :
    ¬ (currentGraph B (cutJoin B S (u,w) + v)).Reachable j g ↔
      ∀ x ∈ S, ¬ (currentGraph B v ⊔ currentGraph (outer B S) w).Reachable g x := by
  classical
  rw [graph_add, cutJoin_graph, sup_comm _ (currentGraph B v), sup_comm (currentGraph (inner B S) u),
    ← sup_assoc]
  apply miss_iff_no_entrance S _ _ j g hj _ hc
  intro x y h
  obtain ⟨⟨he, -⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
  exact (mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)

private theorem two_marks_subset {i j : V} {S : Finset V} (hi : i ∈ S) (hj : j ∈ S) :
    marks i j ⊆ (S : Set V) := by
  unfold marks
  split
  · exact Set.empty_subset _
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hi
    · rwa [Set.mem_singleton_iff.mp hx, mem_coe]

/-- Cutting only the first current splits off its connected marked interior.
The remaining event concerns a full vacuum and a vacuum on the exterior. -/
theorem markedPiece_cut (B : Finset (Sym2 V)) (J : Sym2 V → ℝ) (S : Finset V)
    (i j g : V) (hi : i ∈ S) (hj : j ∈ S) (hJ : ∀ e ∈ B, 0 ≤ J e) :
    markedPiece B J S i j g =
      event (inner B S) J (marks i j) (conn S) *
        mixed B (outer B S) J (fun G => ∀ x ∈ S, ¬ G.Reachable g x) := by
  have hI : ∀ e ∈ inner B S, 0 ≤ J e := fun _ he => hJ _ (inner_sub B S he)
  have hO : ∀ e ∈ outer B S, 0 ≤ J e := fun _ he => hJ _ (outer_sub B S he)
  unfold markedPiece event mixed
  refine tsum_split (pieceJoin B S) _ _ _ _ _ _
    (summable_currentWeight _ _ hI)
    ((summable_currentWeight _ _ hJ).mul_of_nonneg (summable_currentWeight _ _ hO)
      (currentWeight_nonneg _ _ hJ) (currentWeight_nonneg _ _ hO))
    (currentWeight_nonneg _ _ hI)
    (fun p => mul_nonneg (currentWeight_nonneg _ _ hJ p.1) (currentWeight_nonneg _ _ hO p.2))
    ?_ ?_ ?_
  · rintro ⟨n,m⟩ hp
    have hc := ((component_iff i S _ hi).mp hp.2.2.1).1
    obtain ⟨⟨u,w⟩, hu⟩ := cutJoin_range B S n hc
    exact ⟨(u,m,w), Prod.ext hu rfl⟩
  · rintro ⟨u,v,w⟩
    have hs := cutJoin_sources B S (u,w) (marks i j) ∅ (two_marks_subset hi hj) (by simp)
    rw [Set.union_empty] at hs
    have he : pieceJoin B S (u,v,w) = (cutJoin B S (u,w), v) := rfl
    simp only [Set.mem_ofPred_eq, he, hs, component_iff i S _ hi,
      cutJoin_closed, cutJoin_internal, true_and]
    constructor
    · rintro ⟨⟨hu,hw⟩,hv,hc,hmiss⟩
      exact ⟨⟨hu,hc⟩,hv,hw,(cut_miss B S j g hj u v w hc).mp hmiss⟩
    · rintro ⟨⟨hu,hc⟩,hv,hw,hmiss⟩
      exact ⟨⟨hu,hw⟩,hv,hc,(cut_miss B S j g hj u v w hc).mpr hmiss⟩
  · rintro ⟨u,v,w⟩
    change currentWeight B J (cutJoin B S (u,w)) * currentWeight B J v = _
    rw [cutJoin_weight, mul_assoc, mul_comm (currentWeight (outer B S) J w)]

private theorem markedPiece_split (B : Finset (Sym2 V)) (J : Sym2 V → ℝ) (S : Finset V)
    (i j g : V) (hB : ∀ e ∈ B, ¬ e.IsDiag) (hJ : ∀ e ∈ B, 0 ≤ J e) :
    markedPiece B J S i j g * currentSum (outer B S) J ∅ =
      event B J (marks i j) (component i S) *
        mixed B (outer B S) J (fun G => ∀ x ∈ S, ¬ G.Reachable g x) := by
  by_cases hs : i ∈ S ∧ j ∈ S
  · obtain ⟨hi,hj⟩ := hs
    have hc : component i S = fun G => closed S G ∧ conn S (internal S G) :=
      funext fun G => propext (component_iff _ _ _ hi)
    rw [markedPiece_cut B J S i j g hi hj hJ, hc,
      event_cut _ _ _ _ (two_marks_subset hi hj) hJ (conn S), mul_right_comm]
  · have hn : ∀ n : B → ℕ, currentSources B n = marks i j →
        ¬ component i S (currentGraph B n) :=
      fun n h hc => hs ⟨(hc i).mp .rfl, (hc j).mp (marks_reachable _ hB _ _ n h)⟩
    have h1 : markedPiece B J S i j g = 0 := by
      unfold markedPiece
      refine Eq.trans (tsum_congr ?_) tsum_zero
      refine fun p => Set.indicator_of_notMem ?_ _
      exact fun h => hn p.1 h.1 h.2.2.1
    have h2 : event B J (marks i j) (component i S) = 0 := by
      unfold event
      refine Eq.trans (tsum_congr ?_) tsum_zero
      refine fun n => Set.indicator_of_notMem ?_ _
      exact fun h => hn n h.1 h.2
    rw [h1, h2, zero_mul, zero_mul]

/-- The per-component factorization in the covariance identity. When `i = j`
the first current is a vacuum with a marked root. -/
theorem piece_eq (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (i j : V) (ht : T ⊆ A) :
    piece E K h A T i j = w E K h A T i j * D E K h A T := by
  have he := markedPiece_split (bonds E (full A)) (J K h) (sites T) (some i) (some j) none
    (fun e he => (bonds_valid E hE _ e he).1) (fun e _ => J_nn hK hh e)
  rw [outer_bonds, full_sdiff_sites] at he
  have hz : 0 < Z E K h (full A) := currentSum_empty_pos _ _ (fun e _ => J_nn hK hh e)
  have ho : 0 < Z E K h (full (A \ T)) := currentSum_empty_pos _ _ (fun e _ => J_nn hK hh e)
  rw [piece, w_eq_event_all E hE hK hh A T i j ht, D, div_mul_div_comm, ← he]
  change _ = _ * Z E K h (full (A \ T)) / _
  field_simp

end
end Magnetization.RC
