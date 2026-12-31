import Magnetization.RCComponents

/-!
# Inserting a single unit of ghost current

For a fixed physical component `S` rooted at `i` and a mark `j ∈ S`,
add a single labelled edge from `j` to the ghost. Its multiplicity was
zero, so the factorial weight gains exactly the coupling of that edge.
Deleting ghost edges recovers `S` and the unique occupied ghost bond
incident to it determines `j`. This gives a disjoint subfamily of the
currents with marks `i,g`.
-/

namespace Magnetization.RC

open Ising3D Finset Classical

variable {V : Type} [DecidableEq V]

/-- Insert a single unit on the ghost bond. -/
def addUnit (E : Finset (Sym2 V)) (j g : V) (n : E → ℕ) : E → ℕ :=
  n + fun e : E ↦ if s(j, g) = (e : Sym2 V) then 1 else 0

/-- Currents obtained by adding the unit with specified component and endpoint. -/
def unitSector (E : Finset (Sym2 V)) (i g : V) (S : Finset V) (j : V) : Set (E → ℕ) :=
  addUnit E j g '' {n | currentSources E n = marks i j ∧ component i S (currentGraph E n)}

private theorem addUnit_injective (E : Finset (Sym2 V)) (j g : V) :
    Function.Injective (addUnit E j g) := fun _ _ he ↦ add_right_cancel he

omit [DecidableEq V] in
private theorem unit_old_zero {E : Finset (Sym2 V)} {S : Finset V} {i j g : V}
    {n : E → ℕ} (hc : component i S (currentGraph E n)) (hj : j ∈ S)
    (hg : g ∉ S) (he : s(j, g) ∈ E) : n ⟨s(j, g), he⟩ = 0 := by
  by_contra hn
  have h : (currentGraph E n).Adj j g :=
    (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨⟨he, Nat.pos_of_ne_zero hn⟩, fun h ↦ hg (h ▸ hj)⟩
  exact hg ((hc g).mp (((hc j).mpr hj).trans h.reachable))

private theorem addUnit_weight {E : Finset (Sym2 V)} {S : Finset V} {i j g : V}
    (J : Sym2 V → ℝ) (n : E → ℕ) (hc : component i S (currentGraph E n))
    (hj : j ∈ S) (hg : g ∉ S) (he : s(j, g) ∈ E) :
    currentWeight E J (addUnit E j g n) = J s(j, g) * currentWeight E J n := by
  let e : E := ⟨s(j, g), he⟩
  have hn : n e = 0 := unit_old_zero hc hj hg he
  unfold currentWeight
  rw [← prod_erase_mul _ _ (mem_univ e), ← prod_erase_mul univ (fun a : E ↦
    J a ^ n a / ((n a).factorial : ℝ)) (mem_univ e)]
  have hp : ∀ a ∈ univ.erase e, addUnit E j g n a = n a := by
    intro a ha
    have hne : s(j, g) ≠ (a : Sym2 V) := fun h ↦ (mem_erase.mp ha).1 (Subtype.ext h.symm)
    simp [addUnit, hne]
  rw [prod_congr rfl (fun a ha ↦ by rw [hp a ha])]
  have hu : addUnit E j g n e = 1 := by
    change n e + (if s(j, g) = s(j, g) then 1 else 0) = 1
    simp [hn]
  rw [hu, hn]
  simp [e, mul_comm]

private theorem unitSector_sources {E : Finset (Sym2 V)} {S : Finset V}
    {i j g : V} {m : E → ℕ} (hm : m ∈ unitSector E i g S j)
    (he : s(j, g) ∈ E) (hi : i ≠ g) (hj : j ≠ g) :
    currentSources E m = marks i g := by
  obtain ⟨n, ⟨hs, _⟩, rfl⟩ := hm
  rw [addUnit, currentSources_add, hs, currentSources_single E he, marks, marks, ite_eq_right hi]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← Set.bot_eq_empty, bot_symmDiff]
  rw [ite_eq_right h]
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- Deleting all ghost bonds after insertion recovers the original rooted component. -/
private theorem unitSector_recover {E : Finset (Sym2 V)} {S A : Finset V}
    {i j g : V} {m : E → ℕ} (hm : m ∈ unitSector E i g S j) (hg : g ∉ A)
    (hS : S ⊆ A) : component i S (internal A (currentGraph E m)) := by
  obtain ⟨n, ⟨_, hc⟩, rfl⟩ := hm
  have hle : internal A (currentGraph E (addUnit E j g n)) ≤ currentGraph E n := by
    intro x y h
    rw [internal, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj] at h
    have hne : s(j, g) ≠ s(x, y) := by
      intro he
      exact hg (h.2.1 g (he ▸ Sym2.mem_mk_right j g))
    rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at h ⊢
    simpa only [Set.mem_ofPred_eq, addUnit, Pi.add_apply, ite_eq_right hne, add_zero] using h.1
  have hi : i ∈ S := (hc i).mp .rfl
  have hcl := ((component_iff i S _ hi).mp hc).1
  have hge : internal S (currentGraph E n) ≤ internal A (currentGraph E (addUnit E j g n)) := by
    rw [internal, internal, addUnit, graph_add]
    exact inf_le_inf le_sup_left (SimpleGraph.fromEdgeSet_mono fun _ he v hv ↦ hS (he v hv))
  intro x
  exact ⟨fun h ↦ (hc x).mp (h.mono hle),
    fun hx ↦ (hcl.reachable hi ((hc x).mpr hx)).2.mono hge⟩

private theorem unitSector_unique {E : Finset (Sym2 V)} {A S T : Finset V}
    {i j k g : V} {m : E → ℕ} (hm : m ∈ unitSector E i g S j)
    (hm' : m ∈ unitSector E i g T k) (hg : g ∉ A)
    (hS : S ⊆ A) (hT : T ⊆ A) (hj : j ∈ S) (he : s(j, g) ∈ E) :
    S = T ∧ j = k := by
  have hST : S = T := Finset.ext fun x ↦ ((unitSector_recover hm hg hS x).symm.trans
    (unitSector_recover hm' hg hT x))
  refine ⟨hST, ?_⟩
  subst T
  obtain ⟨n, ⟨_, hc⟩, rfl⟩ := hm
  obtain ⟨p, ⟨_, hc'⟩, h⟩ := hm'
  have hgs : g ∉ S := fun hx ↦ hg (hS hx)
  have hval := congrFun h (⟨s(j, g), he⟩ : E)
  by_contra hne
  have hd : s(k, g) ≠ s(j, g) := by
    intro hkg
    rcases Sym2.eq_iff.mp hkg with ⟨heq, _⟩ | ⟨heq, heq'⟩
    · exact hne heq.symm
    · exact hne (heq.trans heq').symm
  simp only [addUnit, Pi.add_apply, unit_old_zero hc hj hgs he, unit_old_zero hc' hj hgs he,
    ite_eq_right hd, ↓reduceIte] at hval
  contradiction

/-- Exact weight of the retained currents with the given component and endpoint. -/
theorem unitSector_weight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (i g : V) (S : Finset V) (j : V) (hg : g ∉ S) (hj : j ∈ S) (he : s(j, g) ∈ E) :
    (∑' m, (unitSector E i g S j).indicator (currentWeight E J) m) =
      J s(j, g) * event E J (marks i j) (component i S) := by
  have hs : Function.support ((unitSector E i g S j).indicator (currentWeight E J)) ⊆
      Set.range (addUnit E j g) := Set.support_indicator_subset.trans (Set.image_subset_range _ _)
  rw [← (addUnit_injective E j g).tsum_eq hs, event, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Set.indicator_comp_right, unitSector, Set.preimage_image_eq _ (addUnit_injective E j g)]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.comp_apply]
  split
  · next hn => exact addUnit_weight J n hn.2 hj hg he
  · rw [mul_zero]

/-- The retained part of the ghost sector. -/
def oneUnit (E : Finset (Sym2 V)) (A : Finset V) (i g : V) : Set (E → ℕ) :=
  {m | ∃ S ∈ A.powerset, ∃ j ∈ S, m ∈ unitSector E i g S j}

/-- Summing over all components and all endpoints counts each retained current once. -/
theorem unit_mass_exact (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Finset V)
    (i g : V) (hg : g ∉ A) (he : ∀ j ∈ A, s(j, g) ∈ E) (hJ : ∀ e ∈ E, 0 ≤ J e) :
    (∑ S ∈ A.powerset, ∑ j ∈ S, J s(j, g) * event E J (marks i j) (component i S)) =
      ∑' m, (oneUnit E A i g).indicator (currentWeight E J) m := by
  let f := fun S j ↦ (unitSector E i g S j).indicator (currentWeight E J)
  have hs : ∀ S ∈ A.powerset, HasSum (fun m ↦ ∑ j ∈ S, f S j m)
      (∑ j ∈ S, J s(j, g) * event E J (marks i j) (component i S)) := by
    intro S hS
    refine hasSum_sum (f := f S) ?_
    intro j hj
    have hSA := mem_powerset.mp hS
    rw [← unitSector_weight E J i g S j (fun hx ↦ hg (hSA hx)) hj (he j (hSA hj))]
    exact ((summable_currentWeight E J hJ).indicator _).hasSum
  rw [← (hasSum_sum hs).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ oneUnit E A i g
  · rw [Set.indicator_of_mem hm]
    obtain ⟨S, hS, j, hj, hjm⟩ := hm
    have hSA := mem_powerset.mp hS
    have hu := fun T hT k (hm' : m ∈ unitSector E i g T k) ↦
      unitSector_unique hjm hm' hg hSA hT hj (he j (hSA hj))
    rw [sum_eq_single_of_mem S hS]
    · rw [sum_eq_single_of_mem j hj]
      · exact Set.indicator_of_mem hjm _
      · exact fun k _ hne ↦ Set.indicator_of_notMem
          (fun hm' ↦ hne (hu S hSA k hm').2.symm) _
    · intro T hT hne
      exact sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
        (fun hm' ↦ hne (hu T (mem_powerset.mp hT) k hm').1.symm) _
  · rw [Set.indicator_of_notMem hm]
    exact sum_eq_zero fun S hS ↦ sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
      (fun h ↦ hm ⟨S, hS, j, hj, h⟩) _

/-- The single-unit mass is bounded by the entire sector with a ghost mark. -/
theorem unit_mass_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Finset V)
    (i g : V) (hi : i ≠ g) (hg : g ∉ A) (he : ∀ j ∈ A, s(j, g) ∈ E)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    (∑ S ∈ A.powerset, ∑ j ∈ S, J s(j, g) * event E J (marks i j) (component i S)) ≤
      currentSum E J (marks i g) := by
  rw [unit_mass_exact E J A i g hg he hJ, currentSum]
  have hsum := summable_currentWeight E J hJ
  refine (hsum.indicator _).tsum_le_tsum
    (Set.indicator_le_indicator_of_subset ?_ (currentWeight_nonneg E J hJ)) (hsum.indicator _)
  rintro m ⟨S, hS, j, hj, hm⟩
  have hja := mem_powerset.mp hS hj
  exact unitSector_sources hm (he j hja) hi (fun h ↦ hg (h ▸ hja))

/-- Specialization to the physical graph with vertex `none` as ghost. -/
theorem unit_mass_full (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset V) (i : V) :
    h * (∑ T ∈ A.powerset, ∑ j ∈ T, event (bonds E (full A)) (J K h)
      (marks (some i) (some j)) (component (some i) (sites T))) ≤
      currentSum (bonds E (full A)) (J K h) (marks (some i) none) := by
  have he : ∀ j ∈ sites A, s(j, none) ∈ bonds E (full A) := by
    rintro (_|x) hx
    · exact (none_notMem_sites hx).elim
    · rw [bonds_full]
      exact mem_union_right _ (mem_image_of_mem spoke (mem_sites.mp hx))
  refine le_trans (le_of_eq ?_) (unit_mass_le _ _ (sites A) (some i) none (by simp)
    none_notMem_sites he (fun e _ ↦ J_nn hK hh e))
  rw [sum_sites, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mul_sum, sites, sum_map]
  refine sum_congr rfl fun j _ ↦ ?_
  exact congrArg (· * _) (J_spoke K h j).symm

end Magnetization.RC
