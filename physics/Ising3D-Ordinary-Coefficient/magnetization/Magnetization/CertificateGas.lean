import Ising.Shared.Foundations.Prelude

/-!
# Finite-volume gas with site-dependent complex activities

For an occupied set `T`, each edge of the induced graph contributes one
factor `W`. Deleting a site and conditioning on its occupancy gives the two
terms in `Z_insert`. This is the partition-function recursion of §5.
-/

namespace Magnetization.Certificate.Outer

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `i` among the sites of `S`. -/
def nbr (S : Finset V) (i : V) : Finset V := S.filter (G.Adj i)

/-- Multiply the activities at the specified sites by `W`. -/
def update (W : ℂ) (S : Finset V) (a : V → ℂ) : V → ℂ :=
  fun i ↦ if i ∈ S then W * a i else a i

/-- Each occupied-occupied edge is counted once. -/
def edgeCount (T : Finset V) : ℕ := (G.induce (T : Set V)).edgeFinset.card

omit [DecidableEq V] in
theorem edgeCount_twice (T : Finset V) :
    2 * edgeCount G T = ∑ j ∈ T, (nbr G T j).card := by
  rw [edgeCount, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun j _ ↦ j.val)
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    exact mem_filter.mpr ⟨j.property, hj⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro j hj
    obtain ⟨hjT, hadj⟩ := mem_filter.mp hj
    refine ⟨⟨j, hjT⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj

theorem edgeCount_insert (T : Finset V) (i : V) (hi : i ∉ T) :
    edgeCount G (insert i T) = edgeCount G T + (nbr G T i).card := by
  have hn (j : V) :
      (nbr G (insert i T) j).card = (nbr G T j).card + if G.Adj i j then 1 else 0 := by
    have h : i ∉ T.filter (G.Adj j) := fun h ↦ hi (mem_filter.mp h).1
    by_cases hij : G.Adj i j
    · simp only [nbr, filter_insert, ite_eq_left hij, ite_eq_left hij.symm, card_insert_of_notMem h]
    · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
      simp only [nbr, filter_insert, ite_eq_right hij, ite_eq_right hji, add_zero]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [edgeCount_twice, sum_insert hi, Nat.mul_add, edgeCount_twice]
  simp_rw [hn, sum_add_distrib]
  simp [nbr, two_mul, add_comm, add_assoc]

/-- The partition function of the gas on the finite induced subgraph. -/
def Z (W : ℂ) (S : Finset V) (a : V → ℂ) : ℂ :=
  ∑ T ∈ S.powerset, W ^ edgeCount G T * ∏ j ∈ T, a j

omit [DecidableEq V] in
@[simp] theorem Z_empty (W : ℂ) (a : V → ℂ) : Z G W ∅ a = 1 := by
  have he : edgeCount G ∅ = 0 := by simpa using edgeCount_twice G ∅
  simp [Z, he]

omit [DecidableEq V] in
theorem Z_congr (W : ℂ) (S : Finset V) {a b : V → ℂ} (h : Set.EqOn a b ↑S) :
    Z G W S a = Z G W S b := by
  refine sum_congr rfl fun T hT ↦ congrArg (_ * ·) (prod_congr rfl ?_)
  exact fun j hj ↦ h (mem_powerset.mp hT hj)

theorem prod_update (W : ℂ) (S T : Finset V) (i : V) (a : V → ℂ) (hT : T ⊆ S) :
    ∏ j ∈ T, update W (nbr G S i) a j = W ^ (nbr G T i).card * ∏ j ∈ T, a j := by
  unfold nbr
  rw [← Finset.prod_const, Finset.prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  by_cases hij : G.Adj i j <;> simp [update, hij, hT hj]

/-- Conditioning on occupation of a new site. Every occupied neighbour
gains exactly one extra interaction factor in the second summand. -/
theorem Z_insert (W : ℂ) (S : Finset V) (i : V) (a : V → ℂ) (hi : i ∉ S) :
    Z G W (insert i S) a = Z G W S a + a i * Z G W S (update W (nbr G S i) a) := by
  unfold Z
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  have hit := notMem_of_mem_powerset_of_notMem hT hi
  rw [edgeCount_insert G T i hit, pow_add, prod_insert hit, prod_update G W S T i a
    (mem_powerset.mp hT)]
  ring

end

end Magnetization.Certificate.Outer
