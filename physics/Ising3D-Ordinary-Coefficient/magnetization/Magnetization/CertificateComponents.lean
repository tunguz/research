import Magnetization.CertificateNeighborhood
import Magnetization.CertificateRooted

/-!
# Expansion of the finite-volume gas by its occupied root component

The map (S,T) ↦ S ∪ T is bijective when S is the component containing
x and T is a configuration avoiding S and its neighbours. The boundary
exponents add on such a union.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Magnetization.Certificate.Outer Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def clusters (A : Finset V) (x : V) : Finset (Finset V) := by
  classical
  exact A.powerset.filter (Rooted G x)

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma mem_clusters {A S : Finset V} {x : V} :
    S ∈ clusters G A x ↔ S ⊆ A ∧ Rooted G x S := by
  classical
  simp [clusters]

private lemma avoid {A S T : Finset V} (hT : T ⊆ rest G A S) :
    T ⊆ A ∧ Disjoint S T ∧ ∀ i ∈ S, ∀ j ∈ S ∪ T, G.Adj i j → j ∈ S := by
  refine ⟨fun j hj ↦ (mem_filter.mp (hT hj)).1,
    disjoint_left.mpr (fun _ hs ht ↦ (mem_filter.mp (hT ht)).2.1 hs), ?_⟩
  intro i hi j hj ha
  exact (mem_union.mp hj).elim id (fun h ↦ ((mem_filter.mp (hT h)).2.2 _ hi ha).elim)

theorem sum_components (A : Finset V) (x : V) (f : Finset V → ℂ) :
    ∑ S ∈ clusters G A x, ∑ T ∈ (rest G A S).powerset, f (S ∪ T) =
      ∑ W ∈ A.powerset.filter (fun W ↦ x ∈ W), f W := by
  classical
  rw [sum_sigma' (σ := fun _ ↦ Finset V)]
  refine sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨S, T⟩ hp
    obtain ⟨hs, ht⟩ := mem_sigma.mp hp
    obtain ⟨hsa, hx⟩ := (mem_clusters G).mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsa
      (avoid G (mem_powerset.mp ht)).1), mem_union_left _ hx.1⟩
  · rintro ⟨S, T⟩ hp ⟨U, W⟩ hq he
    change S ∪ T = U ∪ W at he
    obtain ⟨hs, ht⟩ := mem_sigma.mp hp
    obtain ⟨hu, hw⟩ := mem_sigma.mp hq
    have hx := ((mem_clusters G).mp hs).2
    have hy := ((mem_clusters G).mp hu).2
    obtain ⟨_, hdt, hct⟩ := avoid G (mem_powerset.mp ht)
    obtain ⟨_, hdw, hcw⟩ := avoid G (mem_powerset.mp hw)
    have hsu : S = U := by
      apply (unique_rooted G (S ∪ T) (mem_union_left _ hx.1)).unique
      · exact ⟨hx, subset_union_left, hct⟩
      · rw [he]
        exact ⟨hy, subset_union_left, hcw⟩
    subst U
    have htw : T = W := by
      ext j
      have h := Finset.ext_iff.mp he j
      simp only [mem_union] at h
      by_cases hj : j ∈ S
      · exact iff_of_false (disjoint_left.mp hdt hj) (disjoint_left.mp hdw hj)
      · simpa [hj] using h
    subst W
    rfl
  · intro W hw
    obtain ⟨hwa, hx⟩ := mem_filter.mp hw
    have ha := mem_powerset.mp hwa
    obtain ⟨S, ⟨hs, hsw, hc⟩, _⟩ := unique_rooted G W hx
    refine ⟨⟨S, W \ S⟩, mem_sigma.mpr ⟨(mem_clusters G).mpr ⟨hsw.trans ha, hs⟩,
      mem_powerset.mpr ?_⟩, union_sdiff_of_subset hsw⟩
    intro j hj
    obtain ⟨hjw, hjs⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨ha hjw, hjs, fun i hi hij ↦ hjs (hc i hi j hjw hij)⟩

/-- Evaluation of the plus-boundary gas in a given subvolume. -/
def volumeQ (z Y : ℂ) (A : Finset V) : ℂ :=
  ∑ T ∈ A.powerset, z ^ T.card * Y ^ (3 * T.card - edgeCount G T)

omit [DecidableEq V] in
@[simp] lemma volumeQ_empty (z Y : ℂ) : volumeQ G z Y ∅ = 1 := by simp [volumeQ]

/-- Grouping the terms containing x by their root components. -/
theorem component_expansion (z Y : ℂ) (A : Finset V) (x : V)
    (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6) :
    volumeQ G z Y A - volumeQ G z Y (A.erase x) =
      ∑ S ∈ clusters G A x, z ^ (S.card - 1 + 1) * Y ^ (3 * S.card - edgeCount G S) *
        volumeQ G z Y (rest G A S) := by
  let f (T : Finset V) := z ^ T.card * Y ^ (3 * T.card - edgeCount G T)
  have hpart : A.powerset.filter (fun T ↦ x ∉ T) = (A.erase x).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_erase]
  have hp := sum_filter_add_sum_filter_not A.powerset (fun T ↦ x ∈ T) f
  rw [hpart, ← sum_components G] at hp
  rw [sub_eq_iff_eq_add]
  refine hp.symm.trans ?_
  apply congrArg (· + ∑ T ∈ (A.erase x).powerset, f T)
  refine sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hsa, hx⟩ := (mem_clusters G).mp hS
  have hcard : 0 < S.card := card_pos.mpr ⟨x, hx.1⟩
  rw [volumeQ, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have ht := mem_powerset.mp hT
  obtain ⟨hta, hd, _⟩ := avoid G ht
  have hs' := half_boundary G hdeg hsa
  have ht' := half_boundary G hdeg hta
  have he : 3 * (S.card + T.card) - (edgeCount G S + edgeCount G T) =
      (3 * S.card - edgeCount G S) + (3 * T.card - edgeCount G T) := by omega
  unfold f
  rw [card_union_of_disjoint hd, edgeCount_rest_union G ht, he, Nat.sub_add_cancel hcard,
    pow_add, pow_add]
  ring

end Magnetization.Certificate.Inner
