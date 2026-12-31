import Magnetization.CertificateInner

/-!
# Finite bond percolation

Each subset of A specifies the open bonds. The probability of disjoint
witness events can be summed directly on the powerset. Events on separate
sets of bonds can also be combined by taking the union of configurations.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Finset

variable {E : Type*}

/-- Probability of an event in the product measure with closed probability q. -/
def mass (A : Finset E) (p : Finset E → Prop) : ℝ := by
  classical
  exact ∑ S ∈ A.powerset.filter p, (1 - q) ^ S.card * q ^ (A.card - S.card)

private lemma mass_eq (A : Finset E) (p : Finset E → Prop) [d : DecidablePred p] :
    mass A p = ∑ S ∈ A.powerset.filter p, (1 - q) ^ S.card * q ^ (A.card - S.card) := by
  unfold mass
  have he : (fun S ↦ Classical.propDecidable (p S)) = d := Subsingleton.elim _ _
  rw [he]

private theorem weight_nonneg (A S : Finset E) :
    0 ≤ (1 - q) ^ S.card * q ^ (A.card - S.card) :=
  mul_nonneg (pow_nonneg (by norm_num [q]) _) (pow_nonneg (by norm_num [q]) _)

theorem mass_nonneg (A : Finset E) (p : Finset E → Prop) : 0 ≤ mass A p :=
  sum_nonneg fun S _ ↦ weight_nonneg A S

theorem mass_all (A : Finset E) : mass A (fun _ ↦ True) = 1 := by
  simp [mass, sum_pow_mul_eq_add_pow]

theorem mass_empty (A : Finset E) : mass A (fun S ↦ S = ∅) = q ^ A.card := by
  classical
  rw [mass_eq, sum_eq_single ∅]
  · simp
  · exact fun S hs hne ↦ (hne (mem_filter.mp hs).2).elim
  · simp

theorem mass_nonempty (A : Finset E) : mass A Finset.Nonempty = 1 - q ^ A.card := by
  classical
  have h := sum_filter_add_sum_filter_not A.powerset (fun S ↦ S = ∅)
    (fun S ↦ (1 - q) ^ S.card * q ^ (A.card - S.card))
  rw [sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow] at h
  have he : (Finset.Nonempty : Finset E → Prop) = fun S ↦ ¬ S = ∅ :=
    funext fun _ ↦ propext ne_empty_iff_nonempty.symm
  rw [← mass_empty A, eq_sub_iff_add_eq, add_comm, he, mass_eq, mass_eq]
  exact h

/-- In a union of configurations on disjoint bond sets the two parts can
be recovered uniquely. -/
private lemma recover_left [DecidableEq E] {A B T U : Finset E}
    (hd : Disjoint A B) (ht : T ⊆ A) (hu : U ⊆ B) : (T ∪ U) ∩ A = T := by
  ext e
  rw [mem_inter, mem_union]
  exact ⟨fun h ↦ h.1.resolve_right (fun he ↦ disjoint_left.mp hd h.2 (hu he)),
    fun he ↦ ⟨Or.inl he, ht he⟩⟩

/-- Events on disjoint bond sets give a lower bound for every event they imply. -/
theorem mass_union_le [DecidableEq E] {A B : Finset E} (hd : Disjoint A B)
    (p r s : Finset E → Prop)
    (h : ∀ T ⊆ A, p T → ∀ U ⊆ B, r U → s (T ∪ U)) :
    mass A p * mass B r ≤ mass (A ∪ B) s := by
  classical
  let parts := A.powerset.filter p ×ˢ B.powerset.filter r
  let join (x : Finset E × Finset E) := x.1 ∪ x.2
  have hm {x : Finset E × Finset E} (hx : x ∈ parts) :
      (x.1 ⊆ A ∧ p x.1) ∧ (x.2 ⊆ B ∧ r x.2) := by
    simpa only [parts, mem_product, mem_filter, mem_powerset] using hx
  have hs : parts.image join ⊆ (A ∪ B).powerset.filter s := by
    intro W hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨⟨ht, hp⟩, hu, hr⟩ := hm hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union ht hu), h _ ht hp _ hu hr⟩
  have hinj : Set.InjOn join ↑parts := by
    intro x hx y hy he
    obtain ⟨⟨hxt, _⟩, hxu, _⟩ := hm hx
    obtain ⟨⟨hyt, _⟩, hyu, _⟩ := hm hy
    change x.1 ∪ x.2 = y.1 ∪ y.2 at he
    apply Prod.ext
    · rw [← recover_left hd hxt hxu, he, recover_left hd hyt hyu]
    · rw [← recover_left hd.symm hxu hxt, union_comm, he, union_comm, recover_left hd.symm hyu hyt]
  unfold mass
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs
    (fun W _ _ ↦ weight_nonneg (A ∪ B) W))
  rw [sum_image hinj, sum_mul_sum]
  unfold parts
  rw [sum_product]
  refine sum_congr rfl fun T ht ↦ sum_congr rfl fun U hu ↦ ?_
  have hta := mem_powerset.mp (mem_filter.mp ht).1
  have hub := mem_powerset.mp (mem_filter.mp hu).1
  have hc : A.card + B.card - (T.card + U.card) =
      (A.card - T.card) + (B.card - U.card) := by
    have := card_le_card hta
    have := card_le_card hub
    omega
  simp only [join, card_union_of_disjoint (hd.mono hta hub), card_union_of_disjoint hd, hc, pow_add]
  ring

/-- Mutually exclusive events together have probability at most one. -/
theorem mass_disjoint_le {ι : Type*} (A : Finset E) (I : Finset ι)
    (p : ι → Finset E → Prop)
    (h : ∀ T ⊆ A, ∀ i ∈ I, ∀ j ∈ I, p i T → p j T → i = j) :
    (∑ i ∈ I, mass A (p i)) ≤ 1 := by
  classical
  let event (i : ι) := A.powerset.filter (p i)
  have hd : (↑I : Set ι).PairwiseDisjoint event := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun T hti htj ↦ hne ?_
    exact h T (mem_powerset.mp (mem_filter.mp hti).1) i hi j hj
      (mem_filter.mp hti).2 (mem_filter.mp htj).2
  have hsub : I.biUnion event ⊆ A.powerset := by
    intro T ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hi).1
  unfold mass
  rw [← sum_biUnion hd]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ ↦ weight_nonneg A T)).trans_eq ?_
  rw [sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow]

end Magnetization.Certificate.Inner
