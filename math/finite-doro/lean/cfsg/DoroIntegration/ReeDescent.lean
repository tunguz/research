import Mathlib
import TauCeti.GroupTheory.FixedPointCandidate

/-!
# Descent along normal embeddings

When a fixed group has simple nonabelian derived central quotient, any
normal subgroup with nonabelian derived subgroup has the same quotient.
This allows an embedding of the adjoint model in a possibly larger group
of matrix points.
-/

namespace Doro.Imported

open TauCeti

theorem derived_equiv_of_normal {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (hn : f.range.Normal)
    [Nontrivial (DerivedCentralQuotient A)] [IsSimpleGroup (DerivedCentralQuotient B)]
    (hb : ¬ IsMulCommutative (DerivedCentralQuotient B)) :
    Nonempty (DerivedCentralQuotient B ≃* DerivedCentralQuotient A) := by
  have hmap : (commutator A).map f = ⁅f.range, f.range⁆ := by
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator]
    rfl
  have hle : (commutator A).map f ≤ commutator B := by
    rw [hmap]
    exact Subgroup.commutator_mono le_top le_top
  let j : commutator A →* commutator B :=
    (f.comp (commutator A).subtype).codRestrict _ (fun x => hle ⟨x, x.property, rfl⟩)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hjn : j.range.Normal := by
    have eq : j.range = ((commutator A).map f).comap (commutator B).subtype := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a, a.property, rfl⟩
      · rintro ⟨a,ha,he⟩
        exact ⟨⟨a,ha⟩, Subtype.ext he⟩
    rw [eq,hmap]
    exact Subgroup.Normal.comap inferInstance _
  let q := QuotientGroup.mk' (Subgroup.center (commutator B))
  let π : commutator A →* DerivedCentralQuotient B := q.comp j
  have hker : π.ker ≤ Subgroup.center (commutator A) := by
    intro x hx
    have hx' : j x ∈ Subgroup.center (commutator B) :=
      (QuotientGroup.eq_one_iff _).mp (show q (j x) = 1 from hx)
    exact Subgroup.mem_center_iff.mpr fun y => hj (by
      rw [map_mul,map_mul, Subgroup.mem_center_iff.mp hx' (j y)])
  have hsurj : Function.Surjective π := by
    have hN : π.range.Normal := by
      rw [show π = q.comp j from rfl, MonoidHom.range_comp]
      exact hjn.map q (QuotientGroup.mk'_surjective _)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal π.range with e | e
    · have hc : IsMulCommutative ↥(commutator A) := by
        apply isMulCommutative_iff.mpr
        intro x y
        have h : y ∈ π.ker := by
          have hy : π y ∈ π.range := ⟨y,rfl⟩
          rwa [e, Subgroup.mem_bot] at hy
        exact Subgroup.mem_center_iff.mp (hker h) x
      exact (not_subsingleton (DerivedCentralQuotient A)
        (DerivedCentralQuotient.subsingleton_iff.mpr hc)).elim
    · exact MonoidHom.range_eq_top.mp e
  have heq : π.ker = Subgroup.center (commutator A) := by
    refine le_antisymm hker ?_
    intro x hx
    have h : π x ∈ Subgroup.center (DerivedCentralQuotient B) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨a,rfl⟩ := hsurj y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx a]
    rwa [TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hb,
      Subgroup.mem_bot] at h
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective π hsurj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq heq)⟩

end Doro.Imported

namespace Doro.Imported

open TauCeti

/-- A normal inclusion on fixed points suffices for descent. The conjugate
only needs to land in the larger image before taking fixed points. -/
theorem fixed_equiv_of_conjugates {A B : Type} [Group A] [Group B]
    (α : A →* A) (β : B →* B) (f : A →* B)
    (hf : Function.Injective f) (h : ∀ a, β (f a) = f (α a))
    (hn : ∀ (b : B), β b = b → ∀ (a : A), α a = a → b * f a * b⁻¹ ∈ f.range)
    [Nontrivial (FixedPointCandidate α)] [IsSimpleGroup (FixedPointCandidate β)]
    (hb : ¬ IsMulCommutative (FixedPointCandidate β)) :
    Nonempty (FixedPointCandidate β ≃* FixedPointCandidate α) := by
  let j : fixedSubgroup α →* fixedSubgroup β :=
    (f.comp (fixedSubgroup α).subtype).codRestrict _ (fun x => mem_fixedSubgroup.mpr
      ((h x).trans (congrArg f (mem_fixedSubgroup.mp x.property))))
  refine derived_equiv_of_normal j (fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))) ?_ hb
  constructor
  rintro _ ⟨x, rfl⟩ b
  obtain ⟨a,ha⟩ := hn b (mem_fixedSubgroup.mp b.property) x (mem_fixedSubgroup.mp x.property)
  have ha' : f a = (b * j x * b⁻¹).val := ha
  have : a ∈ fixedSubgroup α := by
    apply mem_fixedSubgroup.mpr
    apply hf
    rw [← h, ha']
    exact mem_fixedSubgroup.mp (b * j x * b⁻¹).property
  exact ⟨⟨a,this⟩,Subtype.ext ha⟩

end Doro.Imported
