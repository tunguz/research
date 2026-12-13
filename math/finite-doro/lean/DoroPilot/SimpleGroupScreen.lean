import DoroPilot.OuterStructure
import DoroPilot.OuterTriality
import DoroPilot.InvolutionTranslation

/-!
# Detecting the possible simple group from ordinary automorphism data

The first test only uses the index of the inner subgroup in a subgroup containing
the derived automorphism group. The second uses the fusion of involution classes.
Neither test asks for a classification of actions satisfying the triality norm.
-/

namespace Doro

open scoped commutatorElement

variable {B : Type} [Group B] {r s : MulAut B}

/-- The rotation is itself a commutator, including for a nonfaithful action. -/
theorem AutomorphismTriality.rotation_commutator (T : AutomorphismTriality r s) :
    ⁅s,r⁆ = r := by
  have h : s*r*(s*r) = 1 := MulEquiv.ext T.dihedral
  have hs : s*s = 1 := MulEquiv.ext T.square
  have hr : r*r*r = 1 := MulEquiv.ext T.cube
  have hi : s*r*s = r⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact h)
  rw [commutatorElement_def, inv_eq_of_mul_eq_one_right hs, hi, ← mul_inv_rev,
    eq_inv_of_mul_eq_one_left hr, inv_inv]

theorem AutomorphismTriality.rotation_mem_derived (T : AutomorphismTriality r s) :
    r ∈ commutator (MulAut B) :=
  T.rotation_commutator ▸ Subgroup.commutator_mem_commutator
    (Subgroup.mem_top s) (Subgroup.mem_top r)

private theorem inner_normal (B : Type) [Group B] :
    (MulAut.conj : B →* MulAut B).range.Normal where
  conj_mem := by
    rintro _ ⟨x,rfl⟩ a
    refine ⟨a x, ?_⟩
    ext y
    change a x * y * (a x)⁻¹ = a (x * a.symm y * x⁻¹)
    rw [map_mul, map_mul, map_inv, a.apply_symm_apply]

/-- Any subgroup containing the rotation has index over its inner part divisible
by three. Apply this to the inner-diagonal subgroup when the quotient is abelian. -/
theorem AutomorphismTriality.three_dvd_outer_index [Finite B] [IsSimpleGroup B]
    (T : AutomorphismTriality r s) (hn : ¬ IsMulCommutative B)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) (D : Subgroup (MulAut B)) (hr : r ∈ D) :
    3 ∣ (MulAut.conj : B →* MulAut B).range.relIndex D := by
  let I := (MulAut.conj : B →* MulAut B).range
  let _ : I.Normal := inner_normal B
  have cu : r*r*r = 1 := MulEquiv.ext T.cube
  have o : orderOf (QuotientGroup.mk' I r) = 3 := by
    apply orderOf_eq_prime
    · rw [pow_succ, pow_two, ← map_mul, ← map_mul, cu, map_one]
    · intro e
      exact T.rotation_outer hn hm ((QuotientGroup.eq_one_iff r).mp e)
  rw [← o]
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (I.pow_relIndex_mem hr)

/-- Ordinary data for the families with diagonal factor of order prime to three,
including the families with abelian outer automorphism group. -/
def SmallDiagonal (B : Type) [Group B] : Prop :=
  ∃ D : Subgroup (MulAut B), commutator (MulAut B) ≤ D ∧
    ¬ 3 ∣ (MulAut.conj : B →* MulAut B).range.relIndex D

/-- The inner-diagonal subgroup may have order divisible by three modulo inners
in types A, ²A, E₆ and ²E₆. There one uses the involution-class tables. -/
def StableInvolutionClasses (B : Type) [Group B] : Prop :=
  ∃ D : Subgroup (MulAut B), commutator (MulAut B) ≤ D ∧
    ∀ a ∈ D, ∀ x : B, orderOf x = 2 → IsConj (a x) x

/-- The required family split from the ordinary finite simple group list and
its automorphism and involution tables, with no reference to a triality action. -/
def SimpleGroupTable : Prop :=
  ∀ (B : Type) [Group B] [Finite B] [IsSimpleGroup B], ¬ IsMulCommutative B →
    SmallDiagonal B ∨ StableInvolutionClasses B ∨
      ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* B)

theorem AutomorphismTriality.not_smallDiagonal [Finite B] [IsSimpleGroup B]
    (T : AutomorphismTriality r s) (hn : ¬ IsMulCommutative B)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) : ¬ SmallDiagonal B := by
  rintro ⟨D,hD,h⟩
  exact h (T.three_dvd_outer_index hn hm D (hD T.rotation_mem_derived))

/-- The group identification before any matching of the automorphisms. -/
theorem AutomorphismTriality.projective_of_moved_class [Finite B] [IsSimpleGroup B]
    (T : AutomorphismTriality r s) (table : SimpleGroupTable) (hn : ¬ IsMulCommutative B)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) (hc : ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* B) := by
  obtain ⟨t, ht, moved⟩ := hc
  rcases table B hn with small | ⟨D,hD,classes⟩ | model
  · exact (T.not_smallDiagonal hn hm small).elim
  · exact (moved (classes _ (hD T.rotation_mem_derived) t ht)).elim
  · exact model

/-- Liebeck's group identification from the ordinary tables, the isolated
involution theorem and even order of finite nonabelian simple groups. -/
theorem AutomorphismTriality.projective_of_tables [Finite B] [IsSimpleGroup B]
    (T : AutomorphismTriality r s) (table : SimpleGroupTable)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder)
    (hn : ¬ IsMulCommutative B) (hm : ∃ x, r x ≠ x ∨ s x ≠ x) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* B) :=
  T.projective_of_moved_class table hn hm (exists_moved_involution zstar even hn T hm)

end Doro
