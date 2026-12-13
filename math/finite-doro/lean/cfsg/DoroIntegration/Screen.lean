import DoroIntegration.FamilyEntry
import CFSG.RankThree.PartOne.S11d.OutAbstract

/-!
# Ordinary tests on catalogue entries

The familiar diagonal criterion, the CFSG condition OutPNice at three,
and a test on squares of commutators all suffice. This last test is useful
for linear groups since one can correct a conjugator of square determinant.
-/

namespace Doro.Imported

open scoped commutatorElement
open CFSG.RankThree.PartOne.OutStructure

variable {B : Type} [Group B]

/-- In addition to the original family data allow a fusion test for
order-dividing-three automorphisms that are their own commutators. -/
def Entry (B : Type) [Group B] : Prop :=
  FamilyEntry B ∨
    ∀ r s : MulAut B, r*r*r = 1 → ⁅s,r⁆ = r →
      ∀ t : B, orderOf t = 2 → IsConj (r t) t

theorem entry_of_squares (h : ∀ r s : MulAut B, ⁅s,r⁆ = r →
    ∀ t : B, orderOf t = 2 → IsConj ((r*r) t) t) : Entry B := by
  right
  intro r s hc he t ht
  have c := h r s he t ht
  have d := (r*r).toMonoidHom.map_isConj c
  have sq : (r*r)*(r*r) = r := by rw [← mul_assoc (r*r) r, hc, one_mul]
  change IsConj (((r*r)*(r*r)) t) ((r*r) t) at d
  rw [sq] at d
  exact d.trans c

/-- The first three conditions of OutPNice already force r to be inner. -/
theorem entry_of_outPNice (h : OutPNice 3 B) : Entry B := by
  obtain ⟨D,E,_,hD,hE,hC,_⟩ := h
  right
  intro r s hc he t _
  have pow : r ^ (3 ^ 1 : ℕ) = 1 := by rw [pow_one,pow_succ,pow_two,hc]
  have re : r ∈ E := hE r ⟨1, by rw [pow]; exact D.one_mem⟩
  have rd : r ∈ D := he ▸ hC s r re
  obtain ⟨g,hg⟩ := hD r rd 1 (by rw [pow]; exact (Inn B).one_mem)
  rw [← hg]
  exact (isConj_iff.mpr ⟨g,rfl⟩).symm

theorem Entry.projective [Finite B] [IsSimpleGroup B] (data : Entry B)
    {r s : MulAut B} (T : AutomorphismTriality r s)
    (hn : ¬ IsMulCommutative B) (hm : ∃ x, r x ≠ x ∨ s x ≠ x)
    (hc : ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* B) := by
  obtain ⟨t,ht,hmove⟩ := hc
  rcases data with h | h
  · rcases h hn with ⟨D,hD,ab,index | stable⟩ | model
    · have d := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ab
      exact (T.not_smallDiagonal hn hm ⟨D,d,index⟩).elim
    · have d := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ab
      exact (hmove (stable _ (d T.rotation_mem_derived) t ht)).elim
    · exact model
  · exact (hmove (h r s (MulEquiv.ext T.cube) T.rotation_commutator t ht)).elim

end Doro.Imported
