import Turns.CycleRowDivWeight
import Turns.CycleRowDivOrbit

/-!
# The divided trace at eighteen from the three six-step traces

The reduced expression uses an arbitrary Frobenius lift on the original
coefficient ring. The identity holds before any coefficient expansion or
modular evaluation and does not require cancellation of a group order.
-/

namespace Turns.CycleRow.Nine
open Walk Function Finset

variable {R : Type*} [CommRing R]

theorem sum_fixed (T : Blocks R) :
    (∑ w : Word 18 with rootedWord w ∧ rot^[3] w = w, short T w) =
      ∑ a : Fin 3, ∑ w : Word 6 with rootedWord w, wtCT T a w := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => repeatWord x.1 x.2)
  · rintro ⟨a,w⟩ h
    have hh := (mem_filter.mp (mem_product.mp h).2).2
    exact mem_filter.mpr ⟨mem_univ _,repeat_root hh a,repeat_fixed hh a⟩
  · rintro ⟨a,w⟩ hw ⟨b,v⟩ hv h
    have h₁ := (mem_filter.mp (mem_product.mp hw).2).2
    have h₂ := (mem_filter.mp (mem_product.mp hv).2).2
    change repeatWord a w = repeatWord b v at h
    have ha := repeat_six h₁ a
    rw [h, repeat_six h₂] at ha
    have hb := congrArg first h
    rw [first_repeat, first_repeat] at hb
    have hab : a = b := congrArg Prod.fst ha.symm
    exact Prod.ext hab hb
  · intro w hw
    obtain ⟨_,hroot,hfix⟩ := mem_filter.mp hw
    refine ⟨((w 6).1.1, first w), mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, ?_⟩⟩, fixed_repeat hfix⟩
    exact hroot
  · rintro ⟨a,w⟩ _
    exact (short_repeat T a w).symm

theorem orbit_nine (φ : R →+* R) (hφ : ∀ a : R, 3 ∣ a^3 - φ a) (A C M N : Mat R) :
    let T := rule A C (cyclicTurns M N)
    9 ∣ (∑ w : Word 18 with rootedWord w, wtCT T 0 w) -
      φ (∑ a : Fin 3, ∑ w : Word 6 with rootedWord w, wtCT T a w) := by
  dsimp only
  rw [← sum_fixed, ← Finset.filter_filter]
  apply orbit_congr φ hφ
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _, turn_root _ _⟩
  · exact fun x hx => rot_nine (mem_filter.mp hx).2
  · exact fun x _ => wt_rotate A C M N x
  · exact fun x _ h => short_rotate A C M N h
  · exact fun x _ h => wt_cube A C M N h
  · exact fun x _ h => short_cube A C M N h

end Turns.CycleRow.Nine
