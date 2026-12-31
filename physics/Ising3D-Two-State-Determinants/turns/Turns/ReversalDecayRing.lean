import Turns.ReversalProjectionMomentsTensor

/-! # Coefficient subrings for the graded integral logarithm -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries

variable {R : Type*} [CommRing R]

def psRing (S : Subring R) : Subring R⟦X⟧ where
  carrier := {f | ∀ n, coeff n f ∈ S}
  zero_mem' := fun _ => by simp
  one_mem' := fun n => by rw [coeff_one]; split <;> simp
  add_mem' {f g} hf hg n := by rw [map_add]; exact S.add_mem (hf n) (hg n)
  neg_mem' {f} hf n := by rw [map_neg]; exact S.neg_mem (hf n)
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _) (hg _)

def phRing (S : Subring R) : Subring (Phases R) where
  carrier := {f | ∀ e, f.coeff e ∈ S}
  zero_mem' := fun _ => by simp
  one_mem' := fun e => by
    change (AddMonoidAlgebra.single (0 : Exponents) (1:R)).coeff e ∈ S
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split <;> simp
  add_mem' {f g} hf hg e := by
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact S.add_mem (hf e) (hg e)
  neg_mem' {f} hf e := by
    rw [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
    exact S.neg_mem (hf e)
  mul_mem' {f g} hf hg e := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _) (hg _)

theorem mem_psRing {S : Subring R} {f : R⟦X⟧} :
    f ∈ psRing S ↔ ∀ n, coeff n f ∈ S := Iff.rfl

theorem mem_phRing {S : Subring R} {f : Phases R} :
    f ∈ phRing S ↔ ∀ e, f.coeff e ∈ S := Iff.rfl

end Turns.Reversal.ProjectionMoments.Pole
