import Turns.ReversalPolesFluxMul

/-!
# Coefficient subrings in the weighted Laurent expansion

Both convolutions are finite at a fixed coefficient. In particular the
subring argument imposes no uniform lower bound on inner Laurent exponents
as the outer degree varies.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries
variable {A : Type*} [CommRing A]

def gradedSubring (S : Subring A) : Subring (Graded A) where
  carrier := {f | ∀ (j : ℕ) (i : ℤ), (coeff j f).coeff i ∈ S}
  zero_mem' := by
    intro j i
    rw [map_zero,HahnSeries.coeff_zero]
    exact S.zero_mem
  one_mem' := by
    intro j i
    rw [coeff_one]
    split
    · rw [HahnSeries.coeff_one]; split <;> simp
    · rw [HahnSeries.coeff_zero]; exact S.zero_mem
  add_mem' {f g} hf hg j i := by
    rw [map_add,HahnSeries.coeff_add]
    exact S.add_mem (hf j i) (hg j i)
  neg_mem' {f} hf j i := by
    rw [map_neg,HahnSeries.coeff_neg]
    exact S.neg_mem (hf j i)
  mul_mem' {f g} hf hg j i := by
    rw [coeff_mul,HahnSeries.coeff_sum]
    refine S.sum_mem fun ab _ => ?_
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun uv _ => S.mul_mem (hf ab.1 uv.1) (hg ab.2 uv.2)

variable {S : Subring A}

theorem mem_gradedSubring {f : Graded A} :
    f ∈ gradedSubring S ↔ ∀ (j : ℕ) (i : ℤ), (coeff j f).coeff i ∈ S := Iff.rfl

theorem graded_single {a : A} (ha : a ∈ S) (i : ℤ) :
    C (HahnSeries.single i a) ∈ gradedSubring S := by
  intro j r
  rw [coeff_C]
  split
  · by_cases hr : i = r
    · subst r
      simpa using ha
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      exact S.zero_mem
  · rw [HahnSeries.coeff_zero]
    exact S.zero_mem

theorem graded_X : X ∈ gradedSubring S := by
  intro j i
  rw [coeff_X]
  split
  · rw [HahnSeries.coeff_one]; split <;> simp
  · rw [HahnSeries.coeff_zero]; exact S.zero_mem

theorem graded_scalar [Algebra ℚ A] (ha : ∀ a : ℚ, algebraMap ℚ A a ∈ S) (a : ℚ) :
    algebraMap ℚ (Graded A) a ∈ gradedSubring S := by
  have h : algebraMap ℚ (LaurentSeries A) =
      HahnSeries.C.comp (algebraMap ℚ A) := Subsingleton.elim _ _
  rw [PowerSeries.algebraMap_apply,h,RingHom.comp_apply,HahnSeries.C_apply]
  exact graded_single (ha a) _

end Turns.Reversal.Straight.Flux
