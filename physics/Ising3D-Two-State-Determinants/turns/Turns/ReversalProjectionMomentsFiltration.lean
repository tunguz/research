import Turns.ReversalProjectionMomentsSector

/-!
# A second filtration independent of the total parameter grading

The inner variable η marks just p,E,q. In the Laurent phase ring the
coefficient of an exponent vector e lies in filtration degree cost e.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Finset

variable {R : Type*} [CommRing R]

structure Filtration (R : Type*) [CommRing R] where
  F : ℕ → Ideal R
  full : ∀ a, a ∈ F 0
  mono : ∀ {n m : ℕ}, n ≤ m → F m ≤ F n
  mul : ∀ {n m : ℕ} {a b : R}, a ∈ F n → b ∈ F m → a*b ∈ F (n+m)

namespace Filtration
variable (u : Filtration R)

def ps : Filtration R⟦X⟧ where
  F n := {
    carrier := {f | ∀ i, coeff i f ∈ u.F n}
    zero_mem' := by intro i; rw [map_zero]; exact (u.F n).zero_mem
    add_mem' := by intro f g hf hg i; rw [map_add]; exact (u.F n).add_mem (hf i) (hg i)
    smul_mem' := by
      intro a f hf i
      rw [smul_eq_mul, coeff_mul]
      exact (u.F n).sum_mem fun z _ => Ideal.mul_mem_left _ _ (hf z.2)
  }
  full _ _ := u.full _
  mono := fun h _ hf i => u.mono h (hf i)
  mul := by
    intro n m a b ha hb i
    rw [coeff_mul]
    exact (u.F (n+m)).sum_mem fun z _ => u.mul (ha z.1) (hb z.2)

def variableOrder (R : Type*) [CommRing R] : Filtration R⟦X⟧ where
  F n := Ideal.span {(X : R⟦X⟧)^n}
  full a := Ideal.mem_span_singleton.mpr (by simp)
  mono := by
    intro n m h a ha
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ h).trans (Ideal.mem_span_singleton.mp ha))
  mul := by
    intro n m a b ha hb
    rw [Ideal.mem_span_singleton, pow_add]
    exact mul_dvd_mul (Ideal.mem_span_singleton.mp ha) (Ideal.mem_span_singleton.mp hb)

theorem coeff_mem {i : ℕ} {a : R⟦X⟧} (ha : a ∈ u.ps.F i) (j : ℕ) :
    PowerSeries.coeff j a ∈ u.F i := ha j

theorem C_mem {i : ℕ} {a : R} (ha : a ∈ u.F i) : C a ∈ u.ps.F i := by
  intro j
  rw [coeff_C]
  split
  · exact ha
  · exact (u.F i).zero_mem

def phases : Subring (Phases R) where
  carrier := {P | ∀ e, P.coeff e ∈ u.F (cost e)}
  zero_mem' := by intro e; simp
  one_mem' := by
    intro e
    change (AddMonoidAlgebra.single (0 : Exponents) (1:R)).coeff e ∈ _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · subst e; exact u.full _
    · exact (u.F _).zero_mem
  add_mem' := fun ha hb e => (u.F _).add_mem (ha e) (hb e)
  neg_mem' := fun ha e => (u.F _).neg_mem (ha e)
  mul_mem' := by
    intro P Q hP hQ e
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine (u.F _).sum_mem fun i _ => (u.F _).sum_mem fun j _ => ?_
    dsimp only
    split
    · subst e
      exact u.mono (cost_add i j) (u.mul (hP i) (hQ j))
    · exact (u.F _).zero_mem

theorem bounded {P : Phases R} (h : Bounded P 0) : P ∈ u.phases := by
  intro e
  by_cases he : e ∈ P.coeff.support
  · exact u.mono (h e he) (u.full _)
  · rw [Finsupp.notMem_support_iff.mp he]
    exact (u.F _).zero_mem

theorem scaled {P : Phases R} {a : R} (ha : a ∈ u.F 1) (h : Bounded P 1) :
    const a * P ∈ u.phases := by
  intro e
  have he : (const a * P).coeff e = a * P.coeff e := by
    clear h
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add P Q hP hQ => simp [mul_add,hP,hQ]
    | single i b =>
      rw [const, AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split <;> simp
  rw [he]
  by_cases hex : e ∈ P.coeff.support
  · exact u.mono (h e hex) (Ideal.mul_mem_right _ _ ha)
  · rw [Finsupp.notMem_support_iff.mp hex, mul_zero]
    exact (u.F _).zero_mem

end Filtration
end Turns.Reversal.ProjectionMoments.Pole
