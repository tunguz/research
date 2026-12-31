import Turns.Lift
import Turns.Specialization

/-!
# Smooth interpolation in characteristic zero

Specialization of a p-adic lift keeps the Jacobian minor nonzero. Appending
the equations fixing the remaining coordinates to their integer representatives
also keeps them unchanged during specialization.
-/

namespace Turns.Lift

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
variable {σ ι : Type*} [Finite σ] [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [Fact p.Prime]

/-- A smooth modular solution gives a smooth point over any algebraically closed
field of characteristic zero, in particular the algebraic closure of `ℚ`. -/
theorem exists_specialization (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (hF : ∀ i, aeval z (F i) = 0) (hJ : aeval z (minor F e) ≠ 0) :
    ∃ x : σ → K, (∀ s, s ∉ Set.range e → x s = ((z s).val : K)) ∧
      (∀ i, aeval x (F i) = 0) ∧ aeval x (minor F e) ≠ 0 := by
  obtain ⟨x, _, hfixed, hroot, hunit⟩ := exists_lift F e z hF hJ
  let G : ι ⊕ {s // s ∉ Set.range e} → MvPolynomial σ ℤ :=
    Sum.elim F fun s => X s.val - ((z s.val).val : MvPolynomial σ ℤ)
  have hG : ∀ i, aeval x (G i) = 0 := by
    rintro (i | s)
    · exact hroot i
    · simp only [G, Sum.elim_inr, map_sub, aeval_X, map_natCast, hfixed s.val s.property, sub_self]
  obtain ⟨y, hy, hdet⟩ :=
    Specialization.exists_of_int_nonzero K G (minor F e) x hG hunit.ne_zero
  refine ⟨y, fun s hs => ?_, fun i => hy (.inl i), hdet⟩
  simpa only [G, Sum.elim_inr, map_sub, aeval_X, map_natCast, sub_eq_zero] using hy (.inr ⟨s, hs⟩)

/-- Matrix form of smooth specialization, for comparison with a finite-field
calculation of the selected Jacobian. -/
theorem exists_specialization_of_det (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (hF : ∀ i, aeval z (F i) = 0)
    (hJ : (Matrix.of fun i j => aeval z (pderiv (e j) (F i))).det ≠ 0) :
    ∃ x : σ → K, (∀ s, s ∉ Set.range e → x s = ((z s).val : K)) ∧
      (∀ i, aeval x (F i) = 0) ∧
      (Matrix.of fun i j => aeval x (pderiv (e j) (F i))).det ≠ 0 := by
  simp_rw [← aeval_minor] at hJ ⊢
  exact exists_specialization K F e z hF hJ

/-- Every integral target in the same residue class as the value of the map
has a smooth preimage with the prescribed frozen coordinates. -/
theorem interpolate (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (target : ι → ℤ) (hF : ∀ i, aeval z (F i) = (target i : ZMod p))
    (hJ : (Matrix.of fun i j => aeval z (pderiv (e j) (F i))).det ≠ 0) :
    ∃ x : σ → K, (∀ s, s ∉ Set.range e → x s = ((z s).val : K)) ∧
      (∀ i, aeval x (F i) = (target i : K)) ∧
      (Matrix.of fun i j => aeval x (pderiv (e j) (F i))).det ≠ 0 := by
  let G := fun i => F i - C (target i)
  have hG : ∀ i, aeval z (G i) = 0 := by
    intro i
    rw [show G i = _ from rfl, map_sub, aeval_C, hF]
    exact sub_self _
  have hD (i j : ι) : pderiv (e j) (G i) = pderiv (e j) (F i) := by
    simp only [G, map_sub, pderiv_C, sub_zero]
  obtain ⟨x, hfixed, hroot, hdet⟩ :=
    exists_specialization_of_det K G e z hG (by simp_rw [hD]; exact hJ)
  refine ⟨x, hfixed, ?_, by simp_rw [hD] at hdet; exact hdet⟩
  intro i
  simpa only [G, map_sub, aeval_C, sub_eq_zero, algebraMap_int_eq,
    Int.coe_castRingHom] using hroot i

end Turns.Lift
