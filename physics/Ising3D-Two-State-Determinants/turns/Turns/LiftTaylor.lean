import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-! # First-order expansion for the selected columns of a polynomial system -/

namespace Turns.Lift

open MvPolynomial

/-- Moving the selected coordinates by multiples of `a` changes the polynomial
by `a` times its directional derivative, up to a multiple of `a²`. This identity
works over arbitrary commutative rings, with no division by factorials. -/
theorem taylor {σ ι R : Type*} [Fintype ι] [DecidableEq σ] [CommRing R]
    (e : ι → σ) (x : σ → R) (v : ι → R) (a : R) (f : MvPolynomial σ ℤ) :
    ∃ b : R, aeval (fun s => x s + a * (∑ j, if s = e j then v j else 0)) f =
      aeval x f + a * (∑ j, aeval x (pderiv (e j) f) * v j) + a ^ 2 * b := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨b, hb⟩ := hf
    obtain ⟨c, hc⟩ := hg
    refine ⟨b + c, ?_⟩
    simp only [map_add, hb, hc, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f s hf =>
    obtain ⟨b, hb⟩ := hf
    have hprod :
        (∑ j, aeval x (pderiv (e j) (f * X s)) * v j) =
          (∑ j, aeval x (pderiv (e j) f) * v j) * x s +
          aeval x f * (∑ j, if s = e j then v j else 0) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : s = e j <;> simp [h] <;> ring
    refine ⟨b * x s + ((∑ j, aeval x (pderiv (e j) f) * v j) + a * b) *
      (∑ j, if s = e j then v j else 0), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, hb, hprod]
    ring

end Turns.Lift
