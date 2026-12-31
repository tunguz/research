import Ising.Shared.Foundations.Prelude

/-!
# The spin-variance test in Appendix A

The argument is finite. The input consists of the two identities for
the ghost component, the laws of the spins on the marked set, and spin reversal.
Cauchy–Schwarz first bounds the missed-connection probability by the
Hellinger affinity of the two spin laws, then bounds the affinity times
the magnetization by the standard deviation of the test observable.
-/

namespace Magnetization

/-- Data for a fixed marked set and spin observable. `S` indexes only the
ghost components disjoint from the marked set. On that restriction `q`
is a probability distribution, whereas `p` need not sum to one.
`law s` is the spin law with component `s` deleted. -/
structure TwoCopy (D m V : ℝ) where
  U : Type
  S : Type
  [finiteU : Fintype U]
  [finiteS : Fintype S]
  p : S → ℝ
  q : S → ℝ
  law : S → U → ℝ
  plus : U → ℝ
  minus : U → ℝ
  X : U → ℝ
  p_nn : ∀ s, 0 ≤ p s
  q_nn : ∀ s, 0 ≤ q s
  plus_nn : ∀ u, 0 ≤ plus u
  minus_nn : ∀ u, 0 ≤ minus u
  q_mass : ∑ s, q s = 1
  law_mass : ∀ s, ∑ u, law s u = 1
  plus_mass : ∑ u, plus u = 1
  missed : D = ∑ s, Real.sqrt (p s * q s)
  two : ∀ u, plus u * minus u = ∑ s, p s * (law s u) ^ 2
  flip : U ≃ U
  flip_law : ∀ u, plus (flip u) = minus u
  flip_X : ∀ u, X (flip u) = -X u
  variance : ∑ u, (m - X u) ^ 2 * plus u = V

namespace TwoCopy

attribute [local instance] finiteU finiteS

variable {D m V : ℝ} (t : TwoCopy D m V)

/-- Sum over ghost components before summing over spin configurations. -/
theorem affinity : D ≤ ∑ u, Real.sqrt (t.plus u * t.minus u) := by
  calc
    D = ∑ s, ∑ u, (Real.sqrt (t.p s) * t.law s u) * Real.sqrt (t.q s) := by
      refine t.missed.trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, t.law_mass s, mul_one, Real.sqrt_mul (t.p_nn s)]
    _ = ∑ u, ∑ s, (Real.sqrt (t.p s) * t.law s u) * Real.sqrt (t.q s) :=
      Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u _ => ?_
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun s => Real.sqrt (t.p s) * t.law s u) (fun s => Real.sqrt (t.q s))
      simp only [mul_pow, Real.sq_sqrt (t.p_nn _), Real.sq_sqrt (t.q_nn _),
        t.q_mass, Real.sqrt_one, mul_one, ← t.two u] at h
      exact h

/-- A signed decomposition of `2m` gives the variance test without requiring
a pointwise bound on the observable. -/
theorem bound (t : TwoCopy D m V) (hm : 0 ≤ m) : m * D ≤ Real.sqrt V := by
  have minus_mass : ∑ u, t.minus u = 1 := by
    simp_rw [← t.flip_law]
    rw [Equiv.sum_comp t.flip, t.plus_mass]
  have minus_var : ∑ u, (m + t.X u) ^ 2 * t.minus u = V := by
    have h := t.variance
    rw [← Equiv.sum_comp t.flip (fun u => (m - t.X u) ^ 2 * t.plus u)] at h
    simpa only [t.flip_X, sub_neg_eq_add, t.flip_law] using h
  have hp := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun u => (m - t.X u) * Real.sqrt (t.plus u)) (fun u => Real.sqrt (t.minus u))
  simp only [mul_pow, Real.sq_sqrt (t.plus_nn _), Real.sq_sqrt (t.minus_nn _),
    t.variance, minus_mass, Real.sqrt_one, mul_one] at hp
  have hn := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun u => Real.sqrt (t.plus u)) (fun u => (m + t.X u) * Real.sqrt (t.minus u))
  simp only [mul_pow, Real.sq_sqrt (t.plus_nn _), Real.sq_sqrt (t.minus_nn _),
    minus_var, t.plus_mass, Real.sqrt_one, one_mul] at hn
  have h : 2 * m * (∑ u, Real.sqrt (t.plus u * t.minus u)) ≤ Real.sqrt V + Real.sqrt V := by
    refine le_trans ?_ (add_le_add hp hn)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply le_of_eq
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Real.sqrt_mul (t.plus_nn u)]
    ring
  exact (mul_le_mul_of_nonneg_left t.affinity hm).trans (by linarith only [h])

end TwoCopy
end Magnetization
