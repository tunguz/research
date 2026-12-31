import Ising.Shared.Foundations.Prelude

/-!
# Removing the constant mode

A translation-invariant two-point function on a finite group gives an
exact correction to the second moment of any list of spins centered
by their *spatial* average. The list may contain repetitions.
-/

namespace Magnetization

open Finset

noncomputable section

variable {Ω V ι : Type} [Fintype Ω] [Fintype V] [Nonempty V] [AddCommGroup V]

/-- A weighted expectation, used with normalized Gibbs weights. -/
def weighted (w f : Ω → ℝ) : ℝ := ∑ z, f z * w z

private theorem weighted_sum (w : Ω → ℝ) (s : Finset ι) (f : ι → Ω → ℝ) :
    weighted w (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, weighted w (f i) := by
  simp only [weighted, sum_mul]
  rw [sum_comm]

/-- The constant component of the spin field in a single configuration. -/
def spatial (σ : Ω → V → ℝ) (z : Ω) : ℝ :=
  (∑ x, σ z x) / Fintype.card V

private theorem centered_pair (w : Ω → ℝ) (σ : Ω → V → ℝ) (m : ℝ) (Γ : V → ℝ)
    (hp : ∀ x y, weighted w (fun z => σ z x * σ z y) = Γ (x - y) + m ^ 2)
    (x y : V) :
    weighted w (fun z => (σ z x - spatial σ z) * (σ z y - spatial σ z)) =
      Γ (x - y) - (∑ d, Γ d) / Fintype.card V := by
  have hv : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have cross (u : V) : weighted w (fun z => spatial σ z * σ z u) =
      (∑ d, Γ d) / Fintype.card V + m ^ 2 := by
    have hh : weighted w (fun z => spatial σ z * σ z u) =
        (∑ v, weighted w (fun z => σ z v * σ z u)) / Fintype.card V := by
      rw [← weighted_sum w univ (fun v z => σ z v * σ z u)]
      rw [weighted, weighted, sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul, spatial]
      ring
    rw [hh]
    simp_rw [hp]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hv]
    exact congrArg (fun a => a / Fintype.card V + m ^ 2) (Equiv.sum_comp (Equiv.subRight u) Γ)
  have sq : weighted w (fun z => spatial σ z * spatial σ z) =
      (∑ d, Γ d) / Fintype.card V + m ^ 2 := by
    have hs : weighted w (fun z => spatial σ z * spatial σ z) =
        (∑ v, weighted w (fun z => spatial σ z * σ z v)) / Fintype.card V := by
      rw [← weighted_sum w univ (fun v z => spatial σ z * σ z v)]
      rw [weighted, weighted, sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, spatial]
      ring
    rw [hs]
    simp_rw [cross]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hv]
  calc
    _ = weighted w (fun z => σ z x * σ z y) - weighted w (fun z => spatial σ z * σ z x) -
        weighted w (fun z => spatial σ z * σ z y) + weighted w (fun z => spatial σ z * spatial σ z) := by
      unfold weighted
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by rw [hp, cross, cross, sq]; ring

/-- The constant mode contributes the susceptibility divided by volume,
times the squared mass of the test function. -/
theorem centered_second_moment (w : Ω → ℝ) (σ : Ω → V → ℝ) (m : ℝ) (Γ : V → ℝ)
    (hp : ∀ x y, weighted w (fun z => σ z x * σ z y) = Γ (x - y) + m ^ 2)
    (s : Finset ι) (p : ι → V) :
    (∑ i ∈ s, ∑ j ∈ s, Γ (p i - p j)) =
      weighted w (fun z => (∑ i ∈ s, (σ z (p i) - spatial σ z)) ^ 2) +
        (s.card : ℝ)^2 * ((∑ d, Γ d) / Fintype.card V) := by
  have he (z : Ω) :
      (∑ i ∈ s, (σ z (p i) - spatial σ z)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (σ z (p i) - spatial σ z) * (σ z (p j) - spatial σ z) := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [weighted_sum w s (fun i z => ∑ j ∈ s,
    (σ z (p i) - spatial σ z) * (σ z (p j) - spatial σ z))]
  simp_rw [fun i => weighted_sum w s (fun j z =>
    (σ z (p i) - spatial σ z) * (σ z (p j) - spatial σ z))]
  simp_rw [centered_pair w σ m Γ hp, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

end
end Magnetization
