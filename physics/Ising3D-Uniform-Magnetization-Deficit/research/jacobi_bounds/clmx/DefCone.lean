import DefDefs

/-! Positivity tested against all weights with nonnegative generator moments. -/
noncomputable section
namespace Ising3D.Per

def Good {Ω I : Type} [Fintype Ω] (g : I → Ω → ℝ) (F : Ω → ℝ) : Prop :=
  ∀ p : Ω → ℝ, (∀ l : List I, 0 ≤ ∑ σ, p σ * (l.map (fun i => g i σ)).prod) →
    0 ≤ ∑ σ, p σ * F σ

namespace Good
variable {Ω I : Type} [Fintype Ω] {g : I → Ω → ℝ} {F G : Ω → ℝ}

theorem gen (g : I → Ω → ℝ) (i : I) : Good g (fun σ => g i σ) := by
  intro p hp
  simpa using hp [i]

theorem one (g : I → Ω → ℝ) : Good g (fun _ => 1) := by
  intro p hp
  simpa using hp []

theorem const (g : I → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) : Good g (fun _ => c) := by
  intro p hp
  rw [← Finset.sum_mul]
  exact mul_nonneg (by simpa using hp []) hc

theorem add (hF : Good g F) (hG : Good g G) : Good g (fun σ => F σ + G σ) := by
  intro p hp
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (hF p hp) (hG p hp)

theorem mul (hF : Good g F) (hG : Good g G) : Good g (fun σ => F σ * G σ) := by
  intro p hp
  simp only [← mul_assoc]
  apply hG (fun σ => p σ * F σ)
  intro l
  simp only [mul_right_comm (p _) (F _)]
  apply hF (fun σ => p σ * (l.map (fun i => g i σ)).prod)
  intro m
  simpa only [List.map_append, List.prod_append, mul_assoc] using hp (l ++ m)

theorem pow (hF : Good g F) (n : ℕ) : Good g (fun σ => F σ ^ n) := by
  induction n with
  | zero => simpa using one g
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem sum_finset {J : Type} {F : J → Ω → ℝ} (s : Finset J)
    (hF : ∀ j ∈ s, Good g (F j)) : Good g (fun σ => ∑ j ∈ s, F j σ) := by
  intro p hp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun j hj => hF j hj p hp

theorem sum {J : Type} [Fintype J] {F : J → Ω → ℝ}
    (hF : ∀ j, Good g (F j)) : Good g (fun σ => ∑ j, F j σ) :=
  sum_finset Finset.univ fun j _ => hF j

theorem exp (hF : Good g F) : Good g (fun σ => Real.exp (F σ)) := by
  intro p hp
  have hs : HasSum (fun n : ℕ => ∑ σ, p σ * (F σ ^ n / n.factorial))
      (∑ σ, p σ * Real.exp (F σ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact hasSum_sum (f := fun σ (n : ℕ) => p σ * (F σ ^ n / n.factorial))
      fun σ _ => (NormedSpace.expSeries_div_hasSum_exp (F σ)).mul_left (p σ)
  apply hs.nonneg
  intro n
  simp only [div_eq_mul_inv]
  exact ((hF.pow n).mul (const g (by positivity))) p hp

theorem nonneg (hF : Good g F)
    (hm : ∀ l : List I, 0 ≤ ∑ σ, (l.map (fun i => g i σ)).prod) : 0 ≤ ∑ σ, F σ := by
  simpa using hF (fun _ => 1) (by simpa using hm)

end Good
end Ising3D.Per
