import Turns.ReversalPolesFluxOrder

/-! # Cancelling a factor congruent to one in the weighted Laurent filtration -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset
variable {A : Type*} [CommRing A] {f g : Graded A} {n : ℤ}

/-- At each outer degree, the lowest Laurent term of `f` survives multiplication by
`g` below the cutoff, once all smaller outer degrees satisfy the bound. -/
theorem At.cancel_right (h : At n (f*g)) (hg : Close 1 g 1) : At n f := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    by_contra hi
    have ho := HahnSeries.order_le_of_coeff_ne_zero hi
    let r := (PowerSeries.coeff j f).order
    have hr : r + 4*j < n := by omega
    have hz : (PowerSeries.coeff j (f*(g-1))).coeff r = 0 := by
      rw [PowerSeries.coeff_mul,HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a,b⟩ hab
      simp only [HasAntidiagonal.mem_antidiagonal] at hab
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨u,v⟩ huv
      simp only [Finset.mem_antidiagonal] at huv
      change (PowerSeries.coeff a f).coeff u * (PowerSeries.coeff b (g-1)).coeff v = 0
      by_cases hv : v + 4*(b:ℤ) < 1
      · rw [hg b v hv,mul_zero]
      by_cases ha : a < j
      · rw [ih a ha u (by omega),zero_mul]
      have haj : a = j := by omega
      rw [haj,HahnSeries.coeff_eq_zero_of_lt_order (show u < r by omega),zero_mul]
    rw [mul_sub,mul_one,map_sub,HahnSeries.coeff_sub,h j r hr,zero_sub,neg_eq_zero] at hz
    exact HahnSeries.ne_zero_of_coeff_ne_zero hi (HahnSeries.coeff_order_eq_zero.mp hz)

theorem Close.cancel_right (h : Close 1 (f*g) 1) (hg : Close 1 g 1) : Close 1 f 1 := by
  refine At.cancel_right (g := g) ?_ hg
  rw [sub_mul,one_mul,← sub_sub_sub_cancel_right (f*g) g 1]
  exact At.sub h hg

end Turns.Reversal.Straight.Flux
