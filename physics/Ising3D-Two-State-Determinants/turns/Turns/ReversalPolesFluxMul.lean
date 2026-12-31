import Turns.ReversalPolesFlux

/-!
# Products in the weighted Laurent filtration

After fixing the outer degree the inner coefficient is a finite sum over
the support antidiagonal. Each summand splits the total weight exactly.
No common lower bound on Laurent support across outer degrees is used.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset
variable {A : Type*} [CommRing A]

theorem At.mul {n m : ℤ} {f g : Graded A} (hf : At n f) (hg : At m g) :
    At (n+m) (f*g) := by
  intro j i hij
  rw [PowerSeries.coeff_mul,HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨a,b⟩ hab
  simp only [HasAntidiagonal.mem_antidiagonal] at hab
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨u,v⟩ huv
  simp only [Finset.mem_antidiagonal] at huv
  change (PowerSeries.coeff a f).coeff u * (PowerSeries.coeff b g).coeff v = 0
  by_cases h : u + 4*(a:ℤ) < n
  · rw [hf a u h,zero_mul]
  rw [hg b v (by omega),mul_zero]

theorem At.left_scalar (a : ℚ) [Algebra ℚ A] :
    At 0 (algebraMap ℚ (Graded A) a) := by
  intro j i hij
  rw [PowerSeries.algebraMap_apply,PowerSeries.coeff_C]
  split
  · have h : algebraMap ℚ (LaurentSeries A) =
        HahnSeries.C.comp (algebraMap ℚ A) := Subsingleton.elim _ _
    rw [h, RingHom.comp_apply, HahnSeries.C_apply]
    exact HahnSeries.coeff_single_of_ne (by omega)
  · exact HahnSeries.coeff_zero

end Turns.Reversal.Straight.Flux
