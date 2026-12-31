import Turns.ReversalStraightTensorNorm
import Turns.ReversalStraightLimitInverse

/-! # The inactive part of the top face at all bond orders -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

private theorem all_three {p : Fin 3 → Prop} :
    (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨h0,h1,h2⟩ j
    fin_cases j <;> assumption

theorem waves_ct (r : A) (w : Fin 3 → ℕ) (n : ℕ) :
    origin n (∏ j : Fin 3, (wave r j) ^ w j) =
      if n = ∑ j, w j ∧ (∀ j, Even (w j)) then
        r ^ n * ∏ j, (Nat.choose (w j) (w j / 2) : A) else 0 := by
  have he : (∏ j : Fin 3, (wave r j) ^ w j) =
      C (∏ j : Fin 3, (phase r j) ^ w j) * X^(∑ j, w j) := by
    simp only [wave,phase,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      map_prod,map_pow]
  rw [he,origin_def,coeff_C_mul,coeff_X_pow]
  by_cases hn : ∑ j, w j = n
  · subst n
    simp only [ite_true,true_and]
    rw [mul_one,Fin.prod_univ_three,Fin.prod_univ_three,Fin.sum_univ_three]
    rw [mul_assoc, split_origin (i := 0) (fun j h => (phase_support r 0 j h).pow _)
      (((phase_support r 1 0 (by decide)).pow _).mul
       ((phase_support r 2 0 (by decide)).pow _)),
      split_origin (i := 1) (fun j h => (phase_support r 1 j h).pow _)
        ((phase_support r 2 1 (by decide)).pow _)]
    simp only [phase_zero,all_three, even_iff_two_dvd]
    split_ifs <;> first | ring1 | tauto
  · simp [Ne.symm hn]

theorem wave_ct (r : A) (a n : ℕ) :
    origin n ((wave r 0)^a) =
      if n = a ∧ Even a then r^n * (a.choose (a/2) : A) else 0 := by
  simpa [Fin.prod_univ_three,Fin.sum_univ_three,all_three] using waves_ct r ![a,0,0] n

theorem wave_pair_ct (r : A) (a b n : ℕ) :
    origin n ((wave r 0)^a * (wave r 1)^b) =
      if n = a+b ∧ Even a ∧ Even b then
        r^n * ((a.choose (a/2) : A) * (b.choose (b/2) : A)) else 0 := by
  simpa [Fin.prod_univ_three,Fin.sum_univ_three,all_three] using waves_ct r ![a,b,0] n

end Turns.Reversal.Straight.Boundary
