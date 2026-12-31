import Turns.ReversalStraightTaylorBlock

/-! # The three channel moments of one embedded monomial -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset PowerSeries ProjectionMoments

private theorem channel_block (K : Type*) [CommRing K] (m r : ℕ) (u : Index) :
    coeff r (∏ i : Fin 3, Pole.channel K m i ((u (vi i) : ℤ) - u (zi i))) =
      ∑ t ∈ block r, ∏ i, (Pole.weight m i ((u (vi i) : ℤ) - u (zi i)) (t i) : K) := by
  rw [coeff_prod]
  refine sum_equiv Finsupp.equivFunOnFinite (fun t => ?_) (fun t _ => ?_)
  · rw [mem_finsuppAntidiag, mem_block, and_iff_left (subset_univ _)]
    rfl
  · simp only [Pole.channel_coeff]
    rfl

theorem test_single (K : Type*) [CommRing K] (m r j b : ℕ) (u : Index) (a : K) :
    coeff j (Pole.test K⟦X⟧ m r
      (AddMonoidAlgebra.single (phaseIndex u) (C (X^b * C a)))) =
      if j = b then ∑ t ∈ block r,
        (∏ i, (Pole.weight m i ((u (vi i) : ℤ) - u (zi i)) (t i) : K)) * a
      else 0 := by
  let w := Pole.channel K⟦X⟧ m
  change coeff j (coeff r (Pole.T (w 0) (w 1) (w 2)
    (AddMonoidAlgebra.single (phaseIndex u) (C (X^b * C a))))) = _
  have hw : w 0 (phaseIndex u).1 * w 1 (phaseIndex u).2.1 * w 2 (phaseIndex u).2.2 =
      ∏ i : Fin 3, Pole.channel K⟦X⟧ m i ((u (vi i) : ℤ) - u (zi i)) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [Pole.T_single, mul_assoc (C _), mul_assoc (C _), hw, coeff_C_mul, channel_block,
    mul_sum, map_sum]
  simp only [← map_intCast (C : K →+* K⟦X⟧), ← map_prod, coeff_mul_C, coeff_X_pow]
  by_cases h : j = b <;> simp [h, mul_comm]

theorem test_param (K : Type*) [CommRing K] (m r j b : ℕ) (u : Index) (a : K)
    (d : Taylor.Mon) :
    (coeff j (Pole.test (Taylor.Vars K)⟦X⟧ m r
      (AddMonoidAlgebra.single (phaseIndex u)
        (C (X^b * C (MvPolynomial.monomial (paramIndex u) a)))))).coeff d =
      if j = b ∧ paramIndex u = d then ∑ t ∈ block r,
        (∏ i, (Pole.weight m i ((u (vi i) : ℤ) - u (zi i)) (t i) : K)) * a
      else 0 := by
  rw [test_single]
  by_cases h : j = b
  · rw [ite_eq_left h, MvPolynomial.coeff_sum]
    simp only [← map_intCast (MvPolynomial.C : K →+* Taylor.Vars K), ← map_prod,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases hd : paramIndex u = d <;> simp [h, hd]
  · simp [h]

end Turns.Reversal.Straight.Infinity.Jet
