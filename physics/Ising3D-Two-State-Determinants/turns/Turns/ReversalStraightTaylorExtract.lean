import Turns.ReversalPolesMixedRows

/-! # Extract a marked amplitude, free remainder and radial coefficient -/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries ReversalMixed

theorem extract {R : Type*} [CommRing R] (f : MvPolynomial (Fin 3) R) (a b c : ℕ) :
    coeff c (coeff b (coeff a (coeff (a+b+c)
      (MvPolynomial.eval₂Hom (C.comp (C.comp (C.comp C)))
        ![X*C X, X*C (C (C X)), X*C (C X)] f)))) =
      f.coeff (Raw.equiv (a,c,b)) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,hp,hq]
    rfl
  | monomial d r =>
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_three,
      MvPolynomial.coeff_monomial]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,RingHom.comp_apply]
    have h :
        C (C (C (C r))) * ((X * C X) ^ d 0 * (X * C (C (C X))) ^ d 1 * (X * C (C X)) ^ d 2) =
        X^(d 0 + d 2 + d 1) * C (X^d 0 * C (X^d 2 * C (X^d 1 * C r))) := by
      simp only [map_mul,map_pow,pow_add]
      ring
    erw [h]
    have hd : d = Raw.equiv (a,c,b) ↔ d 0 = a ∧ d 2 = b ∧ d 1 = c := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨ha,hb,hc⟩
        ext i; fin_cases i
        · exact ha
        · exact hc
        · exact hb
    simp only [hd]
    rw [coeff_mul_C,coeff_X_pow]
    split
    · rw [one_mul,coeff_mul_C,coeff_X_pow]
      split
      · rw [one_mul,coeff_mul_C,coeff_X_pow]
        split
        · rw [one_mul,coeff_mul_C,coeff_X_pow]
          split_ifs <;> first | omega | exact one_mul _
        · rw [zero_mul,map_zero,ite_eq_right (by omega)]
      · rw [zero_mul,map_zero,map_zero,ite_eq_right (by omega)]
    · rw [zero_mul,map_zero,map_zero,map_zero,ite_eq_right (by omega)]

end Turns.Reversal.Straight.Taylor
