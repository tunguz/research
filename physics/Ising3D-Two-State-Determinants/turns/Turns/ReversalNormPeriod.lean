import Turns.ReversalNormBase

/-!
# Rational powers at unit scale

Cancellation of common powers of three is performed on full power
series, before taking any truncation. Once the denominator is prime to
three, its inverse modulo 27 suffices through degree 72.
-/

namespace Turns.ReversalNorm
open PowerSeries
noncomputable section
variable {F : Type*} [Field F] {A B D : PowerSeries F}

def Same (A B : PowerSeries F) : Prop := 73 ≤ (A - B).order

theorem Same.coeffs (h : Same A B) (n : ℕ) (hn : n ≤ 72) : coeff n A = coeff n B := by
  rw [← sub_eq_zero, ← map_sub]
  exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast (show n < 73 by omega)) h)

theorem Same.refl (A : PowerSeries F) : Same A A := by simp [Same]

theorem Same.symm (h : Same A B) : Same B A := by
  unfold Same
  rw [← neg_sub, order_neg]
  exact h

theorem Same.trans (h : Same A B) (g : Same B D) : Same A D := by
  unfold Same
  rw [← sub_add_sub_cancel A B D]
  exact le_trans (le_min h g) (min_order_le_order_add _ _)

theorem Same.mul_left (h : Same A B) (C : PowerSeries F) : Same (C * A) (C * B) := by
  unfold Same
  rw [← mul_sub, order_mul]
  exact le_trans h le_add_self

theorem Same.mul_right (h : Same A B) (C : PowerSeries F) : Same (A * C) (B * C) := by
  rw [mul_comm A, mul_comm B]
  exact h.mul_left C

theorem Same.pow (h : Same A B) (n : ℕ) : Same (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ih.mul_right _).trans (h.mul_left _)

theorem Same.of_period (h : Same (A ^ 27) 1) (n : ℕ) : Same (A ^ n) (A ^ (n % 27)) := by
  have g := (h.pow (n / 27)).mul_left (A ^ (n % 27))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at g

variable [CharP F 3]

omit [CharP F 3] in
private theorem order_seven (h : (7 : ℕ∞) ≤ (A - 1).order) (n : ℕ) :
    7 ≤ (A ^ n - 1).order := by
  rw [← geom_sum_mul, order_mul]
  exact le_trans h le_add_self

theorem period (h : (6 : ℕ∞) ≤ (A - 1).order) : Same (A ^ 27) 1 := by
  let : CharP F⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  have e := sub_pow_char_pow (p := 3) A 1 3
  rw [one_pow, show 3^3 = (27 : ℕ) by decide] at e
  unfold Same
  rw [← e, order_pow, nsmul_eq_mul]
  exact le_trans (show (73 : ℕ∞) ≤ (↑(27 : ℕ) : ℕ∞) * 6 by decide) (mul_le_mul_right h _)

private theorem inv27 (b : ℕ) (hb : ¬ 3 ∣ b) : ∃ c : ℕ, (b*c)%27 = 1 := by
  have h : ∀ j : Fin 27, ¬ 3 ∣ j.val → ∃ c : Fin 27, (j.val*c.val)%27 = 1 := by
    decide +kernel
  obtain ⟨c,hc⟩ := h ⟨b%27,by omega⟩ (by dsimp; omega)
  exact ⟨c.val, by rw [← Nat.mod_mul_mod]; exact hc⟩

omit [CharP F 3] in
private theorem reduce_period (h : Same (A ^ 27) 1) (k : ℕ) :
    Same (A ^ (3 * k)) (A ^ (3 * (k % 9))) := by
  have g := h.of_period (3*k)
  rwa [show (3*k)%27 = 3*(k%9) by omega] at g

/-- The numerator is divisible by three because the pressure has first
nontrivial degree six, whereas the norm has no coefficients in degrees
one through six. The statement works for either sign and permits denominators
with arbitrary powers of three in the original equality. -/
theorem reduction (hA : constantCoeff A = 1) (h₆ : (A-1).order = 6)
    (hB : (7 : ℕ∞) ≤ (B-1).order) {a b : ℕ} (hb : b ≠ 0)
    (he : A ^ a = B ^ b ∨ A ^ a * B ^ b = 1) :
    ∃ j : Fin 9, Same B (A ^ (3 * j.val)) := by
  let : CharP F⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    have ha : 3 ∣ a := by
      by_contra ha
      have e : (A ^ a - 1).order = (B ^ b - 1).order := by
        rcases he with he | he
        · rw [he]
        · exact Euler.order_sub_one_of_mul_eq_one he
      rw [Euler.order_pow_sub_one_of_not_dvd 3 hA ha, h₆] at e
      exact (by decide : ¬(7 : ℕ∞) ≤ 6) (e.symm ▸ order_seven hB b)
    obtain ⟨k,rfl⟩ := ha
    by_cases hd : 3 ∣ b
    · obtain ⟨d,rfl⟩ := hd
      rw [mul_comm 3 k, mul_comm 3 d, pow_mul, pow_mul] at he
      apply ih d (by omega) (by omega) (a := k)
      rcases he with he | he
      · exact Or.inl (frobenius_inj F⟦X⟧ 3 he)
      · rw [← mul_pow] at he
        apply Or.inr
        apply frobenius_inj F⟦X⟧ 3
        rw [map_one]
        exact he
    obtain ⟨c,hc⟩ := inv27 b hd
    have hpow := period (A := A) h₆.ge
    have hbc := (period (A := B) (le_trans (by decide) hB)).of_period (b*c)
    rw [hc, pow_one, pow_mul] at hbc
    rcases he with he | he
    · refine ⟨⟨k*c%9,by omega⟩, hbc.symm.trans ?_⟩
      rw [← he, ← pow_mul, mul_assoc]
      exact reduce_period hpow _
    · have e := congrArg (fun z => z ^ c) he
      simp only [mul_pow, one_pow, ← pow_mul, mul_assoc] at e
      let m := k*c
      let j := 9 - m%9
      refine ⟨⟨j%9,by omega⟩, hbc.symm.trans ?_⟩
      rw [← pow_mul]
      refine Same.trans ?_ (reduce_period hpow j)
      have e₁ := reduce_period hpow m
      have e₂ : Same (A ^ (3*m) * A ^ (3*j)) 1 := by
        apply (e₁.mul_right _).trans
        rw [← pow_add, show 3*(m%9)+3*j=27 by dsimp [j]; omega]
        exact hpow
      have e₃ := (e₂.mul_left (B ^ (b*c))).symm
      rw [mul_one, ← mul_assoc, mul_comm (B ^ _), show A ^ (3*m) * B ^ (b*c) = 1 from e,
          one_mul] at e₃
      exact e₃

end
end Turns.ReversalNorm
