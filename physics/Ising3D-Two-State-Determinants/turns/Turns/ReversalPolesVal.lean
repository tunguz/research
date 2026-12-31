import Turns.PressureResidues
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Linarith

/-!
# The ternary valuation split for the uniform reversal problem

Work in a characteristic-zero ultrametric field with `‖3‖ < 1`.
Only rationality of the multiplier is needed for the gap above norm one.
The ambient field can have arbitrarily dense value group.

At a genuine pole the dangerous divided trace is treated in two ways.
For an integral multiplier, reduce its rational value modulo nine before
division by three. For a nonintegral one, the fourth trace forces
`‖s‖⁴ ≤ ‖3‖`, making even the cubic contribution strictly small.
-/

namespace Turns.Reversal
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [CharZero K] in
private theorem int_multiple (n m : ℤ) (h : m ∣ n) : ‖(n : K)‖ ≤ ‖(m : K)‖ := by
  obtain ⟨z, rfl⟩ := h
  rw [Int.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)

omit [CharZero K] in
private theorem int_unit (h₃ : ‖(3 : K)‖ < 1) (n : ℤ) (h : ¬ 3 ∣ n) :
    ‖(n : K)‖ = 1 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ 3 ∣ n - a := by
    by_cases hm : 3 ∣ n - 1
    · exact ⟨1,Or.inl rfl,hm⟩
    exact ⟨-1, Or.inr rfl, by omega⟩
  have hu : ‖(a : K)‖ = 1 := by rcases ha with rfl | rfl <;> simp
  have hl : ‖((n-a : ℤ) : K)‖ < ‖(a : K)‖ := by
    apply (int_multiple _ _ hd).trans_lt
    simpa [hu] using h₃
  calc
    ‖(n : K)‖ = ‖((n-a : ℤ) : K) + (a : K)‖ := by simp
    _ = ‖(a : K)‖ := by rw [norm_add_eq_max_of_norm_ne_norm hl.ne, max_eq_right hl.le]
    _ = 1 := hu

private theorem den_aux (Q : ℚ) (hd : 3 ∣ Q.den) : ¬ (3 : ℤ) ∣ Q.num := by
  intro hn
  have hh : 3 ∣ Q.num.natAbs := Int.natCast_dvd.mp hn
  have h := Nat.dvd_gcd hh hd
  rw [show Q.num.natAbs.gcd Q.den = 1 from Q.reduced] at h
  exact (by decide : ¬ 3 ∣ 1) h

private theorem den_bounds (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (hd : 3 ∣ Q.den) :
    1 ≤ ‖(Q : K)‖ * ‖(3 : K)‖ := by
  have hu := int_unit h₃ _ (den_aux Q hd)
  have hdn : 0 < ‖(Q.den : K)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Q.den_nz)
  have hb : ‖(Q.den : K)‖ ≤ ‖(3 : K)‖ := by
    simpa using int_multiple (K := K) _ _ (Int.natCast_dvd_natCast.mpr hd)
  rw [Rat.cast_def, norm_div, hu, div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ hdn).mpr (by simpa using hb)

theorem rat_den_unit (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (hi : ‖(Q : K)‖ ≤ 1) :
    ¬ 3 ∣ Q.den := by
  intro h
  have hle := mul_le_of_le_one_left (norm_nonneg (3 : K)) hi
  exact (not_lt_of_ge (den_bounds h₃ Q h)) (hle.trans_lt h₃)

theorem rat_norm_gap (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (hi : 1 < ‖(Q : K)‖) :
    1 ≤ ‖(Q : K)‖ * ‖(3 : K)‖ := by
  by_cases h : 3 ∣ Q.den
  · exact den_bounds h₃ Q h
  have hu : ‖(Q.den : K)‖ = 1 := by
    simpa using int_unit h₃ Q.den (fun h' => h (Int.natCast_dvd_natCast.mp h'))
  rw [Rat.cast_def, norm_div, hu, div_one] at hi
  exact (not_lt_of_ge (norm_intCast_le_one K Q.num) hi).elim

private theorem mod_nine_unit (d : ℤ) (h : ¬ 3 ∣ d) : d ^ 6 ≡ 1 [ZMOD 9] := by
  apply ((Int.mod_modEq d 9).symm.pow 6).trans
  have hx := Residue.unit_mod_nine d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e|e|e|e|e|e <;> rw [e] <;> decide

theorem rat_mod_nine (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (hi : ‖(Q : K)‖ ≤ 1) :
    ∃ q : ℤ, ‖(Q : K) - q‖ ≤ ‖(3 : K)‖ ^ 2 := by
  have hd : ¬ (3 : ℤ) ∣ Q.den :=
    fun h => rat_den_unit h₃ Q hi (Int.natCast_dvd_natCast.mp h)
  have hu : ‖(Q.den : K)‖ = 1 := by simpa using int_unit h₃ Q.den hd
  let q : ℤ := Q.num * (Q.den : ℤ)^5
  have he : q * Q.den ≡ Q.num [ZMOD 9] := by
    simpa only [q, mul_assoc, ← pow_succ, mul_one] using
      (mod_nine_unit Q.den hd).mul_left Q.num
  have hb := int_multiple (K := K) _ _ he.dvd
  have hd0 : (Q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr Q.den_nz
  refine ⟨q, ?_⟩
  rw [Rat.cast_def, div_sub' hd0, mul_comm (Q.den : K), norm_div, hu, div_one, ← norm_pow]
  push_cast at hb
  simpa [show (3 : K)^2 = 9 by norm_num] using hb

omit [IsUltrametricDist K] in
private theorem three_sq (h₃ : ‖(3 : K)‖ < 1) : ‖(3 : K)‖ ^ 2 < ‖(3 : K)‖ := by
  rw [sq]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (by norm_num)) h₃

private theorem near_unit (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (he : ‖(Q : K)‖ = 1) :
    ∃ q : ℤ, q ∈ [-8, 2, 4, 5, 7, 8] ∧ ‖(Q : K) - q‖ ≤ ‖(3 : K)‖ ^ 2 := by
  obtain ⟨q, hq⟩ := rat_mod_nine h₃ Q he.le
  have nd : ¬3 ∣ q := by
    intro hd
    have hn : ‖(q : K)‖ < 1 := by
      apply (int_multiple q 3 hd).trans_lt
      simpa using h₃
    have hr : ‖(Q : K) - q + q‖ < 1 :=
      (norm_add_le_max _ _).trans_lt (max_lt (hq.trans_lt ((three_sq h₃).trans h₃)) hn)
    rw [sub_add_cancel, he] at hr
    exact (lt_irrefl (1 : ℝ)) hr
  let r : ℤ := if q % 9 = 1 then -8 else q % 9
  have hr : r ∈ [-8, 2, 4, 5, 7, 8] := by
    have h := Residue.unit_mod_nine q nd
    simp only [r, List.mem_cons, List.not_mem_nil, or_false] at *
    split <;> omega
  have hqr : 9 ∣ q - r := by dsimp [r]; split <;> omega
  have hrq : ‖(q : K) - r‖ ≤ ‖(3 : K)‖^2 := by
    rw [← Int.cast_sub, ← norm_pow]
    apply (int_multiple _ _ hqr).trans
    norm_num
  refine ⟨r,hr,?_⟩
  rw [show (Q : K) - r = ((Q : K) - q) + ((q : K) - r) by ring]
  exact (norm_add_le_max _ _).trans (max_le hq hrq)

omit [CharZero K] [IsUltrametricDist K] in
private theorem bound_mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

omit [CharZero K] in
private theorem bound_add {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x + y‖ ≤ 1 :=
  (norm_add_le_max _ _).trans (max_le hx hy)

omit [CharZero K] in
private theorem bound_sub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact bound_add hx (by rwa [norm_neg])

/-- The divided equation is continuous on rational units modulo nine.
This statement also applies when the multiplier is divisible by three. -/
theorem divided_close (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (q : ℤ) (hQ : ‖(Q : K)‖ ≤ 1)
    (hq : ‖(Q : K) - q‖ ≤ ‖(3 : K)‖^2) {u : K}
    (hu : 3 * u = (Q : K) * (Pressure.z 18 : K) - ((Q : K) * (Pressure.z 6 : K))^3) :
    ‖u - (Residue.dividedTarget q : K)‖ < 1 := by
  have hq' : 3 * (Residue.dividedTarget q : K) =
      (q : K) * (Pressure.z 18 : K) - ((q : K) * (Pressure.z 6 : K))^3 := by
    exact_mod_cast Pressure.divided_target q
  let P : K := Pressure.z 18 -
    ((Q : K) * Q + Q * (q : K) + (q : K) * q) *
      ((Pressure.z 6 : K) * (Pressure.z 6 : K) * (Pressure.z 6 : K))
  have hq₁ := norm_intCast_le_one K q
  have h₆ := norm_intCast_le_one K (Pressure.z 6)
  have hp : ‖P‖ ≤ 1 := bound_sub (norm_intCast_le_one K _) (bound_mul
      (bound_add (bound_add (bound_mul hQ hQ) (bound_mul hQ hq₁))
      (bound_mul hq₁ hq₁)) (bound_mul (bound_mul h₆ h₆) h₆))
  have hdiff : 3 * (u - (Residue.dividedTarget q : K)) = ((Q : K) - q) * P := by
    rw [mul_sub, hu, hq']
    unfold P
    ring
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (3 : K))
  rw [mul_one, ← norm_mul, hdiff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans_lt (hq.trans_lt (three_sq h₃))

omit [IsUltrametricDist K] [CharZero K] in
private theorem trace_four (Q : ℚ) (s : K) (T : ℕ → K)
    (ht : ∀ n, 4 ≤ n → T n = (Q : K) * (Pressure.z n : K) * s^n) :
    T 4 = (Q : K) * s ^ 4 := by
  have hz : Pressure.z 4 = 1 := Pressure.z_table_le_twenty 4 (by decide)
  rw [ht _ le_rfl, hz, Int.cast_one, mul_one]

omit [CharZero K] in
/-- At every order, with no restriction on the denominator of Q. -/
theorem ordinary_bound (Q : ℚ) (s : K) (T : ℕ → K)
    (ht : ∀ n, 4 ≤ n → T n = (Q : K) * (Pressure.z n : K) * s^n)
    (h₄ : ‖T 4‖ ≤ 1) (n : ℕ) (hn : 4 ≤ n) :
    ‖T n‖ ≤ ‖s‖ ^ (n - 4) := by
  have e : T n = T 4 * (Pressure.z n : K) * s ^ (n-4) := by
    rw [trace_four Q s T ht, ht n hn, mul_right_comm (Q : K) (s^4), mul_assoc _ (s^4),
      ← pow_add, Nat.add_sub_of_le hn]
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
    (bound_mul h₄ (norm_intCast_le_one K _))

omit [IsUltrametricDist K] [CharZero K] in
private theorem divided_numerator (Q : ℚ) (s : K) (T : ℕ → K) (U : K)
    (ht : ∀ n, 4 ≤ n → T n = (Q : K) * (Pressure.z n : K) * s^n)
    (hu : 3 * U = T 18 - T 6 ^ 3) :
    3 * U = ((Q : K) * (Pressure.z 18 : K) - ((Q : K) * (Pressure.z 6 : K))^3) *
      s ^ 18 := by
  rw [hu, ht _ (by decide), ht _ (by decide), mul_pow, ← pow_mul, sub_mul]

/-- At a pole, the divided row always vanishes in residue. -/
theorem divided_pole (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (s : K) (hs : ‖s‖ < 1)
    (T : ℕ → K) (U : K) (ht : ∀ n, 4 ≤ n → T n = (Q : K) * (Pressure.z n : K) * s^n)
    (hu : 3 * U = T 18 - T 6 ^ 3) (h₄ : ‖T 4‖ ≤ 1) : ‖U‖ < 1 := by
  have h₃₀ : 0 < ‖(3 : K)‖ := norm_pos_iff.mpr (by norm_num)
  rcases le_or_gt ‖(Q : K)‖ 1 with hQ | hQ
  · obtain ⟨q,hq⟩ := rat_mod_nine h₃ Q hQ
    let u : K := ((Q : K) * (Pressure.z 18 : K) - ((Q : K) * (Pressure.z 6 : K))^3) / 3
    have he : 3 * u = (Q : K) * (Pressure.z 18 : K) -
        ((Q : K) * (Pressure.z 6 : K))^3 := by
      dsimp [u]
      field_simp
    have hI := divided_close h₃ Q q hQ hq he
    have hle : ‖u‖ ≤ 1 := by
      convert bound_add hI.le (norm_intCast_le_one K (Residue.dividedTarget q)) using 2
      rw [sub_add_cancel]
    have heq : U = u * s^18 := by
      apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
      rw [divided_numerator Q s T U ht hu, ← mul_assoc, he]
    rw [heq,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hle).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hs (by decide))
  · have hgap := rat_norm_gap h₃ Q hQ
    have hb : ‖s‖ ^ 4 ≤ ‖(3 : K)‖ := by
      apply (mul_le_mul_iff_right₀ (zero_lt_one.trans hQ)).mp
      rw [trace_four Q s T ht, norm_mul, norm_pow] at h₄
      exact h₄.trans hgap
    have hb' : ‖s‖ ^ 6 < ‖(3 : K)‖ := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add]
      exact (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _)).trans_lt
        (mul_lt_of_lt_one_right h₃₀ (pow_lt_one₀ (norm_nonneg _) hs (by decide)))
    have ha : ‖T 18‖ < ‖(3 : K)‖ :=
      (ordinary_bound Q s T ht h₄ 18 (by decide)).trans_lt
        ((pow_le_pow_of_le_one (norm_nonneg _) hs.le (by decide : 6 ≤ 18 - 4)).trans_lt hb')
    have hc : ‖-(T 6 ^ 3)‖ < ‖(3 : K)‖ := by
      rw [norm_neg,norm_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) (ordinary_bound Q s T ht h₄ 6 (by decide)) 3
      rw [← pow_mul] at h
      exact h.trans_lt hb'
    apply (mul_lt_mul_iff_right₀ h₃₀).mp
    rw [mul_one, ← norm_mul, hu, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans_lt (max_lt ha hc)

/-- The only use of a discrete value group in the split is the rational
gap in `rat_norm_gap`. All other estimates apply without ramification bounds. -/
theorem valuation_split (h₃ : ‖(3 : K)‖ < 1) (Q : ℚ) (s : K)
    (hs : s = 1 ∨ ‖s‖ < 1) (T : ℕ → K) (U : K)
    (ht : ∀ n, 4 ≤ n → T n = (Q : K) * (Pressure.z n : K) * s^n)
    (hu : 3 * U = T 18 - T 6 ^ 3) (h₄ : ‖T 4‖ ≤ 1) :
    (s = 1 ∧ ‖T 4‖ = 1 ∧ ∃ q : ℤ, q ∈ [-8, 2, 4, 5, 7, 8] ∧
      (∀ n, 4 ≤ n → ‖T n - (↑(q * Pressure.z n) : K)‖ < 1) ∧
      ‖U - (Residue.dividedTarget q : K)‖ < 1) ∨
    (s = 1 ∧ ∀ n, 4 ≤ n → ‖T n‖ < 1) ∨
    (‖s‖ < 1 ∧ (∀ n, 4 < n → ‖T n‖ < 1) ∧ ‖U‖ < 1) := by
  rcases hs with rfl | hs
  · have h4 : T 4 = (Q : K) := by rw [trace_four Q 1 T ht, one_pow, mul_one]
    rcases h₄.eq_or_lt with he | hl
    · have hQ : ‖(Q : K)‖ = 1 := by rwa [← h4]
      obtain ⟨q,hm,hq⟩ := near_unit h₃ Q hQ
      refine .inl ⟨rfl,he,q,hm,?_,divided_close h₃ Q q hQ.le hq ?_⟩
      · intro n hn
        rw [ht _ hn, one_pow, mul_one, Int.cast_mul, ← sub_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)).trans_lt
          (hq.trans_lt ((three_sq h₃).trans h₃))
      · rw [divided_numerator Q 1 T U ht hu, one_pow, mul_one]
    · refine .inr (.inl ⟨rfl, ?_⟩)
      intro n hn
      rw [ht _ hn, one_pow, mul_one, ← h4, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)).trans_lt hl
  · refine .inr (.inr ⟨hs,?_,divided_pole h₃ Q s hs T U ht hu h₄⟩)
    intro n hn
    exact (ordinary_bound Q s T ht h₄ n hn.le).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hs (by omega))

end Turns.Reversal
