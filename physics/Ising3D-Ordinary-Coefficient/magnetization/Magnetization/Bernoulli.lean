import Magnetization.Counterexample
import Magnetization.Example
import Magnetization.OrderTwoWeights

/-!
# Independent marks in Section 2

Use the same words and stopping rule as in Proposition 2.1. On this finite
space, independence is expressed by factorization of expectations for
arbitrary test functions of the individual bits or of the empty-pair
indicators. The atom at `none` receives the entire negative-binomial tail.
-/

open Finset Polynomial
noncomputable section
namespace Magnetization.Pairs

/-- Mass of a single bit, with `true` denoting a mark. -/
def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Product law on the two slots of each of `m` pairs. -/
def wordMass {m : ℕ} (p : ℝ) (w : Word m) : ℝ :=
  ∏ i, bitMass p (w i).1 * bitMass p (w i).2

variable {m n j k : ℕ} {p : ℝ}

theorem wordMass_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (w : Word m) :
    0 ≤ wordMass p w := by
  have hb (b : Bool) : 0 ≤ bitMass p b := by
    cases b
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  exact prod_nonneg fun _ _ ↦ mul_nonneg (hb _) (hb _)

private theorem pair_product (p : ℝ) (f : Fin m → Bool × Bool → ℝ) :
    ∑ w : Word m, wordMass p w * ∏ i, f i (w i) =
      ∏ i, ∑ b : Bool × Bool, bitMass p b.1 * bitMass p b.2 * f i b := by
  simp only [wordMass, ← prod_mul_distrib, Fintype.prod_sum]

/-- The two slots of each pair and the slots in different pairs are
mutually independent Bernoulli trials with parameter `p`. -/
theorem independent_slots (p : ℝ) (f g : Fin m → Bool → ℝ) :
    ∑ w : Word m, wordMass p w * ∏ i, f i (w i).1 * g i (w i).2 =
      ∏ i, (p * f i true + (1-p) * f i false) *
        (p * g i true + (1-p) * g i false) := by
  rw [pair_product p (fun i b ↦ f i b.1 * g i b.2)]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitMass, Bool.false_eq_true,
    ite_false, ite_true]
  ring

theorem wordMass_sum (m : ℕ) (p : ℝ) : ∑ w : Word m, wordMass p w = 1 := by
  simpa using independent_slots (m := m) p (fun _ _ ↦ 1) (fun _ _ ↦ 1)

/-- Each pair is empty independently with probability `(1-p)^2`. -/
theorem independent_empties (p : ℝ) (f : Fin m → Bool → ℝ) :
    ∑ w : Word m, wordMass p w *
        ∏ i, f i (decide (w i = (false,false))) =
      ∏ i, ((1-p)^2 * f i true + (1-(1-p)^2) * f i false) := by
  rw [pair_product p (fun i b ↦ f i (decide (b = (false,false))))]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [Fintype.sum_prod_type, bitMass]
  ring

private theorem pair_bound (b : Bool × Bool) : b.1.toNat + b.2.toNat ≤ 2 := by
  rcases b with ⟨b,c⟩
  cases b <;> cases c <;> decide

theorem marks_le (w : Word m) : marks w ≤ 2*m := by
  simpa [marks, mul_comm] using
    sum_le_card_nsmul univ (fun i ↦ (w i).1.toNat + (w i).2.toNat) 2
      (fun i _ ↦ pair_bound (w i))

/-- The likelihood of a word depends only on its number of marks. -/
theorem wordMass_eq (p : ℝ) (w : Word m) :
    wordMass p w = p ^ marks w * (1-p) ^ (2*m-marks w) := by
  have hb (b : Bool × Bool) : bitMass p b.1 * bitMass p b.2 =
      p ^ (b.1.toNat + b.2.toNat) * (1-p) ^ (2-(b.1.toNat + b.2.toNat)) := by
    rcases b with ⟨b,c⟩
    cases b <;> cases c <;> norm_num [bitMass] <;> ring
  simp only [wordMass, hb, prod_mul_distrib, prod_pow_eq_pow_sum, marks,
    sum_tsub_distrib univ (fun i _ ↦ pair_bound (w i)), sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm m]

/-- The rank of the marking has the binomial distribution. -/
theorem marks_mass (n j : ℕ) (p : ℝ) :
    ∑ w ∈ markings n j, wordMass p w =
      ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) := by
  calc
    _ = ∑ _w ∈ markings n j, p^j * (1-p)^(6*n-j) := by
      refine sum_congr rfl fun w hw ↦ ?_
      rw [wordMass_eq, (mem_filter.mp hw).2, show 2*(3*n) = 6*n by omega]
    _ = _ := by rw [sum_const, markings_card, nsmul_eq_mul, mul_assoc]

/-- Conditioning on rank `j` gives the uniform average for *any* test
function on words. The denominator is positive for every admissible rank. -/
theorem conditional_uniform (hp : p ∈ Set.Ioo (0:ℝ) 1) (hj : j ≤ 6*n)
    (f : Word (3*n) → ℝ) :
    0 < ∑ w ∈ markings n j, wordMass p w ∧
    (∑ w ∈ markings n j, wordMass p w * f w) / (∑ w ∈ markings n j, wordMass p w) =
      (∑ w ∈ markings n j, f w) / (markings n j).card := by
  have hmass : 0 < p^j * (1-p)^(6*n-j) :=
    mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)
  have he : (∑ w ∈ markings n j, wordMass p w * f w) =
      (p^j * (1-p)^(6*n-j)) * ∑ w ∈ markings n j, f w := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w hw ↦ ?_
    rw [wordMass_eq, (mem_filter.mp hw).2, show 2*(3*n) = 6*n by omega]
  rw [marks_mass, mul_assoc, he, markings_card]
  refine ⟨mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) hmass, ?_⟩
  rw [mul_comm _ (p^j * _), mul_div_mul_left _ _ hmass.ne']

/-- The fixed-rank probability of Proposition 2.1 is the conditional
probability for the independent experiment. -/
theorem conditional_probability (hp : p ∈ Set.Ioo (0:ℝ) 1) (hj : j ≤ 6*n) (k : ℕ) :
    (∑ w ∈ markings n j, if stop n w = some k then wordMass p w else 0) /
      (∑ w ∈ markings n j, wordMass p w) = probability n j k := by
  simpa [mul_ite, sum_boole, probability] using
    (conditional_uniform hp hj (fun w ↦ if stop n w = some k then 1 else 0)).2

theorem conditional_wang (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hj : j ≤ 6*n) :
    (∑ w ∈ markings n j, wordMass p w * (stop n w).elim 0 (entry n)) /
      (∑ w ∈ markings n j, wordMass p w) = wang n j (ordinary n) := by
  rw [pair_average hn]
  exact (conditional_uniform hp hj (fun w ↦ (stop n w).elim 0 (entry n))).2

/-- Distribution of the stopping count, including failure (`none`). -/
def stopMass (n : ℕ) (p : ℝ) (l : Option ℕ) : ℝ :=
  ∑ w : Word (3*n), if stop n w = l then wordMass p w else 0

/-- Substituting the odds ratio into the mark enumerator gives exactly the
untruncated negative-binomial probability at every possible finite count. -/
theorem stopMass_some (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hk : k ≤ 2*n) :
    stopMass n p (some k) = nbWeight n ((1-p)^2) k := by
  let q := 1-p
  have hq : q ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hu : 1 + p/q = q⁻¹ := by field_simp; unfold q; ring
  have hv : p/q * (2+p/q) = (1-q^2)/q^2 := by field_simp; unfold q; ring
  calc
    _ = q^(2*(3*n)) * (eventGF (3*n) (n-1) k).eval (p/q) := by
      rw [stopMass, eventGF, eval_finsetSum, Finset.mul_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases h : waiting (n-1) w = some k
      · rw [stop, ite_eq_left h, ite_eq_left h, wordMass_eq, eval_pow, eval_X,
          pow_sub₀ _ hq (marks_le w), div_pow]
        ring
      · simp [stop, h]
    _ = _ := by
      rw [eventGF_eq _ _ _ (by omega), show n-1+k = n+k-1 by omega, Nat.sub_add_cancel hn]
      simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_natCast,
        show (2 : ℝ[X]).eval (p/q) = 2 by norm_num, hu, hv]
      change _ = (1-q^2)^n * (q^2)^k * ((n+k-1).choose k : ℝ)
      rw [show 2*(3*n) = 2*n + 2*(3*n-(n+k)) + 2*k by omega, pow_add, pow_add,
        div_pow, inv_pow, ← pow_mul q 2 n, ← pow_mul q 2 k]
      field_simp

theorem stopMass_past (p : ℝ) (hk : 2*n < k) : stopMass n p (some k) = 0 := by
  refine sum_eq_zero fun w _ ↦ ite_eq_right ?_
  intro h
  have := waiting_bound (show waiting (n-1) w = some k from h)
  omega

/-- Split any expectation into the mass at infinity and the finite atoms. -/
theorem stopped_average (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (f : Option ℕ → ℝ) :
    ∑ w : Word (3*n), wordMass p w * f (stop n w) =
      stopMass n p none * f none +
        ∑ k ∈ range (2*n+1), nbWeight n ((1-p)^2) k * f (some k) := by
  have he : (∑ k ∈ range (2*n+1), nbWeight n ((1-p)^2) k * f (some k)) =
      ∑ k ∈ range (2*n+1), stopMass n p (some k) * f (some k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [stopMass_some hn hp (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [he]
  simp only [stopMass, sum_mul]
  rw [sum_comm (s := range (2*n+1)), ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  cases h : stop n w with
  | none => simp
  | some k =>
    have hk : k < 2*n+1 := by
      have := waiting_bound (show waiting (n-1) w = some k from h)
      omega
    simp [ite_mul, mem_range, hk]

/-- Failure has exactly the mass of *all* counts strictly past `2n`. -/
theorem stopMass_none (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun k ↦ nbWeight n ((1-p)^2) (k+(2*n+1))) (stopMass n p none) := by
  have hy : (1-p)^2 ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩
  have he := stopped_average hn hp (fun _ ↦ 1)
  simp only [mul_one, wordMass_sum] at he
  rw [show stopMass n p none = 1 - ∑ k ∈ range (2*n+1), nbWeight n ((1-p)^2) k
    from eq_sub_of_add_eq he.symm, hasSum_nat_add_iff']
  exact nbWeight_mass hn hy

/-- With the zero extension, sending the tail to infinity preserves the
expectation of the signed entry and gives the evaluated polynomial. -/
theorem unconditional_entry (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (∑ w : Word (3*n), wordMass p w * (stop n w).elim 0 (entry n)) =
        ∑' k, nbWeight n ((1-p)^2) k * entry n k ∧
    (∑ w : Word (3*n), wordMass p w * (stop n w).elim 0 (entry n)) =
        (row n).eval ((1-p)^2) := by
  rw [(nbWeight_average hn _).tsum_eq, and_self,
    stopped_average hn hp (fun l ↦ l.elim 0 (entry n)), row_average hn]
  simp [nbWeight]

end Magnetization.Pairs

namespace Magnetization

open IsingGalois

/-- The polynomial, normalized entries and point-selection weights in the
order-two example, complementing `order_two` and `order_two_weights`. -/
theorem order_two_entries :
    Bpoly 2 = 3 + 6*X + 9*X^2 + 8*X^3 + 7*X^4 ∧
    (List.range 5).map (entry 2) = [1,1,1,2/3,7/15] ∧
    column 2 (1/3) = 1 ∧
    (List.range 5).map (fun k ↦ if k = column 2 (1/3) then 1 else 0) = [0,1,0,0,0] := by
  have hp : Bpoly 2 = 3 + 6*X + 9*X^2 + 8*X^3 + 7*X^4 := by
    rw [ch_Bpoly_eq 2 (by decide), Ising3D.p2V_B_values.2.1]
    simp
  refine ⟨hp, ?_⟩
  norm_num [show List.range 5 = [0,1,2,3,4] by decide, column, entry, ordinary, hp,
    central, multiplicity, coeff_ofNat_mul, coeff_X_pow, coeff_X, Nat.choose]

/-- The mass missing from the five displayed negative-binomial weights
is also the probability that the second occupied pair never occurs. -/
theorem order_two_tail :
    HasSum (fun k ↦ nbWeight 2 (1/3) (k+5)) (13/729) ∧
    Pairs.stopMass 2 (1-Real.sqrt (1/3)) none = 13/729 := by
  have ht : HasSum (fun k ↦ nbWeight 2 (1/3) (k+5)) (13/729) := by
    have h := (hasSum_nat_add_iff' 5).mpr
      (nbWeight_mass (show 0 < 2 by decide) (show (1/3:ℝ) ∈ Set.Ico 0 1 by
        constructor <;> norm_num))
    convert h using 1
    norm_num [sum_range_succ, nbWeight, multiplicity, Nat.choose]
  have hp : 1-Real.sqrt (1/3) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num),
      Real.sqrt_nonneg (1/3)]
  have he := Pairs.stopMass_none (show 0 < 2 by decide) hp
  rw [sub_sub_cancel, Real.sq_sqrt (by norm_num)] at he
  exact ⟨ht, he.unique ht⟩

namespace Separation

open scoped unitInterval

/-- A uniform bound on differences of the Bernstein ranks bounds each
difference of evaluations, for every finite order and both endpoints. -/
theorem evaluated_difference (a b : ℕ → ℕ → ℝ) (n : ℕ) (p : I) {d : ℝ}
    (hd : ∀ j ≤ 6*n, |Pairs.wang n j (a n) - Pairs.wang n j (b n)| ≤ d) :
    |evaluated a n ((1-(p:ℝ))^2) - evaluated b n ((1-(p:ℝ))^2)| ≤ d := by
  have he (c : ℕ → ℕ → ℝ) : evaluated c n ((1-(p:ℝ))^2) =
      ∑ j : Fin (6*n+1), bernstein (6*n) j p * Pairs.wang n j (c n) := by
    rw [evaluated, central, Pairs.bernstein, Finset.sum_range]
    simp only [bernstein_apply]
  rw [he, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin (6*n+1), bernstein (6*n) j p * d := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_left (hd _ j.is_le) bernstein_nonneg
    _ = d := by rw [← sum_mul, bernstein.probability, one_mul]

theorem evaluated_exponential (n : ℕ) (p : I) :
    |evaluated shifted n ((1-(p:ℝ))^2) - evaluated base n ((1-(p:ℝ))^2)| ≤
      (1/2:ℝ)^(n/16) / 10 :=
  evaluated_difference shifted base n p (exponential n)

/-- The variance estimate used immediately after Proposition 2.3. -/
theorem rank_variance {n : ℕ} (hn : 0 < n) (p : I) :
    (∑ j : Fin (6*n+1), ((p:ℝ) - j/(6*(n:ℝ)))^2 * bernstein (6*n) j p) ≤
      1/(24*(n:ℝ)) := by
  have he := bernstein.variance (show 6*n ≠ 0 by omega) p
  simp only [bernstein.z, Nat.cast_mul, Nat.cast_ofNat] at he
  rw [he]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith [sq_nonneg ((p:ℝ) - 1/2)]

end Separation
end Magnetization
