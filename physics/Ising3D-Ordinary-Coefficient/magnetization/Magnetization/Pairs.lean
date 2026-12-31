import Ising.Shared.Foundations.Prelude

/-!
# Paired slots and the ordinary-to-Bernstein transformation

Section 2 of the ordinary-coefficient paper. A word consists of pairs of bits,
so a marked slot is represented once, even when its partner is also marked.
All conditional probabilities are ratios of cardinalities. No sign condition on
the real row `a` is used.
-/

open Polynomial Finset
noncomputable section
namespace Magnetization.Pairs

/-- A length-`m` sequence of pairs of marked/unmarked slots. -/
abbrev Word (m : ℕ) := Fin m → Bool × Bool

/-- Number of marked slots, counting both slots in a doubly marked pair. -/
def marks {m : ℕ} (w : Word m) : ℕ :=
  ∑ i, ((w i).1.toNat + (w i).2.toNat)

/-- The number of empty pairs before occupied pair number `r+1`.
`none` records failure to reach that pair. -/
def waiting : {m : ℕ} → ℕ → Word m → Option ℕ
  | 0, _, _ => none
  | m+1, r, w =>
    if w 0 = (false, false) then (waiting (m := m) r (Fin.tail w)).map Nat.succ
    else match r with
      | 0 => some 0
      | r+1 => waiting (m := m) r (Fin.tail w)

theorem waiting_bound {m r k : ℕ} {w : Word m} (h : waiting r w = some k) :
    r + 1 + k ≤ m := by
  induction m generalizing r k with
  | zero => simp [waiting] at h
  | succ m ih =>
    cases r <;> simp only [waiting] at h <;> split at h
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih hj
      omega
    · simp at h
      omega
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih hj
      omega
    · have := ih h
      omega

theorem sum_words {m : ℕ} (f : Word (m+1) → ℝ[X]) :
    ∑ w, f w = ∑ w : Word m,
      ((f (Fin.cons (true, true) w) + f (Fin.cons (true, false) w)) +
       (f (Fin.cons (false, true) w) + f (Fin.cons (false, false) w))) := by
  rw [← (Fin.consEquiv (n := m) (fun _ ↦ Bool × Bool)).sum_comp f,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rfl

theorem marks_cons {m : ℕ} (b c : Bool) (w : Word m) :
    marks (m := m+1) (Fin.cons (b,c) w) = b.toNat + c.toNat + marks w := by
  simp [marks, Fin.sum_univ_succ]

/-- Number of unmarked pairs among the first `t` pairs. -/
def empties : {m : ℕ} → ℕ → Word m → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | m+1, t+1, w =>
    (if w 0 = (false,false) then 1 else 0) + empties (m := m) t (Fin.tail w)

/-- Mean empty fraction for a prefix under uniform marking. -/
def emptyMean (n j : ℕ) : ℝ :=
  (Nat.choose (6*n-2) j : ℝ) / (Nat.choose (6*n) j : ℝ)

/-- Mark enumerator for every word, with no stopping condition. -/
theorem all_words (m : ℕ) :
    ∑ w : Word m, (X : ℝ[X]) ^ marks w = (1+X)^(2*m) := by
  induction m with
  | zero => simp [marks]
  | succ m ih =>
    rw [sum_words, Nat.mul_succ, pow_add, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [marks_cons, Bool.toNat_true, Bool.toNat_false, pow_add, pow_zero, pow_one]
    ring

/-- Mark enumerator with exactly `k` empty pairs before occupied pair `r+1`. -/
def eventGF (m r k : ℕ) : ℝ[X] :=
  ∑ w : Word m, if waiting r w = some k then X ^ marks w else 0

private theorem event_step (m r k : ℕ) :
    eventGF (m+1) r k =
      (if k = 0 then 0 else eventGF m r (k-1)) +
      X*(2+X) * (if r = 0 then (if k = 0 then (1+X)^(2*m) else 0)
                  else eventGF m (r-1) k) := by
  rw [← all_words]
  unfold eventGF
  rw [sum_words]
  have hmap (x : Option ℕ) :
      x.map Nat.succ = some k ↔ k ≠ 0 ∧ x = some (k-1) := by
    cases x <;> cases k <;> simp
  cases r <;> cases k <;>
    simp only [waiting, Fin.cons_zero, Fin.tail_cons, hmap, marks_cons,
      Bool.toNat_true, Bool.toNat_false, Prod.mk.injEq, Bool.true_eq_false, false_and,
      and_false, and_true, true_and, Nat.succ_ne_zero, Nat.succ_sub_one, Option.some.injEq,
      Nat.zero_ne_add_one, not_true_eq_false, not_false_eq_true, ite_true, ite_false, ne_eq,
      pow_add, pow_one, Finset.mul_sum, ← Finset.sum_add_distrib,
      mul_zero, zero_add, add_zero] <;>
    refine Finset.sum_congr rfl fun w _ ↦ ?_ <;>
    (try split_ifs) <;> ring

/-- Each hit contributes `2X+X²`, and each pair past the stopping time is free. -/
theorem eventGF_eq (m r k : ℕ) (h : r+1+k ≤ m) :
    eventGF m r k = ((r+k).choose k : ℝ[X]) *
      ((X*(2+X))^(r+1) * (1+X)^(2*(m-(r+1+k)))) := by
  induction m generalizing r k with
  | zero => omega
  | succ m ih =>
    rw [event_step]
    cases r <;> cases k
    · simp
    · rename_i k
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), Nat.succ_sub_one,
        ih 0 k (by omega), show m+1-(0+1+(k+1)) = m-(0+1+k) by omega]
      simp
    · rename_i r
      rw [ite_eq_left rfl, ite_eq_right (by omega), Nat.succ_sub_one, ih r 0 (by omega),
        show m+1-(r+1+1+0) = m-(r+1+0) by omega]
      simp [pow_succ]
      ring
    · rename_i r k
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.succ_sub_one, Nat.succ_sub_one,
        ih (r+1) k (by omega), ih r (k+1) (by omega),
        show m+1-(r+1+1+(k+1)) = m-(r+1+1+k) by omega,
        show m-(r+1+(k+1)) = m-(r+1+1+k) by omega,
        show r+1+k = r+k+1 by omega,
        show r+1+(k+1) = r+k+1+1 by omega,
        show r+(k+1) = r+k+1 by omega, Nat.choose_succ_succ (r+k+1) k, Nat.cast_add,
        pow_succ _ (r+1)]
      ring

/-- All markings of `3n` pairs with `j` marks. -/
def markings (n j : ℕ) : Finset (Word (3*n)) :=
  univ.filter (fun w ↦ marks w = j)

theorem markings_card (n j : ℕ) :
    (markings n j).card = (6*n).choose j := by
  have h := congrArg (fun P : ℝ[X] ↦ P.coeff j) (all_words (3*n))
  simp only [finsetSum_coeff, coeff_X_pow, coeff_one_add_X_pow, show 2*(3*n) = 6*n by omega,
    eq_comm (a := j), sum_boole] at h
  exact_mod_cast h

/-- Stopping at the `n`th occupied pair among the markings, for `n ≥ 1`. -/
def stop (n : ℕ) (w : Word (3*n)) : Option ℕ := waiting (n-1) w

/-- Conditional probability of observing `k` empty pairs, given exactly `j` marks. -/
def probability (n j k : ℕ) : ℝ :=
  (((markings n j).filter (fun w ↦ stop n w = some k)).card : ℝ) / (markings n j).card

/-- The probability formula in Proposition 2.1, with `j ≤ 6n` for a nonempty sample. -/
theorem probability_eq (n j k : ℕ) (hn : 0 < n) (hk : k ≤ 2*n) :
    probability n j k =
      ((n+k-1).choose k : ℝ) / ((6*n).choose j : ℝ) *
        (((X*(2+X))^n * (1+X)^(4*n-2*k) : ℝ[X]).coeff j) := by
  have he := eventGF_eq (3*n) (n-1) k (by omega)
  rw [show n-1+k = n+k-1 by omega, Nat.sub_add_cancel hn,
    show 2*(3*n-(n+k)) = 4*n-2*k by omega] at he
  unfold probability
  rw [markings_card, div_mul_eq_mul_div, ← coeff_natCast_mul, ← he, eventGF, finsetSum_coeff,
    ← sum_boole, markings, sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [stop]
  split_ifs <;> simp_all [coeff_X_pow, eq_comm (a := j)]

/-- Average under the uniform law with `j` marks, with value zero when there
are fewer than `n` occupied pairs. -/
def conditionalAverage (n j : ℕ) (B : ℕ → ℝ) : ℝ :=
  (∑ w ∈ markings n j, (stop n w).elim 0 B) / (markings n j).card

theorem conditionalAverage_eq (n j : ℕ) (hn : 0 < n) (B : ℕ → ℝ) :
    conditionalAverage n j B = ∑ k ∈ range (2*n+1), probability n j k * B k := by
  unfold conditionalAverage probability
  simp only [div_mul_eq_mul_div, ← sum_div, ← sum_boole, sum_mul]
  rw [Finset.sum_comm (s := range (2*n+1))]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases h : stop n w with
  | none => simp
  | some k =>
    have hk : k < 2*n+1 := by
      have := waiting_bound (show waiting (n-1) w = some k from h)
      omega
    simp [ite_mul, mem_range, hk]

/-- The Bernstein entry written in the ordinary coefficient basis (equation Wang). -/
def wang (n j : ℕ) (a : ℕ → ℝ) : ℝ :=
  (((X*(2+X))^n * ∑ k ∈ range (2*n+1),
      C (a k) * (1+X)^(4*n-2*k) : ℝ[X]).coeff j) /
    (((Nat.choose (2*n) n : ℝ) / 2) * (Nat.choose (6*n) j : ℝ))

/-- Proposition 2.1. Averaging the signed normalized entries over the
paired-slot experiment produces exactly the Bernstein entry. -/
theorem wang_eq_conditionalAverage (n j : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    wang n j a = conditionalAverage n j
      (fun k ↦ a k / (((Nat.choose (2*n) n : ℝ) / 2) * (Nat.choose (n+k-1) k : ℝ))) := by
  rw [conditionalAverage_eq n j hn, wang, Finset.mul_sum, finsetSum_coeff, sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hd : (Nat.choose (n+k-1) k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ n+k-1 by omega)).ne'
  rw [probability_eq n j k hn (by simp at hk; omega), mul_left_comm, coeff_C_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- The expanded generating polynomial has degree at most the number of slots. -/
private theorem degree_bound (n : ℕ) (a : ℕ → ℝ) :
    ((X*(2+X))^n * ∑ k ∈ range (2*n+1),
      C (a k) * (1+X)^(4*n-2*k) : ℝ[X]).natDegree ≤ 6*n := by
  refine natDegree_mul_le.trans ?_
  have hq : (2+X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hu : (1+X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hx : (X*(2+X) : ℝ[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  rw [show 6*n = n*2 + 4*n by omega]
  refine Nat.add_le_add (natDegree_pow_le_of_le n hx) (natDegree_sum_le_of_forall_le _ _ ?_)
  intro k _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_pow_le_of_le _ hu).trans (by omega)

private theorem bernstein_off_one (n : ℕ) (a : ℕ → ℝ) (p : ℝ) (hp : p ≠ 1) :
    (1 - (1-p)^2)^n / ((Nat.choose (2*n) n : ℝ) / 2) *
        (∑ k ∈ range (2*n+1), a k * ((1-p)^2)^k) =
      ∑ j ∈ range (6*n+1),
        ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) * wang n j a := by
  let q := 1-p
  have hq : q ≠ 0 := sub_ne_zero.mpr hp.symm
  let F : ℝ[X] := (X*(2+X))^n *
    ∑ k ∈ range (2*n+1), C (a k) * (1+X)^(4*n-2*k)
  have hF : F.natDegree < 6*n+1 := Nat.lt_succ_of_le (degree_bound n a)
  let c : ℝ := (Nat.choose (2*n) n : ℝ) / 2
  calc
    _ = q^(6*n) / c * F.eval (p/q) := by
      have hu : 1 + p/q = q⁻¹ := by field_simp; unfold q; ring
      have hv : p/q * (2+p/q) = (1-q^2)/q^2 := by field_simp; unfold q; ring
      unfold F
      simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C,
        eval_finsetSum, show (2 : ℝ[X]).eval (p/q) = 2 by norm_num, hu, hv]
      rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : 2*k ≤ 4*n := by simp at hk; omega
      rw [inv_pow_sub₀ hq hk', div_pow, ← pow_mul, show 6*n = 2*n + 4*n by omega, pow_add,
        show 1-p = q from rfl, ← pow_mul]
      unfold c
      field_simp
    _ = _ := by
      rw [eval_eq_sum_range' hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ 6*n := by simpa using hj
      have hb : ((6*n).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj').ne'
      change _ = _ * p^j * q^(6*n-j) * (F.coeff j / (c * ((6*n).choose j : ℝ)))
      rw [pow_sub₀ _ hq hj', div_pow]
      field_simp

/-- Wang's change of basis. This identifies `wang` with the actual Bernstein
coefficients of the evaluated row, including both endpoints. -/
theorem bernstein (n : ℕ) (a : ℕ → ℝ) (p : ℝ) :
    (1 - (1-p)^2)^n / ((Nat.choose (2*n) n : ℝ) / 2) *
        (∑ k ∈ range (2*n+1), a k * ((1-p)^2)^k) =
      ∑ j ∈ range (6*n+1),
        ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) * wang n j a := by
  by_cases hp : p = 1
  · subst p
    have h : Set.EqOn
        (fun p : ℝ ↦ (1 - (1-p)^2)^n / ((Nat.choose (2*n) n : ℝ) / 2) *
          (∑ k ∈ range (2*n+1), a k * ((1-p)^2)^k))
        (fun p : ℝ ↦ ∑ j ∈ range (6*n+1),
          ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) * wang n j a) (Set.Iio 1) :=
      fun p hp ↦ bernstein_off_one n a p (ne_of_lt hp)
    exact h.closure (by fun_prop) (by fun_prop) (by simp [closure_Iio] : (1:ℝ) ∈ closure (Set.Iio 1))
  · exact bernstein_off_one n a p hp

end Magnetization.Pairs
