import EvansPacking

/-! A packed derivative needs eight bit selections, independent of the
number of nonzero coefficients in a polynomial of degree below 256. -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Pack

def acc (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc a n + a n

theorem acc_spec (a : ℕ → ℕ) (n : ℕ) : acc a n = ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc, ih, sum_range_succ]

def bitmask (b n j : ℕ) : ℕ := acc (fun i =>
  if digit 2 i j = 1 then (b-1)*b^i else 0) n

def moments (b n z : ℕ) : ℕ :=
  acc (fun j => (z &&& bitmask b n j) * 2^j) 8

def derivAt (b n r : ℕ) (z : ℤ) : ℤ :=
  ((moments b n (encoded b n r z) : ℤ) - (moments b n (r * ones b n) : ℤ)) / b

theorem digit_lt {b : ℕ} (hp : 0 < b) (z i : ℕ) : digit b z i < b :=
  Nat.mod_lt _ hp

theorem select {w n : ℕ} (z j i : ℕ) (hi : i < n) :
    digit (2^w) (z &&& bitmask (2^w) n j) i =
      digit (2^w) z i * digit 2 i j := by
  let b := 2^w
  have hb : 0 < b := by unfold b; positivity
  have he : bitmask b n j = word b n (fun k => if digit 2 k j = 1 then b-1 else 0) := by
    simp only [bitmask, acc_spec, word, ite_mul, zero_mul]
  have hm : ∀ k < n, (if digit 2 k j = 1 then b-1 else 0) < b :=
    fun k _ => by split <;> omega
  rw [digit_and]
  change (digit b z i &&& digit b (bitmask b n j) i) = _
  rw [he, word_read hm i hi]
  have hd := digit_lt (show 0 < 2 by decide) i j
  split
  · rename_i h
    rw [h, mul_one]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt hb z i)
  · rename_i h
    rw [show digit 2 i j = 0 by omega, mul_zero, Nat.and_zero]

theorem moments_spec {w n z : ℕ} (hn : n ≤ 256) (hz : z < (2^w)^n) :
    moments (2^w) n z = ∑ i ∈ range n, digit (2^w) z i * i * (2^w)^i := by
  rw [moments, acc_spec]
  have hm (j) : (z &&& bitmask (2^w) n j) =
      ∑ i ∈ range n, digit (2^w) z i * digit 2 i j * (2^w)^i := by
    have h : (z &&& bitmask (2^w) n j) < (2^w)^n := lt_of_le_of_lt Nat.and_le_left hz
    refine (word_eq h).symm.trans ?_
    unfold word
    exact sum_congr rfl fun i hi => congrArg (· * (2^w)^i) (select _ _ _ (mem_range.mp hi))
  simp_rw [hm, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h : (∑ j ∈ range 8, digit 2 i j * 2^j) = i :=
    word_eq ((mem_range.mp hi).trans_le hn)
  calc
    _ = digit (2^w) z i * (∑ j ∈ range 8, digit 2 i j * 2^j) * (2^w)^i := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h]

theorem euler {n : ℕ} {p : ℤ[X]} (hd : p.natDegree < n) (b : ℤ) :
    eval b (derivative p) * b =
      ∑ i ∈ range n, p.coeff i * (i:ℤ) * b^i := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have h : eval b (derivative p) =
        ∑ i ∈ range n, (derivative p).coeff i * b^i := by
      rw [eval_sum (lt_of_le_of_lt ((natDegree_derivative_le p).trans (Nat.sub_le _ _)) hd),
        sum_range_succ, coeff_derivative, coeff_eq_zero_of_natDegree_lt hd, zero_mul,
        zero_mul, add_zero]
    rw [h, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [coeff_derivative, Nat.cast_add_one, pow_succ, mul_assoc]

theorem derivAt_spec {w n r : ℕ} {z : ℤ} (hb : 1 < 2^w)
    (hn : 0 < n) (hn' : n ≤ 256) (hr : r < 2^w) (hf : fits (2^w) n r z) :
    derivAt (2^w) n r z = eval (↑(2^w : ℕ)) (derivative (decode (2^w) n r z)) := by
  let b := 2^w
  have hz : encoded b n r z < b^n := by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.2
  have hm : r * ones (2^w) n < (2^w)^n := by
    rw [← word_uniform hb]
    exact word_lt fun _ _ => hr
  have h : (moments b n (encoded b n r z) : ℤ) - (moments b n (r * ones b n) : ℤ) =
      eval (b:ℤ) (derivative (decode b n r z)) * (b:ℤ) := by
    rw [moments_spec (w := w) hn' hz, moments_spec hn' hm,
      euler (p := decode b n r z) (build_degree hn _), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [decode_coeff (mem_range.mp hi), ← word_uniform hb n r,
      word_read (a := fun _ => r) (b := 2^w) (fun _ _ => hr) _ (mem_range.mp hi)]
    simp only [b, Nat.cast_mul, Nat.cast_pow, sub_mul]
  exact (congrArg (· / (b:ℤ)) h).trans (Int.mul_ediv_cancel _ (by exact_mod_cast
    (show b ≠ 0 from (lt_trans zero_lt_one hb).ne')))

#print axioms moments_spec
#print axioms derivAt_spec
end PC3461.Evans.Pack
