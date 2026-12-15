import EvansDigits

/-! The large integer test for a small polynomial defect. Its use requires
a separate coarse coefficient bound to prevent cancellation by carries. -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PC3461.Evans.Pack

noncomputable section

def build (n : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range n, C (a i) * X^i

theorem build_coeff (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (build n a).coeff i = if i < n then a i else 0 := by
  simp only [build, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]

theorem build_degree {n : ℕ} (hn : 0 < n) (a : ℕ → ℤ) :
    (build n a).natDegree < n := by
  by_contra! hc
  have h := build_coeff n a (build n a).natDegree
  rw [ite_eq_right (not_lt.mpr hc), coeff_natDegree, leadingCoeff_eq_zero] at h
  simp [h] at hc
  omega

theorem build_eval (n : ℕ) (a : ℕ → ℤ) (b : ℤ) :
    eval b (build n a) = ∑ i ∈ range n, a i * b^i := by
  simp only [build, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem eval_sum {p : ℤ[X]} {n : ℕ} (hd : p.natDegree < n) (b : ℤ) :
    eval b p = ∑ i ∈ range n, p.coeff i * b^i := by
  exact (congrArg (eval b) (p.as_sum_range_C_mul_X_pow' hd)).trans (build_eval n p.coeff b)

def encoded (b n r : ℕ) (z : ℤ) := (z + ↑(r * ones b n)).toNat

def decode (b n r : ℕ) (z : ℤ) : ℤ[X] :=
  build n (fun i => (digit b (encoded b n r z) i : ℤ) - r)

theorem decode_coeff {b n r : ℕ} {z : ℤ} {i : ℕ} (hi : i < n) :
    (decode b n r z).coeff i = (digit b (encoded b n r z) i : ℤ) - r := by
  rw [decode, build_coeff, ite_eq_left hi]

theorem decode_eval {b n r : ℕ} {z : ℤ} (hb : 1 < b) (hf : fits b n r z) :
    eval (b:ℤ) (decode b n r z) = z := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  rw [decode, build_eval]
  simp only [sub_mul, sum_sub_distrib, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_sum]
  change (word b n (digit b (encoded b n r z)) : ℤ) - (word b n (fun _ => r) : ℤ) = z
  rw [encoded, word_eq hf.1.2, Int.toNat_of_nonneg hf.1.1, word_uniform hb]
  omega

structure Bound (p : ℤ[X]) (n r : ℕ) : Prop where
  degree : p.natDegree < n
  small : ∀ i, |p.coeff i| ≤ (r : ℤ)

theorem decode_bound {w n r : ℕ} {z : ℤ} (hb : 1 < 2^w) (hn : 0 < n)
    (hr : 2*r ≤ 2^w) (hp : 0 < r) (hf : fits (2^w) n r z) :
    Bound (decode (2^w) n r z) n r := by
  refine ⟨build_degree hn _, fun i => ?_⟩
  by_cases hi : i < n
  · have h : digit (2^w) (encoded (2^w) n r z) i < 2*r := fits_read hb hr hp hf _ hi
    rw [decode_coeff hi, abs_le]
    omega
  · rw [decode, build_coeff, ite_eq_right hi, abs_zero]
    positivity

theorem read_eval {b n r : ℕ} {p : ℤ[X]} (hb : 1 < b) (hr : 2*r < b) (hp : Bound p n r)
    (i : ℕ) (hi : i < n) :
    digit b (encoded b n r (eval (b:ℤ) p)) i = (p.coeff i + r).toNat := by
  let a := fun j => (p.coeff j + r).toNat
  have ha (j) : 0 ≤ p.coeff j + r ∧ p.coeff j + r < (b:ℤ) := by
    have h := abs_le.mp (hp.small j)
    omega
  have he : word b n a = encoded b n r (eval (b:ℤ) p) := by
    have ht : (word b n a : ℤ) = eval (b:ℤ) p + ↑(r * ones b n) := by
      rw [eval_sum hp.degree, ← word_uniform hb]
      simp only [word, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← sum_add_distrib, a,
        Int.toNat_of_nonneg (ha _).1, add_mul]
    rw [encoded, ← ht, Int.toNat_natCast]
  rw [← he]
  exact word_read (fun j _ => (Int.toNat_lt (ha j).1).mpr (ha j).2) i hi

theorem eval_injective {b n r : ℕ} {p q : ℤ[X]} (hb : 1 < b) (hr : 2*r < b)
    (hp : Bound p n r) (hq : Bound q n r) (he : eval (b:ℤ) p = eval (b:ℤ) q) : p = q := by
  ext i
  by_cases hi : i < n
  · have h := read_eval hb hr hp i hi
    rw [he, read_eval hb hr hq i hi] at h
    have h1 := abs_le.mp (hp.small i)
    have h2 := abs_le.mp (hq.small i)
    omega
  · rw [coeff_eq_zero_of_natDegree_lt (hp.degree.trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt (hq.degree.trans_le (le_of_not_gt hi))]

theorem certify {w n r m : ℕ} {p : ℤ[X]} (hb : 1 < 2^w) (hr : 2*r < 2^w)
    (hp : Bound p n r) (hm : m ≤ r) (hm' : 0 < m)
    (hf : fits (2^w) n m (eval (↑(2^w : ℕ)) p)) : Bound p n m := by
  have h := decode_bound hb (lt_of_le_of_lt (Nat.zero_le _) hp.degree) (by omega) hm' hf
  have he := eval_injective hb hr hp ⟨h.degree,fun i => (h.small i).trans (by exact_mod_cast hm)⟩
    (decode_eval hb hf).symm
  exact he.symm ▸ h

#print axioms decode_eval
#print axioms eval_injective
#print axioms certify
end
end PC3461.Evans.Pack
