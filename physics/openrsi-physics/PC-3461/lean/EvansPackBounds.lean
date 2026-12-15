import EvansPackDerivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq

/-! Coarse bounds used before a packed polynomial comparison.
Endpoint evaluations at 0 and ±1 use single remainders. -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PC3461.Evans.Pack

variable {p q : ℤ[X]} {n m r v : ℕ}

theorem Bound.enlarge (h : Bound p n r) (hn : n ≤ m) (hr : r ≤ v) :
    Bound p m v := ⟨lt_of_lt_of_le h.degree hn, fun i => (h.small i).trans (by exact_mod_cast hr)⟩

theorem Bound.sub (hp : Bound p n r) (hq : Bound q n v) : Bound (p-q) n (r+v) := by
  refine ⟨lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp.degree hq.degree), fun i => ?_⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hp.small i) (hq.small i))

theorem Bound.mul (hp : Bound p n r) (hq : Bound q m v) :
    Bound (p*q) (n+m) ((n+m)*(r*v)) := by
  have hd := lt_of_le_of_lt (natDegree_mul_le (p := p) (q := q)) (Nat.add_lt_add hp.degree hq.degree)
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : i < n+m
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j => p.coeff k * q.coeff j)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ ((r:ℤ) * v) (fun k _ => ?_)).trans
    · rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hp.small _) (hq.small _) (abs_nonneg _) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hi)), abs_zero]
    positivity

theorem Bound.deriv (h : Bound p n r) : Bound (derivative p) n (r*n) := by
  refine ⟨(natDegree_derivative_le p).trans_lt ((Nat.sub_le _ _).trans_lt h.degree), fun i => ?_⟩
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ n
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1), Nat.cast_mul]
    exact mul_le_mul (h.small _) (by exact_mod_cast hi) (by positivity) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans (lt_of_not_ge hi)), zero_mul, abs_zero]
    positivity

theorem Bound.sum {ι : Type} {a : ι → ℤ[X]} (s : Finset ι) (hn : 0 < n)
    (h : ∀ i ∈ s, Bound (a i) n r) : Bound (∑ i ∈ s, a i) n (s.card*r) := by
  have hz (k) (hk : n ≤ k) : (∑ i ∈ s, a i).coeff k = 0 := by
    rw [finsetSum_coeff]
    exact sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt ((h i hi).degree.trans_le hk)
  constructor
  · by_contra! hc
    have he := hz _ hc
    rw [coeff_natDegree, leadingCoeff_eq_zero] at he
    simp [he] at hc
    omega
  · intro j
    rw [finsetSum_coeff, Nat.cast_mul, ← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ _ fun i hi => (h i hi).small _)

theorem Bound.Cmul (hp : Bound p n r) {z : ℤ} (hz : |z| ≤ (v:ℤ)) :
    Bound (C z * p) n (v*r) := by
  refine ⟨(natDegree_C_mul_le _ _).trans_lt hp.degree,fun i => ?_⟩
  rw [coeff_C_mul, abs_mul, Nat.cast_mul]
  exact mul_le_mul hz (hp.small _) (abs_nonneg _) (by positivity)

theorem Bound.value (hp : Bound p n r) {x : ℤ} (hx : |x| ≤ 1) :
    |eval x p| ≤ (↑(n*r):ℤ) := by
  rw [eval_sum hp.degree]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : ∀ i ∈ range n, |p.coeff i * x^i| ≤ (r:ℤ) := by
    intro i _
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans (hp.small i)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hh

def endpoint (b n r : ℕ) (z x : ℤ) : ℤ :=
  (z + ↑(n*r)) % (↑b-x) - ↑(n*r)

theorem endpoint_spec {b : ℕ} (hb : 2*(n*r)+1 < b) (hp : Bound p n r)
    {x : ℤ} (hx : |x| ≤ 1) :
    endpoint b n r (eval (b:ℤ) p) x = eval x p := by
  have he : eval x p ≡ eval (b:ℤ) p [ZMOD (b:ℤ)-x] :=
    Int.modEq_iff_dvd.mpr (sub_dvd_eval_sub _ _ _)
  have he' := (he.add_right (↑(n*r):ℤ)).symm
  have ha := abs_le.mp (hp.value hx)
  have hb' := abs_le.mp hx
  unfold endpoint
  rw [show (eval (b:ℤ) p + ↑(n*r)) % ((b:ℤ) - x) =
    (eval x p + ↑(n*r)) % ((b:ℤ)-x) from he', Int.emod_eq_of_lt (by omega) (by omega)]
  omega

#print axioms Bound.mul
#print axioms Bound.deriv
#print axioms endpoint_spec
end PC3461.Evans.Pack
