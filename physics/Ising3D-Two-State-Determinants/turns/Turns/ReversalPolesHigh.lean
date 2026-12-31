import Turns.ReversalStraightGrowthTaylor

/-!
# Reading every polynomial coefficient at infinity from a Laurent numerator

The proper part at τ = 1 − Y stays proper under the Euler derivative.
Multiplication by Yᵏ can move some of it into the polynomial part, but
only in degrees strictly below k. The shift therefore works at every
nonnegative position, including the constant coefficient.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Finset
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K]

private theorem euler_at (x : K[T;T⁻¹]) (k : ℤ) :
    (euler x).coeff k = (k : K)*x.coeff k - (↑(k+1):K)*x.coeff (k+1) := by
  simp only [euler,mul_sub,← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_sum,Finset.sum_apply',AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,sum_sub_distrib]
  have h (j : ℤ) : j-1 = k ↔ j = k+1 := by omega
  simp only [h,sum_ite_eq']
  split_ifs with h₁ h₂ h₃
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h₂,mul_zero]
  · rw [Finsupp.notMem_support_iff.mp h₁,mul_zero]
  · rw [Finsupp.notMem_support_iff.mp h₁,Finsupp.notMem_support_iff.mp h₃,mul_zero,mul_zero]

theorem regular_euler (x : K[T;T⁻¹]) :
    regular (euler x) = euler (regular x) := by
  refine LaurentPolynomial.ext fun k => ?_
  rw [reg_coeff,euler_at,euler_at,reg_coeff,reg_coeff]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk,ite_eq_left hk,ite_eq_left (by omega : 0 ≤ k+1)]
  rw [ite_eq_right hk,ite_eq_right hk]
  by_cases he : k+1 = 0
  · simp [he]
  · rw [ite_eq_right (by omega : ¬0 ≤ k+1),mul_zero,mul_zero,sub_zero]

private theorem reg_sub (x y : K[T;T⁻¹]) : regular (x-y) = regular x - regular y := by
  rw [regular,regular,regular,map_sub,map_sub]

private theorem vanishing {x : K[T;T⁻¹]} {n : ℕ} (h : Cut (n:ℤ) x) (k : ℕ) (hk : n < k) :
    coeff k (Decay.expand (regular x)) = 0 := by
  rw [regular,Decay.expand_toLaurent,Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h₁ : (1-Polynomial.X : Polynomial K).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul h.trunc h₁)).trans_lt (by simpa using hk)

private theorem reg_product (x : K[T;T⁻¹]) (k : ℕ) :
    regular (regular x * Y K ^ k) = regular x * Y K ^ k := by
  let p : Polynomial K := 1-Polynomial.X
  have hy : Y K = p.toLaurent := by rw [Y,show p = 1-Polynomial.X from rfl,map_sub,map_one,Polynomial.toLaurent_X]
  unfold regular
  rw [hy,← map_pow,← map_mul,Polynomial.trunc_toLaurent]

theorem shifted_high (x : K[T;T⁻¹]) (n k : ℕ) :
    coeff (n+k) (Decay.expand (regular (x * Y K ^ k))) =
      coeff n (Decay.expand (regular x)) := by
  cases k with
  | zero => simp
  | succ k =>
    have cut : Cut (-1) (x-regular x) := by
      intro i hi
      rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,reg_coeff,ite_eq_left (by omega),sub_self]
    have hp := cut.mul (Cut.yp (k+1))
    rw [show (-1:ℤ)+(↑(k+1):ℤ) = k by omega] at hp
    have he := vanishing hp (n+(k+1)) (by omega)
    rw [sub_mul,reg_sub,reg_product,map_sub,map_sub,sub_eq_zero,
      map_mul,map_pow,expand_Y,coeff_mul_X_pow] at he
    exact he

variable [CharZero K] {d : Exp} {N : ℕ} {x : K[T;T⁻¹]} {f : Exp → K[T;T⁻¹]}

theorem Represents.shift (h : Represents d N x) (n : ℕ) :
    coeff n (Decay.expand (regular x)) =
      coeff (n + depth K d N) (Decay.expand (regular (divided K d N))) := by
  obtain ⟨b,hb⟩ := h
  rw [← shifted_high x n (depth K d N),hb,reg_sub,map_sub,map_sub]
  have ht : coeff (n + depth K d N) (Decay.expand (regular
      (∑ i ∈ range (depth K d N), LaurentPolynomial.C (b i) * Y K ^ i))) = 0 := by
    generalize depth K d N = k
    cases k with
    | zero => simp [regular]
    | succ k =>
      refine vanishing (n:=k) (Cut.sum _ _ fun i hi => ?_) _ (by omega)
      rw [mem_range] at hi
      exact ((Cut.yp i).scale _).mono (by omega)
  rw [ht,sub_zero]

theorem Represents.twice (h : Represents d N (f d)) (n : ℕ) :
    2 * high f n d = (n:K)/3 *
      coeff (n+depth K d N) (Decay.expand (regular (numerator K d N))) := by
  rw [high,h.shift,divided,reg_scale,reg_sub,regular_euler,reg_scale,
    map_mul Decay.expand,map_sub Decay.expand,map_mul Decay.expand,expand_const,expand_const,coeff_C_mul,map_sub,coeff_C_mul,
    coeff_euler,Nat.cast_add]
  rw [show algebraMap ℚ K (1/6) = 1 / 6 by norm_num]
  ring

end Turns.Reversal.Straight.Infinity.Jet
