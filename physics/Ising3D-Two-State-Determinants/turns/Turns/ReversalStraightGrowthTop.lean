import Turns.ReversalStraightGrowthTaylor

/-! # Leading Laurent coefficients as a multiplicative operation -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial PowerSeries
open Finset

variable {K : Type*} [CommRing K] {x y : K[T;T⁻¹]} {m n : ℕ}

def head (n : ℕ) (x : K[T;T⁻¹]) := (-1 : K)^n * x.coeff n

theorem head_zero (n : ℕ) : head n (0 : K[T;T⁻¹]) = 0 := by
  rw [head,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_zero]

theorem head_add (n : ℕ) (x y : K[T;T⁻¹]) : head n (x+y) = head n x + head n y := by
  simp only [head,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]

theorem head_sub (n : ℕ) (x y : K[T;T⁻¹]) : head n (x-y) = head n x - head n y := by
  simp only [head,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,mul_sub]

theorem head_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → K[T;T⁻¹]) :
    head n (∑ i ∈ s, f i) = ∑ i ∈ s, head n (f i) := by
  simp only [head,AddMonoidAlgebra.coeff_sum,Finset.sum_apply',mul_sum]

theorem head_scale (n : ℕ) (x : K[T;T⁻¹]) (a : K) :
    head n (LaurentPolynomial.C a * x) = a * head n x := by
  have h : (LaurentPolynomial.C a * x).coeff (n:ℤ) = a*x.coeff (n:ℤ) :=
    AddMonoidAlgebra.coeff_single_zero_mul x a n
  rw [head,h,head,mul_left_comm]

theorem head_const (a : K) : head 0 (LaurentPolynomial.C a) = a := by
  rw [head,pow_zero,one_mul,Nat.cast_zero]
  exact Finsupp.single_eq_same

theorem head_Y : head 1 (Y K) = 1 := by
  rw [head,Y,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    Cut.one _ (by decide : (0:ℤ) < (↑(1:ℕ):ℤ)),Nat.cast_one]
  have h : (LaurentPolynomial.T 1 : K[T;T⁻¹]).coeff 1 = 1 := Finsupp.single_eq_same
  simp [h]

theorem Cut.head_zero {i : ℤ} (h : Cut i x) (h' : i < n) : head n x = 0 := by
  rw [head,h _ h',mul_zero]

theorem Cut.head_mul (h : Cut m x) (g : Cut n y) :
    head (m+n) (x*y) = head m x * head n y := by
  rw [head,head,head,Nat.cast_add,AddMonoidAlgebra.coeff_mul,pow_add,mul_mul_mul_comm
    ((-1:K)^m) (x.coeff _)]
  apply congrArg (((-1:K)^m * (-1:K)^n) * ·)
  unfold Finsupp.sum
  rw [sum_eq_single (m:ℤ)]
  · dsimp only
    rw [sum_eq_single (n:ℤ)]
    · simp
    · intro b _ hb
      exact ite_eq_right (by omega)
    · intro hb
      simp [Finsupp.notMem_support_iff.mp hb]
  · intro a ha hne
    have ha' := le_of_not_gt (fun h' => Finsupp.mem_support_iff.mp ha (h _ h'))
    refine sum_eq_zero fun b hb => ?_
    have hb' := le_of_not_gt (fun h' => Finsupp.mem_support_iff.mp hb (g _ h'))
    exact ite_eq_right (by omega)
  · intro ha
    simp [Finsupp.notMem_support_iff.mp ha]

theorem head_yp (n : ℕ) : head n (Y K ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero]; simpa using head_const (1:K)
  | succ n ih =>
    have hy : Cut (↑(1:ℕ)) (Y K) := by simpa using Cut.ycut (K:=K)
    rw [pow_succ,(Cut.yp n).head_mul hy,ih,head_Y,mul_one]

end Turns.Reversal.Straight.Infinity.Jet
