import Turns.ReversalStraightLimitInverse

/-! # Binomial phase moments for every multiplicity and every order -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

theorem scalar_pow_ct (a : A) (m : ℕ) (p : Laurent A) :
    (scalar a ^ m * p).coeff 0 = a^m * p.coeff 0 := by
  rw [scalar,← map_pow]
  change (AddMonoidAlgebra.single 0 (a^m) * p).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

theorem inverse_origin (r D : A) (i : Fin 3) (k n : ℕ) :
    origin n (inverse r D i ^ (k+1)) =
    ∑ m ∈ Finset.range (n+1), (↑((k+m).choose k) : A) *
      ((-(r^2+D))^(n-m) * ((phase r i ^ (m-(n-m))).coeff 0 * (m.choose (n-m) : A))) := by
  rw [origin_def,inverse_coeff,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_natCast_mul,scalar_pow_ct,AddMonoidAlgebra.coeff_mul_natCast]

theorem inverse_odd (r D : A) (i : Fin 3) (k n : ℕ) (hn : ¬ 2 ∣ n) :
    origin n (inverse r D i ^ (k+1)) = 0 := by
  rw [inverse_origin]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  by_cases h : m < n-m
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,mul_zero,mul_zero]
  rw [phase_zero,ite_eq_right (by omega),zero_mul,mul_zero,mul_zero]

private theorem choose_product (k n m : ℕ) (hm : m ≤ n) :
    (k+(n+m)).choose k * (n+m).choose (n-m) =
      (k+2*m).choose (2*m) * (k+m+n).choose (n-m) := by
  have he := Nat.choose_mul (n := k+(n+m)) (k := n+m) (s := n-m) (by omega)
  rw [← Nat.choose_symm (show k ≤ k+(n+m) by omega),
    show k+(n+m)-k = n+m by omega,he,
    show k+(n+m)-(n-m)=k+2*m by omega,show n+m-(n-m)=2*m by omega,
    show k+(n+m)=k+m+n by omega,mul_comm]

theorem inverse_even (r D : A) (i : Fin 3) (k n : ℕ) :
    origin (2*n) (inverse r D i ^ (k+1)) = axis (r^2) D (k+1) n := by
  rw [inverse_origin,show 2*n+1 = n + (n+1) by omega,Finset.sum_range_add]
  have hz : (∑ m ∈ Finset.range n, (↑((k+m).choose k) : A) *
      ((-(r^2+D))^(2*n-m) *
      ((phase r i ^ (m-(2*n-m))).coeff 0 * (m.choose (2*n-m) : A)))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*n-m),Nat.cast_zero,
      mul_zero,mul_zero,mul_zero]
  rw [hz,zero_add,axis]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [show 2*n-(n+m)=n-m by omega,show n+m-(n-m)=2*m by omega,
    phase_zero,ite_eq_left (dvd_mul_right 2 m),Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    pow_mul,show k+1+2*m-1=k+2*m by omega,show k+1+m+n-1=k+m+n by omega]
  have he := congrArg (Nat.cast (R := A)) (choose_product k n m (by omega))
  simp only [Nat.cast_mul] at he ⊢
  linear_combination (-(r^2+D))^(n-m) * (r^2)^m * ((2*m).choose m : A) * he

/-- The entire phase-averaged inverse as a series in X². -/
theorem inverse_projected (r D : A) (i : Fin 3) (k : ℕ) :
    projected (inverse r D i ^ (k+1)) =
      expand 2 (by decide) (mk (axis (r^2) D (k+1))) := by
  ext n
  rw [projected,coeff_mk]
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [coeff_expand_mul,coeff_mk,inverse_even]
  rw [coeff_expand_of_not_dvd _ _ _ hn,inverse_odd _ _ _ _ _ hn]

end Turns.Reversal.Straight.Boundary
