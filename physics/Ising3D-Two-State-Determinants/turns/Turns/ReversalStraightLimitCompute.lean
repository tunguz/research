import Turns.ReversalStraightLimitMoments
import Turns.ReversalStraightLimitGroup

/-! # Evaluation of the limiting determinant derivative

This file eliminates the moment inputs to the row calculation, including
the axis permutations. It works directly with the Laurent determinant
and does not use a table of pressure coefficients.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

theorem origin_shift (n k : ℕ) (c : A) (P : Series A) :
    origin (2*n) (shift c ^ k * P) =
    if k ≤ n then c^k * origin (2*(n-k)) P else 0 := by
  have he : shift c ^ k * P = X^(2*k) * (C (scalar c ^ k) * P) := by
    rw [shift,constantPhase,map_mul,map_C,map_pow,map_X,mul_pow,
      map_pow,scalar,← pow_mul,mul_comm _ (X^(2*k)),mul_assoc]
  rw [origin_def,he,coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk,ite_eq_left (by omega),Nat.mul_sub,coeff_C_mul,scalar_pow_ct,origin_def]
  rw [ite_eq_right hk,ite_eq_right (by omega)]; simp

theorem projected_coeff (P : Series A) (n : ℕ) :
    origin n P = coeff n (projected P) := by rw [projected,coeff_mk]

theorem inverse_product (r D : A) (i j : Fin 3) (hij : i ≠ j)
    (k a : ℕ) :
    projected (inverse r D i ^ (k+1) * inverse r D j ^ (a+1)) =
    expand 2 (by decide) (mk (axis (r^2) D (k+1)) * mk (axis (r^2) D (a+1))) := by
  rw [projected_mul (inverse_support _ _ _ _) (fun n => inverse_support r D j a n i hij.symm),
    inverse_projected,inverse_projected,map_mul]

theorem inverse_triple (r D : A) (i j l : Fin 3) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (k a b : ℕ) :
    projected (inverse r D i ^ (k+1) * inverse r D j ^ (a+1) * inverse r D l ^ (b+1)) =
    expand 2 (by decide) (mk (axis (r^2) D (k+1)) *
      (mk (axis (r^2) D (a+1)) * mk (axis (r^2) D (b+1)))) := by
  rw [mul_assoc,projected_mul (inverse_support _ _ _ _) (Avoid.series_mul
    (fun n => inverse_support r D j a n i hij.symm)
    (fun n => inverse_support r D l b n i hil.symm)),inverse_projected,
    inverse_product _ _ _ _ hjl,map_mul,map_mul,map_mul]

theorem alpha_pair (r D c : A) (n : ℕ) (i j : Fin 3) (hij : i ≠ j)
    (k : ℕ) (hk : 1 ≤ k) :
    origin (2*n) (alpha r D c i ^ k * alpha r D c j ^ k) = pair (r^2) D c k n := by
  rw [alpha,alpha,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,← two_mul,origin_shift,pair]
  split
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [projected_coeff,inverse_product _ _ _ _ hij,coeff_expand_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
  rfl

theorem alpha_triple (r D c : A) (n : ℕ) (i j l : Fin 3)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (k a b : ℕ)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    origin (2*n) (alpha r D c i ^ k * alpha r D c j ^ a * alpha r D c l ^ b) =
      triple (r^2) D c k a b n := by
  have he : alpha r D c i ^ k * alpha r D c j ^ a * alpha r D c l ^ b =
      shift c ^ (k+a+b) * (inverse r D i ^ k * inverse r D j ^ a * inverse r D l ^ b) := by
    simp only [alpha,mul_pow,pow_add]
    ring
  rw [he,origin_shift,triple]
  dsimp only
  split
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [projected_coeff,inverse_triple _ _ _ _ _ hij hjl hil,coeff_expand_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_mk,Finset.mul_sum,mul_assoc]
  rfl

theorem euler_L (r D : A) (i : Fin 3) :
    X * logarithmic (L r D i) = 1 + (shift (r^2+D) - 1) * inverse r D i := by
  have he : X * derivative (L r D i) = L r D i + shift (r^2+D) - 1 := by
    rw [expand_L,shift,constantPhase,map_mul,map_C,map_pow,map_X,map_add,map_sub,
      derivative_one, Derivation.leibniz,Derivation.leibniz,derivative_pow]
    norm_num [smul_eq_mul]
    ring
  apply (isUnit_iff_constantCoeff.mpr ((L_one r D i).symm ▸ isUnit_one) :
    IsUnit (L r D i)).mul_right_cancel
  rw [mul_assoc,← dlog (L_one _ _ _),he,add_mul,one_mul,mul_assoc,inverse,
    invOfUnit_mul _ _ (L_one _ _ _),mul_one]
  ring

theorem single_coeff (r D : A) (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) :
    coeff (2*n) (V (L r D i)) = single (r^2) D n := by
  have hm (m : ℕ) : origin (2*m) (inverse r D i) = axis (r^2) D 1 m := by
    simpa only [zero_add,pow_one] using inverse_even r D i 0 m
  have h0 : origin (2*n) (1 : Series A) = 0 := by
    rw [origin_def,coeff_one,ite_eq_right (by omega)]
    simp
  rw [coeff_V,euler_L,map_add,h0,zero_add,sub_mul,one_mul,map_sub,
    ← pow_one (shift (r^2+D)),origin_shift,ite_eq_left hn,pow_one,hm,hm,single]

theorem moments (r D c : A) (n : ℕ) (hn : 1 ≤ n) : Moments r D c n :=
  ⟨fun i => single_coeff r D i n hn,
    fun i j hij k hk _ => alpha_pair r D c n i j hij k hk,
    fun i j l hij hjl hil k a b hk _ ha _ hb _ =>
      alpha_triple r D c n i j l hij hjl hil k a b hk ha hb⟩

theorem LimitNorm.sixDerivative_eq [IsDomain A] [CharZero A] {r D c : A} {N H : A⟦X⟧}
    (h : LimitNorm r D c N) (hN : constantCoeff N = 1)
    (hH : H * N = X * PowerSeries.derivative N) (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 6) :
    coeff (2*n) H = sixDerivative (r^2) D c n :=
  h.row hN hH hu (moments _ _ _ _ hl) (moments _ _ _ _ hl) (single_coeff _ _ _ _ hl)

end Turns.Reversal.Straight.Boundary
