import Turns.CycleTraceAxis
import Mathlib.Tactic.Ring

/-!
# Single-axis constant term as an actual Taylor expansion

For independent formal variables p and q, project onto p^j q^j = X^j.
This is the phase constant term after p=t z and q=t/z. A two-index
Pascal recurrence replaces differentiation and uses no divisibility
assumptions on the coefficient ring.
-/

noncomputable section
namespace Turns.Leading
open PowerSeries
open scoped LaurentPolynomial Polynomial
variable (R : Type*) [CommRing R]

/-- Diagonal projection of a product of two one-variable power series. -/
def axisDiagonal (u v : R⟦X⟧) : R⟦X⟧ :=
  mk fun j => coeff j u * coeff j v

/-- The diagonal of two geometric powers with exponents a+1 and b+1. -/
def axisGeom (a b : ℕ) : R⟦X⟧ :=
  mk fun j => ((a+j).choose a : R) * ((b+j).choose b : R)

/-- The expected numerator. Its coefficients vanish above min(a,b). -/
def axisNum (a b : ℕ) : R⟦X⟧ :=
  mk fun j => (a.choose j : R) * (b.choose j : R)

private theorem axisGeom_step (a b : ℕ) :
    (1-X) * axisGeom R (a+1) (b+1) =
      axisGeom R a (b+1) + axisGeom R (a+1) b - axisGeom R a b := by
  apply PowerSeries.ext
  intro j
  rw [sub_mul, one_mul, map_sub, map_sub, map_add]
  cases j with
  | zero =>
    simp only [axisGeom, coeff_mk, add_zero, Nat.choose_self, Nat.cast_one]
    simp
  | succ j =>
    rw [coeff_succ_X_mul]
    simp only [axisGeom, coeff_mk, Nat.add_succ]
    rw [Nat.choose_succ_succ (a+1+j) a, Nat.choose_succ_succ (b+1+j) b]
    rw [show a + 1 + j = (a + j).succ by omega, show b + 1 + j = (b + j).succ by omega]
    push_cast
    ring

private theorem axisNum_step (a b : ℕ) :
    axisNum R (a+1) (b+1) =
      axisNum R a (b+1) + axisNum R (a+1) b - (1-X) * axisNum R a b := by
  apply PowerSeries.ext
  intro j
  rw [sub_mul, one_mul, map_sub, map_sub, map_add]
  cases j with
  | zero =>
    simp only [axisNum, coeff_mk, Nat.choose_zero_right, Nat.cast_one]
    simp
  | succ j =>
    rw [coeff_succ_X_mul]
    simp only [axisNum, coeff_mk, Nat.choose_succ_succ, Nat.cast_add]
    ring

theorem axisGeom_eq (a b : ℕ) :
    axisGeom R a b * (1-X)^(a+b+1) = axisNum R a b := by
  induction a generalizing b with
  | zero =>
    have h : axisGeom R 0 b = mk (fun j => ((b+j).choose b : R)) := by
      ext; simp [axisGeom]
    rw [h, zero_add, mk_add_choose_mul_one_sub_pow_eq_one]
    ext j; cases j <;> simp [axisNum]
  | succ a ia =>
    induction b with
    | zero =>
      have h : axisGeom R (a+1) 0 = mk (fun j => ((a+1+j).choose (a+1) : R)) := by
        ext; simp [axisGeom]
      rw [h, add_zero, mk_add_choose_mul_one_sub_pow_eq_one]
      ext j; cases j <;> simp [axisNum]
    | succ b ib =>
      rw [axisNum_step, ← ia (b+1), ← ib, ← ia b, pow_succ, mul_comm _ (1 - X),
        ← mul_assoc, mul_comm (axisGeom _ _ _) (1-X), axisGeom_step, sub_mul, add_mul]
      rw [show a+1+(b+1) = a+(b+1)+1 by omega, show a+1+b+1 = a+(b+1)+1 by omega,
        show a+(b+1)+1 = a+b+1+1 by omega, pow_succ]
      ring


theorem axisNum_diag (a : ℕ) : axisNum R a a = ↑(axisPoly R a) := by
  refine PowerSeries.ext fun j => ?_
  rw [axisNum, coeff_mk, Polynomial.coeff_coe, axisPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rw [sq]
  · rw [Nat.choose_eq_zero_of_lt (show a < j by omega), Nat.cast_zero, zero_mul]

theorem coeff_one_sub_pow_axis (a j : ℕ) :
    coeff j ((1-X : R⟦X⟧)^a) = (-1 : R)^j * (a.choose j : R) := by
  induction a generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    cases j <;> simp
  | succ a ih =>
    rw [pow_succ', sub_mul, one_mul, map_sub, ih]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_succ_X_mul, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem axisDiagonal_pos (a : ℕ) :
    axisDiagonal R ((1-X)^a) ((1-X)^a) = ↑(axisPoly R a) := by
  rw [← axisNum_diag]
  refine PowerSeries.ext fun j => ?_
  rw [axisDiagonal, coeff_mk, coeff_one_sub_pow_axis, axisNum, coeff_mk, mul_mul_mul_comm,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem axisDiagonal_neg (a : ℕ) :
    axisDiagonal R ((Decay.tauUnit R ^ (-(↑(a+1 : ℕ) : ℤ))).val)
      ((Decay.tauUnit R ^ (-(↑(a+1 : ℕ) : ℤ))).val) * (1-X : R⟦X⟧)^(a+a+1) = (axisPoly R a : R⟦X⟧) := by
  have h : (Decay.tauUnit R ^ (-(↑(a+1 : ℕ) : ℤ))).val =
      mk (fun j => ((a+j).choose a : R)) := by
    apply ((Decay.tauUnit R ^ (a+1)).isUnit).mul_right_cancel
    rw [zpow_neg, zpow_natCast, Units.inv_mul]
    exact (mk_add_choose_mul_one_sub_pow_eq_one R a).symm
  rw [h, ← axisNum_diag]
  convert axisGeom_eq R a a using 2
  ext; simp [axisDiagonal, axisGeom]


/-- Extract the phase constant term of τ^s Δ^(m−n) using the two signs. -/
def pairedAxes (s n m : ℕ) : R⟦X⟧ :=
  (1-X)^s * axisDiagonal R (Decay.tauUnit R ^ ((m : ℤ) - n)).val
    (Decay.tauUnit R ^ ((m : ℤ) - n)).val

theorem expand_axisCT (n m : ℕ) :
    Decay.expand (axisCT R n m) = pairedAxes R n n m := by
  rw [axisCT, pairedAxes]
  split
  · rename_i h
    rw [← Int.ofNat_sub h, zpow_natCast, Units.val_pow_eq_pow_val, map_mul,
      Decay.expand_toLaurent, Decay.reflect_twice, Decay.expand, LaurentPolynomial.eval₂_T_n]
    change _ * (1-X : R⟦X⟧)^n = _ * axisDiagonal R ((1-X)^(m-n)) ((1-X)^(m-n))
    rw [axisDiagonal_pos, mul_comm]
  · rename_i h
    let a := n-m-1
    have hd : (m : ℤ) - n = -((↑(a+1 : ℕ) : ℤ)) := by dsimp [a]; omega
    have hd' : 2 * ((n-m : ℕ) : ℤ) - 1 = ↑(a+a+1 : ℕ) := by dsimp [a]; omega
    rw [hd, hd', LaurentPolynomial.T_sub, map_mul, map_mul, Decay.expand_toLaurent,
      Decay.reflect_twice, ← axisDiagonal_neg R a, Decay.expand,
      LaurentPolynomial.eval₂_T_n, LaurentPolynomial.eval₂_T_neg_n]
    change _ * (Decay.tauUnit R).val ^ (a+a+1) * _ = (Decay.tauUnit R).val^n * _
    rw [mul_mul_mul_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one, mul_comm]

end Turns.Leading
