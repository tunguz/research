import Turns.ReversalMomentAxis
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Two active axes, before division by j

Write n = j−1. One denominator supplies a series A with coefficients
choose(n+r,r) centralBinom(n+r). Dividing by n+1 gives an integer series B.
The product A B is therefore the contribution from both denominators with
the logarithmic divisor included. We establish the identity over ℤ first
to permit reduction even at indices divisible by three.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries

def axisNum (n r : ℕ) : ℕ := Nat.choose (n+r) r * Nat.centralBinom (n+r)

def axisDiv (n r : ℕ) : ℕ := Nat.choose (n+r+1) r * cat (n+r)

theorem axis_div_exact (n r : ℕ) : (n+1) * axisDiv n r = axisNum n r := by
  have hc := Nat.choose_mul_succ_eq (n+r) r
  rw [show n+r+1-r = n+1 by omega] at hc
  rw [axisDiv, axisNum, ← cat_mul, ← mul_assoc, mul_comm (n + 1), ← hc, mul_assoc]

theorem axis_next (n r : ℕ) :
    axisNum n (r+1) * (r+1) = 2*(2*(n+r)+1) * axisNum n r := by
  rw [axisNum, axisNum, ← add_assoc, mul_right_comm, ← Nat.add_one_mul_choose_eq,
    mul_comm (n+r+1), mul_assoc, Nat.succ_mul_centralBinom_succ]
  ring

def axisA (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (fun r => (axisNum n r : R))

def axisB (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk (fun r => (axisDiv n r : R))

theorem axis_exact (R : Type*) [CommRing R] (n : ℕ) :
    C ((n : R) + 1) * axisB R n = axisA R n := by
  ext r
  rw [coeff_C_mul, axisB, axisA, coeff_mk, coeff_mk, ← Nat.cast_succ, ← Nat.cast_mul,
    axis_div_exact]

private theorem x_derivative (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = coeff n f * n := by
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, Nat.cast_zero, mul_zero]
  | succ n =>
    rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ]

theorem axis_ode (n : ℕ) :
    (1-4*X) * d⁄dX (axisA ℤ n) = C (2*(2*(n:ℤ)+1)) * axisA ℤ n := by
  ext r
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_derivative,
    ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 4, coeff_C_mul, x_derivative, coeff_C_mul,
    axisA, coeff_mk, coeff_mk]
  have hc := congrArg (Nat.cast : ℕ → ℤ) (axis_next n r)
  push_cast at hc
  linear_combination hc

private theorem axis_deriv (n : ℕ) :
    d⁄dX ((1-4*X)^(2*n+1) * (axisA ℤ n)^2) = 0 := by
  have hd : d⁄dX (1-4*X : ℤ⟦X⟧) = -4 := by
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_X, smul_eq_mul,
      smul_eq_mul, mul_one, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 4, derivative_C,
      map_ofNat, mul_zero, add_zero, zero_sub]
  have ho := axis_ode n
  rw [map_mul, map_add, map_mul, map_natCast, map_one, map_ofNat] at ho
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow, derivative_pow,
    Nat.add_sub_cancel, hd, pow_succ (1-4*X : ℤ⟦X⟧)]
  push_cast
  norm_num
  linear_combination 2*(1-4*X)^(2*n)*(axisA ℤ n) * ho

theorem axis_squared (n : ℕ) :
    (1-4*X)^(2*n+1) * (axisA ℤ n)^2 = C ((Nat.centralBinom n : ℤ)^2) := by
  apply derivative.ext (by rw [axis_deriv, derivative_C])
  rw [map_mul, map_pow, map_pow, map_sub, map_one, map_mul, constantCoeff_X,
    mul_zero, sub_zero, one_pow, one_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply,
    axisA, coeff_mk, axisNum, Nat.choose_zero_right, one_mul, add_zero]

private theorem axis_pair_int (n : ℕ) :
    (1-4*X)^(2*n+1) * (axisA ℤ n * axisB ℤ n) = C (pairNum n : ℤ) := by
  have h : C ((n : ℤ)+1) ≠ (0 : ℤ⟦X⟧) := by
    exact (map_ne_zero_iff C C_injective).mpr (by positivity)
  apply mul_left_cancel₀ h
  have hN : ((n:ℤ)+1) * (pairNum n : ℤ) = (Nat.centralBinom n : ℤ)^2 := by
    rw [← Nat.cast_succ, ← Nat.cast_mul, pairNum, mul_left_comm, cat_mul, sq, Nat.cast_mul]
  rw [← map_mul, hN, ← axis_squared, sq (axisA ℤ n), mul_left_comm, mul_left_comm (C _),
    axis_exact]

variable {R : Type*} [CommRing R]

/-- Denominator summation before reduction, including the logarithmic divisor. -/
theorem axis_pair (n : ℕ) :
    (1-4*X)^(2*n+1) * (axisA R n * axisB R n) = C (pairNum n : R) := by
  let f := Int.castRingHom R
  have hA : PowerSeries.map f (axisA ℤ n) = axisA R n := by
    ext r
    rw [coeff_map, axisA, axisA, coeff_mk, coeff_mk, map_natCast]
  have hB : PowerSeries.map f (axisB ℤ n) = axisB R n := by
    ext r
    rw [coeff_map, axisB, axisB, coeff_mk, coeff_mk, map_natCast]
  have h := congrArg (PowerSeries.map f) (axis_pair_int n)
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_X, map_pow, map_C, map_natCast,
    hA, hB] using h

theorem axis_pair_subst (n : ℕ) {a W : R⟦X⟧} (ha : constantCoeff a = 0)
    (hw : (1-4*a) * W = 1) :
    (axisA R n).subst a * (axisB R n).subst a = C (pairNum n : R) * W^(2*n+1) := by
  have hs := HasSubst.of_constantCoeff_zero' ha
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom hs
  have hco : ⇑σ = subst (R := R) a := coe_substAlgHom hs
  have hx : σ X = a := substAlgHom_X hs
  have hc (u : R) : σ (C u) = C u := by rw [hco, subst_C]; rfl
  have h := congrArg σ (axis_pair (R := R) n)
  rw [map_mul, map_pow, map_sub, map_one, map_mul, map_ofNat, hx, map_mul, hc, hco] at h
  rw [← h, mul_right_comm, ← mul_pow, hw, one_pow, one_mul]

private theorem subst_initial {T : R⟦X⟧} (hT : constantCoeff T = 0)
    (D f : R⟦X⟧) (k : ℕ) :
    coeff k (D * ((X*f).subst T)) =
    ∑ n ∈ Finset.range k, coeff k (D * (C (coeff n f)) * T^(n+1)) := by
  let u := ∑ n ∈ Finset.range k, C (coeff n f) * X^n
  have hu : X^k ∣ f - u := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    rw [map_sub, sub_eq_zero]
    simp only [u, map_sum, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, ite_eq_left hm]
  have hs := HasSubst.of_constantCoeff_zero' hT
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom hs
  have hco : ⇑σ = subst (R := R) T := coe_substAlgHom hs
  have hx : σ X = T := substAlgHom_X hs
  have hc (a : R) : σ (C a) = C a := by rw [hco, subst_C]; rfl
  have hd : X^(k+1) ∣ D * σ (X*f) - D * σ (X*u) := by
    rw [← mul_sub, ← map_sub, ← mul_sub, map_mul, hx]
    apply dvd_mul_of_dvd_right
    rw [pow_succ']
    apply mul_dvd_mul (X_dvd_iff.mpr hT)
    have he := map_dvd σ hu
    rw [map_pow, hx] at he
    exact dvd_trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hT) _) he
  have h := X_pow_dvd_iff.mp hd k (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [← hco, h, map_mul σ, hx]
  simp only [u, map_sum, map_mul σ, map_pow σ, hc, hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_succ]
  apply congrArg (coeff k)
  ring

/-- Compression of the coefficientwise sum over all positive j to the pair
series. The displayed sum uses j=n+1. Its terms with j>k vanish since V
has zero constant coefficient. -/
theorem pair_coeff {a W V : R⟦X⟧} (ha : constantCoeff a = 0)
    (hw : (1-4*a) * W = 1) (hv : constantCoeff V = 0) (k : ℕ) :
    coeff k ((1-4*a) * ((X*pairTail R).subst ((V*W)^2))) =
    ∑ n ∈ Finset.range k, coeff k
      (V^(2*(n+1)) * (axisA R n).subst a * (axisB R n).subst a) := by
  rw [subst_initial (by simp [hv])]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_assoc (V^_), axis_pair_subst _ ha hw, pairTail, coeff_mk,
    ← pow_mul, mul_pow, show 2*(n+1) = 2*n+1+1 by omega, pow_succ W]
  have he {x y z w : R⟦X⟧} (h : x*w=1) (v : R⟦X⟧) :
      x*y*(v*(z*w)) = v*(y*z) := by
    calc
      _ = (x*w) * (v*(y*z)) := by ring
      _ = _ := by rw [h, one_mul]
  exact congrArg (coeff k) (he hw _)

/-- Explicit two-axis generating formula for arbitrary coefficient rings
of characteristic three. The unit in the conclusion has the normalization
needed by the three-moment elimination. -/
theorem pair_series [CharP R 3] {a V : R⟦X⟧} (ha : constantCoeff a = 0)
    (hv : constantCoeff V = 0) :
    let D := 1 - 4 * a
    ∃ G : R⟦X⟧, constantCoeff G = 1 ∧ (D^2+V^2) * G^2 = 1 ∧
      ∀ k : ℕ, coeff k (V^2 * (D^2-V^2) * G^3) =
        ∑ n ∈ Finset.range k, coeff k
          (V^(2*(n+1)) * (axisA R n).subst a * (axisB R n).subst a) := by
  have hd : constantCoeff (1-4*a) = 1 := by rw [map_sub, map_one, map_mul, ha, mul_zero, sub_zero]
  have hu := isUnit_iff_constantCoeff.mpr (hd.symm ▸ isUnit_one : IsUnit (constantCoeff (1-4*a)))
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  obtain ⟨g,hg,hf,he⟩ := pair_substitution _ _ V hd hw hv
  refine ⟨g,hg,hf,fun k => ?_⟩
  rw [← he]
  exact pair_coeff ha hw hv k

end Turns.ReversalMoment
