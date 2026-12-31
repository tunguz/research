import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Divisibility of the pressure derivative by cubic symmetry

We represent an integral series in three variables by its coefficient array.
Substitution of the same variable on all three axes is finite in each degree.
Cyclic symmetry is enough to identify the three weighted derivatives.
-/

namespace Turns.Euler

open PowerSeries Finset

/-- Exponent triples for monomials of total degree `n`. -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
    (fun e => e.1 + e.2.1 + e.2.2 = n)

@[simp] theorem mem_triples {n i j k : ℕ} : (i, j, k) ∈ triples n ↔ i + j + k = n := by
  simp only [triples, mem_filter, mem_product, mem_range]
  omega

/-- Coefficientwise specialization `A(t,t,t)`. -/
noncomputable def diagonal (A : ℕ → ℕ → ℕ → ℤ) : PowerSeries ℤ :=
  mk fun n => ∑ e ∈ triples n, A e.1 e.2.1 e.2.2

theorem coeff_diagonal (A : ℕ → ℕ → ℕ → ℤ) (n : ℕ) :
    coeff n (diagonal A) = ∑ e ∈ triples n, A e.1 e.2.1 e.2.2 :=
  coeff_mk _ _

@[simp] theorem constantCoeff_diagonal (A : ℕ → ℕ → ℕ → ℤ) :
    constantCoeff (diagonal A) = A 0 0 0 := by
  have h : triples 0 = {(0, 0, 0)} := by
    ext ⟨i, j, k⟩
    simp [and_assoc]
  rw [← coeff_zero_eq_constantCoeff, coeff_diagonal, h, sum_singleton]

theorem diagonal_rotate (A : ℕ → ℕ → ℕ → ℤ) :
    diagonal (fun i j k => A j k i) = diagonal A := by
  ext n
  rw [coeff_diagonal, coeff_diagonal]
  refine sum_bij' (fun e _ => (e.2.1, e.2.2, e.1))
    (fun e _ => (e.2.2, e.1, e.2.1)) ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · rintro ⟨i, j, k⟩ h
    simp only [mem_triples] at *
    omega
  · rintro ⟨i, j, k⟩ h
    simp only [mem_triples] at *
    omega

/-- Euler's operator after specialization is the sum of the three partial
Euler operators. -/
theorem X_derivative_diagonal (A : ℕ → ℕ → ℕ → ℤ) :
    X * derivative (diagonal A) =
      diagonal (fun i j k => A i j k * i) +
      diagonal (fun i j k => A i j k * j) +
      diagonal (fun i j k => A i j k * k) := by
  ext n
  have hd : coeff n (X * derivative (diagonal A)) = coeff n (diagonal A) * n := by
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
  rw [hd, map_add, map_add]
  simp only [coeff_diagonal, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨i, j, k⟩ h
  rw [← mem_triples.mp h, Nat.cast_add, Nat.cast_add, mul_add, mul_add]

/-- Cyclic symmetry makes the three contributions equal. -/
theorem X_derivative_diagonal_cyclic (A : ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ i j k, A i j k = A j k i) :
    X * derivative (diagonal A) = C 3 * diagonal (fun i j k => A i j k * i) := by
  have h₁ : diagonal (fun i j k => A i j k * j) = diagonal (fun i j k => A i j k * i) := by
    rw [← diagonal_rotate (fun i j k => A i j k * i)]
    exact congrArg diagonal (funext fun i => funext fun j => funext fun k => by rw [hc i j k])
  have h₂ : diagonal (fun i j k => A i j k * k) = diagonal (fun i j k => A i j k * j) := by
    rw [← diagonal_rotate (fun i j k => A i j k * j)]
    exact congrArg diagonal (funext fun i => funext fun j => funext fun k => by rw [hc i j k])
  rw [X_derivative_diagonal, h₂, h₁]
  ext n
  rw [map_add, map_add, coeff_C_mul]
  omega

/-- A series with constant coefficient one has a unique logarithmic
Euler derivative over its coefficient ring. -/
theorem existsUnique_logDerivative {R : Type*} [CommRing R] (Λ : PowerSeries R)
    (hΛ : constantCoeff Λ = 1) :
    ∃! V : PowerSeries R, V * Λ = X * derivative Λ := by
  have hu : IsUnit Λ := isUnit_iff_constantCoeff.mpr (hΛ.symm ▸ isUnit_one)
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have hV : (X * derivative Λ * g) * Λ = X * derivative Λ := by
    rw [mul_assoc, mul_comm g, hg, mul_one]
  exact ⟨_, hV, fun W hW => hu.mul_right_cancel (hW.trans hV.symm)⟩

/-- For a cyclically symmetric unit, even the logarithmic derivative divided
by three is a uniquely determined integral power series. -/
theorem existsUnique_third_logDerivative (A : ℕ → ℕ → ℕ → ℤ) (h0 : A 0 0 0 = 1)
    (hc : ∀ i j k, A i j k = A j k i) :
    ∃! H : PowerSeries ℤ, C 3 * H * diagonal A = X * derivative (diagonal A) := by
  have hu : IsUnit (diagonal A) := isUnit_iff_constantCoeff.mpr (by simp [h0])
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  let H := diagonal (fun i j k => A i j k * i) * g
  have hH : C 3 * H * diagonal A = X * derivative (diagonal A) := by
    unfold H
    rw [mul_assoc, mul_assoc, mul_comm g, hg, mul_one, X_derivative_diagonal_cyclic A hc]
  refine ⟨H, hH, fun K hK => ?_⟩
  ext n
  have he := congrArg (coeff n) (hu.mul_right_cancel (hK.trans hH.symm))
  rw [coeff_C_mul, coeff_C_mul] at he
  omega

/-- If `Λ(t) = A(t,t,t)` has constant term one, all coefficients of
`V = t Λ'(t)/Λ(t)` are multiples of three. -/
theorem three_dvd_logDerivative (A : ℕ → ℕ → ℕ → ℤ) (h0 : A 0 0 0 = 1)
    (hc : ∀ i j k, A i j k = A j k i) (V : PowerSeries ℤ)
    (hv : V * diagonal A = X * derivative (diagonal A)) (n : ℕ) :
    (3 : ℤ) ∣ coeff n V := by
  have hu : IsUnit (diagonal A) := isUnit_iff_constantCoeff.mpr (by simp [h0])
  obtain ⟨H, hH⟩ := (existsUnique_third_logDerivative A h0 hc).exists
  rw [hu.mul_right_cancel (hv.trans hH.symm), coeff_C_mul]
  exact dvd_mul_right _ _

end Turns.Euler
