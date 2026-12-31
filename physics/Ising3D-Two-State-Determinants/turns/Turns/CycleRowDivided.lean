import Turns.CycleRowDiv
import Turns.CycleRowModel
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Divisibility of the actual cyclic rooted trace polynomial

Work over a free quadratic extension of the integer polynomial ring.
Conjugation of the square root of −1 and cubing of the six variables
lift Frobenius at three. We compare the traces before dividing by six,
and then project to the real coordinate to do the cancellation.
-/

noncomputable section
namespace Turns.CycleRow
open MvPolynomial

private theorem cube_int (k : ℤ) : 3 ∣ k ^ 3 - k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n h =>
    obtain ⟨x,hx⟩ := h
    refine ⟨x + n^2 + n, ?_⟩
    linear_combination hx
  | pred n h =>
    obtain ⟨x,hx⟩ := h
    refine ⟨x - n^2 - n, ?_⟩
    linear_combination hx

variable {σ : Type*}

def polynomialLift : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
  eval₂Hom C (fun j => X j ^ 3)

theorem polynomialLift_congruent (p : MvPolynomial σ ℤ) :
    3 ∣ p ^ 3 - polynomialLift p := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [polynomialLift, eval₂Hom_C, ← map_pow, ← map_sub]
    have h := map_dvd (C : ℤ →+* MvPolynomial σ ℤ) (cube_int n)
    rwa [map_ofNat] at h
  | add p q hp hq => exact cube_lift_add hp hq
  | mul_X p j hp =>
    rw [mul_pow, map_mul, show polynomialLift (X j : MvPolynomial σ ℤ) = X j ^ 3 from
      eval₂Hom_X' _ _ _, ← sub_mul]
    exact dvd_mul_of_dvd_left hp _

abbrev Imaginary (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

variable {R : Type*} [CommRing R]

def imaginaryLift (φ : R →+* R) : Imaginary R →+* Imaginary R where
  toFun z := ⟨φ z.re, -φ z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp; ring

theorem imaginaryLift_congruent (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a)
    (p : Imaginary R) : 3 ∣ p ^ 3 - imaginaryLift φ p := by
  have h3 : algebraMap R (Imaginary R) 3 = 3 := by rw [map_ofNat]
  rw [← h3, QuadraticAlgebra.algebraMap_dvd_iff]
  obtain ⟨x,hx⟩ := hφ p.re
  obtain ⟨y,hy⟩ := hφ p.im
  refine ⟨⟨x-p.re*p.im^2,?_⟩, ⟨p.re^2*p.im-y,?_⟩⟩ <;>
    simp [imaginaryLift, pow_succ]
  · linear_combination hx
  · linear_combination -hy

theorem imaginary_six_divided [IsDomain R] [CharZero R]
    {a b : R} (T : Walk.Blocks (Imaginary R))
    (φ : R →+* R) (hφ : ∀ r, 3 ∣ r^3 - φ r)
    (ha : Walk.moment T 18 = 6 * algebraMap R (Imaginary R) a)
    (hb : Walk.moment T 6 = 6 * algebraMap R (Imaginary R) b) :
    (3 : R) ∣ a - b ^ 3 := by
  have h := six_divided (imaginaryLift φ) (imaginaryLift_congruent φ hφ) T ha hb
  have hh (r : R) (hd : 9 ∣ 6 * algebraMap R (Imaginary R) r) : 3 ∣ r := by
    have h9 : algebraMap R (Imaginary R) 9 = 9 := by rw [map_ofNat]
    rw [← h9, QuadraticAlgebra.algebraMap_dvd_iff] at hd
    have he : 9 ∣ 6 * r := by
      have hc : algebraMap R (Imaginary R) 6 = 6 := by rw [map_ofNat]
      rw [← hc, ← map_mul, QuadraticAlgebra.algebraMap_re] at hd
      exact hd.1
    obtain ⟨s,hs⟩ := he
    refine ⟨r-s, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (3 : R) ≠ 0)
    linear_combination -hs
  rw [← map_pow, ← map_sub] at h
  exact hh _ h

private theorem T_extension (k : ℕ) :
    eval₂Hom (Int.castRingHom (Imaginary ZPoly))
      (fun j => algebraMap ZPoly (Imaginary ZPoly) (X j)) (T k) =
    algebraMap ZPoly (Imaginary ZPoly) (T k) := by
  apply DFunLike.congr_fun
  ext j : 1
  · exact Subsingleton.elim _ _
  · simp [eval₂Hom_X']

/-- Every integer coefficient of the numerator of the divided row is
divisible by three, independently of all finite table calculations. -/
theorem divided : (3 : MvPolynomial Residue.Var ℤ) ∣ (T 18 - T 6 ^ 3) := by
  let z := fun j => algebraMap ZPoly (Imaginary ZPoly) (X j)
  let i : Imaginary ZPoly := QuadraticAlgebra.omega
  have hi : i ^ 2 = -1 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  apply imaginary_six_divided (blocks z i 1 (z .d)) polynomialLift polynomialLift_congruent
  · rw [moment_row z i _ _ hi (one_mul _) 18, T_extension]
  · rw [moment_row z i _ _ hi (one_mul _) 6, T_extension]

end Turns.CycleRow
