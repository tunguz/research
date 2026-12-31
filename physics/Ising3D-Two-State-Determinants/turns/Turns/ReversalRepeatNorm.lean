import Turns.ReversalPolesWeighted
import Turns.ReversalWalkTensorMap
import Turns.LaurentNormLaw

/-! # Integral norm coefficients of the six-variable repeated chart -/

noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open PowerSeries Repeated

variable {R S : Type*} [CommRing R] [CommRing S]

def normPoint (v : R) (x : Fin 6 → R) :=
  LaurentNorm.normSeries (ReversalTensor.series (input v 0 x))

theorem map_normPoint (f : R →+* S) (v : R) (x : Fin 6 → R) :
    PowerSeries.map f (normPoint v x) = normPoint (f v) (f ∘ x) := by
  rw [normPoint,LaurentNorm.map_normSeries,LaurentNorm.change,ReversalTensor.map_series,
    map_input,map_zero]
  rfl

def normIntegral (v : R) (n : ℕ) : NormRow R :=
  coeff (2*n) (normPoint (MvPolynomial.C v) MvPolynomial.X)

theorem map_normIntegral (f : R →+* S) (v : R) (n : ℕ) :
    MvPolynomial.map f (normIntegral v n) = normIntegral (f v) n := by
  rw [normIntegral,← coeff_map,map_normPoint,normIntegral,MvPolynomial.map_C]
  simp only [Function.comp_def,MvPolynomial.map_X]

def N (K : Type*) [Field K] := normIntegral (2 : K)⁻¹

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

set_option maxHeartbeats 900000 in
theorem N_integral (h₃ : ‖(3:K)‖ < 1) (n : ℕ) (d : Fin 6 →₀ ℕ) :
    ‖(N K n).coeff d‖ ≤ 1 := by
  let v : integers K := ⟨(2:K)⁻¹, show ‖(2:K)⁻¹‖ ≤ 1 by rw [norm_inv, Leading.norm_two h₃]; simp⟩
  have he : N K n = MvPolynomial.map (integers K).subtype (normIntegral v n) :=
    (map_normIntegral (integers K).subtype v n).symm
  rw [he,MvPolynomial.coeff_map]
  exact ((normIntegral v n).coeff d).property

def halve (A : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (2*n) A

@[simp] theorem coeff_halve (A : R⟦X⟧) (n : ℕ) : coeff n (halve A) = coeff (2*n) A := coeff_mk _ _

open Finset in
theorem halve_mul {V : R⟦X⟧} (hv : ∀ k, coeff (2*k+1) V = 0) (A : R⟦X⟧) :
    halve (V*A) = halve V * halve A := by
  ext1 n
  rw [coeff_halve, coeff_mul, coeff_mul]
  rw [← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 % 2 = 0)]
  · refine sum_bij' (fun x _ => (x.1 / 2, x.2 / 2)) (fun x _ => (2 * x.1, 2 * x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hab
      simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [HasAntidiagonal.mem_antidiagonal, mem_filter, Prod.mk.injEq] at *
      omega
    · rintro ⟨a,b⟩ _
      simp
    · rintro ⟨a,b⟩ hab
      simp only [HasAntidiagonal.mem_antidiagonal, mem_filter] at hab
      simp only [coeff_halve, show 2*(a/2) = a by omega, show 2*(b/2) = b by omega]
  · rintro ⟨a,b⟩ _ hn
    by_contra h
    have he : a = 2 * (a/2) + 1 := by simp only at h; omega
    exact hn (by rw [he]; simp [hv])

variable [CharZero K]

omit [IsUltrametricDist K] in
theorem halve_derivative {V A : K⟦X⟧} (hv : ∀ k, coeff (2*k+1) V = 0)
    (h : V*A = X * derivative A) :
    (C 2⁻¹ * halve V) * halve A = X * derivative (halve A) := by
  rw [mul_assoc,← halve_mul hv A,h]
  ext1 n
  rw [coeff_C_mul, coeff_halve,Ising3D.coeff_X_mul_derivative,
    Ising3D.coeff_X_mul_derivative,coeff_halve,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Turns.Reversal.Poles.RepeatWalk
