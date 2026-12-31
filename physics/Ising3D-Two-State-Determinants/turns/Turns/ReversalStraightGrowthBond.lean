import Turns.ReversalStraightNormProof
import Turns.ReversalStraightGrowthLogTransport

/-!
# Passing the signed top logarithm to the integral bond series

The logarithm coefficients are compared in the field, where every positive
integer is invertible. The comparison uses the energy as a polynomial
variable. After Euler differentiation its coefficients come from the
valuation ring, and coefficientwise injectivity gives the identity there.
-/
noncomputable section
namespace Turns.Reversal.Straight

open PowerSeries Poles
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]

theorem Boundary.signed_zero {A : Type*} [CommRing A]
    (r D E c : A) : coeff 0 (Boundary.signed r D E c) = 0 := by
  rw [← (Boundary.topNorm_spec r D E c).signed_eq,Boundary.euler,coeff_zero_eq_constantCoeff_apply,
    map_mul,constantCoeff_X,zero_mul]

namespace Infinity

private theorem top_zero : top 0 = {0} := by
  ext d
  rw [mem_top,Finset.mem_singleton,main,aux]
  constructor
  · intro h
    funext i
    fin_cases i <;> simp <;> omega
  · rintro rfl; simp

def topLog (F : Exp → K[T;T⁻¹]) (r D c : K) (n : ℕ) : Polynomial K :=
  ∑ d ∈ top n, Polynomial.C (6 * high F n d / n) * mon (D/2) c (r^2) d

private theorem scalar_identity (u : K) (n : ℕ) (hn : 0 < n) :
    (6 : Polynomial K) * Polynomial.C (2*u) =
      (2*n : Polynomial K) * Polynomial.C (6*u/n) := by
  have hh : (6 : K) * (2*u) = 2*n * (6*u/n) := by
    have hn' : (n:K) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  simpa only [map_mul Polynomial.C,map_ofNat,map_natCast] using congrArg Polynomial.C hh

theorem face_log (F : Exp → K[T;T⁻¹]) (r D c : K) (n : ℕ) (hn : 0 < n) :
    6 * face (D/2) c (r^2) (fun n d => 2*high F n d) n =
    (2*n : Polynomial K) * topLog F r D c n := by
  rw [face,topLog,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [← mul_assoc,scalar_identity _ n hn,mul_assoc]

theorem signed_of_topLog (F : Exp → K[T;T⁻¹]) (h₀ : F 0 = 0) (r D c : K)
    (hs : ∀ n : ℕ, 0 < n → (2*n : Polynomial K) * topLog F r D c n =
      coeff (2*n) (Boundary.signed (Polynomial.C r) (Polynomial.C D)
        Polynomial.X (Polynomial.C c))) :
    6 * bonds (D/2) c (r^2) (fun n d => 2*high F n d) =
      Boundary.signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) := by
  ext1 j
  rw [coeff_ofNat_mul,bonds]
  by_cases hj : 2 ∣ j
  · obtain ⟨n,rfl⟩ := hj
    rw [coeff_expand_mul,coeff_mk]
    rcases n.eq_zero_or_pos with hz | hn
    · rw [hz,Nat.mul_zero,face,top_zero,Finset.sum_singleton,
        Boundary.signed_zero]
      simp [high,regular,h₀]
    rw [face_log _ _ _ _ _ hn,hs _ hn]
  rw [coeff_expand_of_not_dvd _ _ _ hj,mul_zero,Boundary.signed_six,
    coeff_ofNat_mul,Boundary.dividedEuler_odd hj,mul_zero]

theorem Jet.signs (F : Exp → K[T;T⁻¹]) (h₀ : F 0 = 0)
    (hs : ∀ (r D c : K) (n : ℕ), 0 < n →
      (2*n : Polynomial K) * topLog F r D c n =
      coeff (2*n) (Boundary.signed (Polynomial.C r) (Polynomial.C D)
        Polynomial.X (Polynomial.C c))) :
    ∀ r D c : K, 6 * bonds (D/2) c (r^2) (fun n d => 2*high F n d) =
      Boundary.signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) :=
  fun r D c => signed_of_topLog F h₀ r D c (hs r D c)

variable [IsUltrametricDist K] {Q : ℚ} {v : Point K} {P : Exp → ℕ → K} {y : K}

theorem signedRows_of_signs (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1)
    (hs : ∀ r D c : K,
      6 * bonds (D/2) c (r^2) (fun n d => 2*high a.F n d) =
        Boundary.signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c)) :
    SignedRows a hy hg p h₃ := by
  intro r hr
  apply Jet.signed_lift a hy hg p h₃ r
  intro n
  have h := congrArg (coeff (2*n)) (hs r p.D p.C)
  have he : (r:K)^2 = (p.R:K) := by
    simpa only [map_pow,ValuationSubring.subtype_apply] using congrArg (integers K).subtype hr
  rw [coeff_ofNat_mul,bonds,coeff_expand_mul,coeff_mk,he] at h
  exact h

end Infinity
end Turns.Reversal.Straight
