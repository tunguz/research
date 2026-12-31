import Turns.ReversalMomentUpper
import Turns.ReversalMomentScale
import Turns.ReversalDecayMomentPoly

/-!
# Single-axis contribution one weight above the leading term

The field calculation uses the constant and linear coefficients of the
reflected numerator of the opposite-ray series. We first sum the rows
over j=n+1. Both logarithmic divisors disappear before reduction.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries Reversal.Poles
open Decay.Moment (numerator_polynomial reflected_zero reflected_one)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Numerator of the single-axis phase average, as a polynomial in τ. -/
def reflected (R : Type*) [CommRing R] (n : ℕ) :=
  (numerator_polynomial R n).comp (1 - Polynomial.X)

theorem reflected_constant (R : Type*) [CommRing R] (n : ℕ) :
    (reflected R n).coeff 0 = (Nat.centralBinom n : R) := by
  rw [reflected, reflected_zero, Nat.centralBinom_eq_two_mul_choose]

theorem reflected_linear (R : Type*) [CommRing R] (n : ℕ) :
    2 * (reflected R n).coeff 1 = -(n : R) * (Nat.centralBinom n : R) := by
  rw [reflected, reflected_one, Nat.centralBinom_eq_two_mul_choose]

theorem cat_coe (R : Type*) [CommRing R] (n : ℕ) :
    ((n : R)+1) * (cat n : R) = (Nat.centralBinom n : R) := by
  rw [← Nat.cast_succ, ← Nat.cast_mul, cat_mul]

variable {K : Type*} [Field K]

/-- U u n gives the projection of A₀^n η₃ at τ-degree u. Its support
in u is contained in {0,1,2}. In the first term of this row, any one of
the n+1 factors can supply η₃. -/
def singleRow (A : Inactive K) (U : ℕ → ℕ → K) (k n : ℕ) : K :=
  (if k ≤ 2*n+1 ∧ 2*n+1 ≤ k+2 then
    (reflected K n).coeff 0 / ((n:K)+1) * (((n:K)+1) * U (2*n+1-k) n) else 0) +
  (if k = 2*n then
    (reflected K n).coeff 1 / ((n:K)+1) * constantCoeff ((A^(n+1)).coeff 0) +
    (reflected K n).coeff 0 / ((n:K)+1) * PowerSeries.coeff 1 ((A^(n+1)).coeff 0)
  else 0)

def upperCT (p e : K) (v : K⟦X⟧) (U : ℕ → ℕ → K) (k : ℕ) : K :=
  ∑ᶠ n : ℕ, singleRow (rootA p e v) U k n

/-- An integral expression when h is an inverse of two. -/
def upperInt (A : Inactive R) (U : ℕ → ℕ → R) (h : R) (k : ℕ) : R :=
  let n := k/2
  if k%2 = 0 then
    (Nat.centralBinom n : R) * U 1 n +
    -(n:R) * (cat n : R) * h * constantCoeff ((A^(n+1)).coeff 0) +
    (cat n : R) * PowerSeries.coeff 1 ((A^(n+1)).coeff 0)
  else
    (Nat.centralBinom n : R) * U 0 n + (Nat.centralBinom (n+1) : R) * U 2 (n+1)

theorem single_support (A : Inactive K) (U : ℕ → ℕ → K) (k : ℕ) :
    (∑ᶠ n : ℕ, singleRow A U k n) =
      singleRow A U k (k/2) + singleRow A U k (k/2+1) := by
  rw [finsum_eq_sum_of_support_subset _ (s := {k/2, k/2+1}),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  apply hn
  rw [singleRow, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

variable [CharZero K]

theorem single_row_terms (K : Type*) [Field K] [CharZero K] (n : ℕ)
    {h : K} (hh : 2*h = 1) :
    (reflected K n).coeff 0 / ((n:K)+1) = (cat n : K) ∧
    (reflected K n).coeff 1 / ((n:K)+1) = -(n:K) * (cat n : K) * h := by
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [reflected_constant, ← cat_coe, mul_div_cancel_left₀ _ hn]
  refine ⟨rfl, (div_eq_iff hn).mpr ?_⟩
  have hc := reflected_linear K n
  rw [← cat_coe] at hc
  linear_combination h * hc - (reflected K n).coeff 1 * hh

theorem single_total (A : Inactive K) (U : ℕ → ℕ → K) (k : ℕ)
    {h : K} (hh : 2*h = 1) :
    (∑ᶠ n : ℕ, singleRow A U k n) = upperInt A U h k := by
  rw [single_support]
  let n := k/2
  change singleRow A U k n + singleRow A U k (n+1) = _
  dsimp only [upperInt]
  have hn : n = k / 2 := rfl
  rw [← hn, singleRow, singleRow, (single_row_terms K n hh).1, (single_row_terms K n hh).2,
    (single_row_terms K (n+1) hh).1, (single_row_terms K (n+1) hh).2,
    ← cat_coe, ← cat_coe]
  by_cases he : k%2 = 0
  · rw [ite_eq_left he, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), show 2*n+1-k = 1 by omega]
    ring
  · rw [ite_eq_right he, ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), show 2*n+1-k = 0 by omega,
      show 2*(n+1)+1-k = 2 by omega]
    ring

open AddMonoidAlgebra (mapRingHom mapRingHom_single coeff_mapRingHom)

theorem map_inactive (ρ : R →+* S) (p e : R) (v : R⟦X⟧) :
    mapRingHom (ℤ × ℤ) (PowerSeries.map ρ) (rootA p e v) =
      rootA (ρ p) (ρ e) (PowerSeries.map ρ v) := by
  simp only [rootA, mapRingHom_single, map_sub, map_neg, map_add,
    map_one, map_ofNat, map_mul, map_pow, map_C]

theorem map_at_zero (ρ : R →+* S) (p e : R) (v : R⟦X⟧) (n : ℕ) :
    PowerSeries.map ρ (((rootA p e v)^n).coeff 0) =
      ((rootA (ρ p) (ρ e) (PowerSeries.map ρ v))^n).coeff 0 := by
  rw [← coeff_mapRingHom, map_pow, map_inactive]

theorem map_upperInt (ρ : R →+* S) (p e : R) (v : R⟦X⟧) (U : ℕ → ℕ → R)
    (h : R) (k : ℕ) :
    ρ (upperInt (rootA p e v) U h k) =
      upperInt (rootA (ρ p) (ρ e) (PowerSeries.map ρ v)) (fun u n => ρ (U u n)) (ρ h) k := by
  simp only [upperInt, apply_ite ρ, map_add, map_mul, map_natCast, map_neg,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_map, map_at_zero]

theorem upper_int_reduced {F : Type*} [Field F] [CharP F 3]
    (p e : F) (v : F⟦X⟧) (U : ℕ → ℕ → F) (H : ℕ → (Inactive F →+ F))
    {h : F} (hh : 2*h = 1)
    (hu : ∀ u n, u ≤ 2 → U u n = H u ((rootA p e v)^n)) (k : ℕ) :
    upperInt (rootA p e v) U h k = upper p e v H k := by
  have hc (n : ℕ) : -(n:F) * (cat n : F) * h = secondFactor F n := by
    linear_combination secondFactor F n * hh - h * secondFactor_double (R := F) n
  simp only [upperInt, upper, hc, hu 1 _ (by decide), hu 0 _ (by decide),
    hu 2 _ (by decide)]

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F]
    [CharP (ClosedResidue F) 3]

private theorem integral_half (F : Type*) [NormedField F] [IsUltrametricDist F]
    [CharP (ClosedResidue F) 3] :
    ∃ h : integers F, 2*h = 1 := by
  have hn : residue (2 : integers F) ≠ 0 := by
    rw [← Nat.cast_ofNat, map_natCast, Ne, CharP.cast_eq_zero_iff]
    decide
  have he : IsUnit (2 : integers F) := unit_iff_norm_one _ |>.mpr
    (le_antisymm (2 : integers F).property (le_of_not_gt (mt (valnorm_lt _).mpr hn)))
  exact he.exists_right_inv

theorem upperCT_lift (p e : integers F) (v : (integers F)⟦X⟧)
    (U : ℕ → ℕ → integers F) (H : ℕ → (Inactive (ClosedResidue F) →+ ClosedResidue F))
    (hu : ∀ u n, u ≤ 2 → residue (U u n) =
      H u ((rootA (residue p) (residue e) (PowerSeries.map residue v))^n)) (k : ℕ) :
    ∃ w : integers F,
      (w : F) = upperCT (p:F) (e:F) (PowerSeries.map (integers F).subtype v)
        (fun u n => (U u n : F)) k ∧
      residue w = upper (residue p) (residue e) (PowerSeries.map residue v) H k := by
  obtain ⟨h,hh⟩ := integral_half F
  refine ⟨upperInt (rootA p e v) U h k, ?_, ?_⟩
  · have hc := congrArg (integers F).subtype hh
    rw [map_mul, map_ofNat, map_one] at hc
    rw [← ValuationSubring.subtype_apply, map_upperInt, upperCT, single_total _ _ _ hc]
    rfl
  · have hc := congrArg residue hh
    rw [map_mul, map_ofNat, map_one] at hc
    rw [map_upperInt, upper_int_reduced _ _ _ _ H hc hu]

/-- Strictly smaller errors in the unit-scale coefficient do not affect
the residue. U u n is the τ-degree-u projection on A₀^n η₃. -/
theorem single_reduction (p e : integers F) (v : (integers F)⟦X⟧)
    (U : ℕ → ℕ → integers F) (H : ℕ → (Inactive (ClosedResidue F) →+ ClosedResidue F))
    (hu : ∀ u n, u ≤ 2 → residue (U u n) =
      H u ((rootA (residue p) (residue e) (PowerSeries.map residue v))^n))
    (k : ℕ) {W : integers F}
    (hW : ‖(W:F) - upperCT (p:F) (e:F) (PowerSeries.map (integers F).subtype v)
      (fun u n => (U u n : F)) k‖ < 1) :
    residue W = upper (residue p) (residue e) (PowerSeries.map residue v) H k := by
  obtain ⟨w,hw,hw'⟩ := upperCT_lift p e v U H hu k
  rw [← hw] at hW
  have hz := (valnorm_lt (W-w)).mpr hW
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans hw'

end Turns.ReversalMoment
