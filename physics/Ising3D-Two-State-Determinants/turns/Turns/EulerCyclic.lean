import Turns.EulerStraight
import Turns.EulerCompare
import Turns.EulerDegree

/-!
# Elimination of the exceptional residue for all scales

The input is the identity for the Euler derivative of the norm, with any
nonzero rational multiplier. At a pole it forces decay. At unit scale the
identity can be integrated before reduction, so the two orders of vanishing
after reduction must agree up to powers of three.
-/

namespace Turns.Euler

open PowerSeries
noncomputable section

variable {R : Type*} [CommRing R]

def scaledV (s : R) : PowerSeries R :=
  rescale s (PowerSeries.map (Int.castRingHom R) (mk Pressure.V))

def scaledUnit (s : R) : PowerSeries R :=
  rescale s (PowerSeries.map (Int.castRingHom R) pressureUnit)

theorem scaledUnit_one (s : R) : constantCoeff (scaledUnit s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, scaledUnit, coeff_rescale, coeff_map,
    coeff_zero_eq_constantCoeff_apply, pressureUnit_spec.1, map_one, pow_zero, one_mul]

theorem scaledUnit_derivative (s : R) :
    scaledV s * scaledUnit s = X * derivative (scaledUnit s) := by
  rw [scaledV, scaledUnit, ← map_mul, ← map_mul, pressureUnit_derivative]
  ext n
  rw [coeff_rescale, coeff_map, Ising3D.coeff_X_mul_derivative,
    Ising3D.coeff_X_mul_derivative, coeff_rescale, coeff_map, map_mul, map_natCast,
    mul_left_comm]

theorem map_scaledUnit {F : Type*} [CommRing F] (ρ : R →+* F) (s : R) :
    PowerSeries.map ρ (scaledUnit s) = scaledUnit (ρ s) := by
  ext n
  simp only [scaledUnit, coeff_map, coeff_rescale, map_mul, map_pow,
    Int.coe_castRingHom, map_intCast]

/-- Equality of logarithmic derivative series, clearing the positive
denominator `b` and allowing either sign of the numerator `a`. -/
def PressureRows (s : R) (V : PowerSeries R) : Prop :=
  ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧
    ((a : PowerSeries R) * scaledV s = (b : PowerSeries R) * V ∨
      (a : PowerSeries R) * scaledV s + (b : PowerSeries R) * V = 0)

variable [IsDomain R] [CharZero R]

/-- A fixed denominator is harmless. We first work to precision `k + v₃(b)`,
cancel the 3-part, then use coprimality to remove the other part of `b`. -/
private theorem cancel_three_denom {b : ℕ} (hb : b ≠ 0) {x : R} {k : ℕ}
    (hd : (3 : R) ^ (k + b.factorization 3) ∣ (b : R) * x) :
    (3 : R) ^ k ∣ x := by
  have hc : IsCoprime (3 : R) (↑(b / 3 ^ b.factorization 3) : R) := by
    simpa using (Nat.coprime_ordCompl Nat.prime_three hb).cast (R := R)
  apply hc.pow_left.dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero (b.factorization 3)
    (by exact_mod_cast (by decide : (3 : ℕ) ≠ 0) : (3 : R) ≠ 0))).mp
  rw [← pow_add, add_comm (b.factorization 3), ← mul_assoc, ← Nat.cast_ofNat (n := 3),
    ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  simpa using hd

theorem PressureRows.decay {s : R} {V : PowerSeries R} (hm : PressureRows s V)
    {e : ℕ} (he : (3 : R) ∣ s ^ e) :
    ∀ k : ℕ, ∃ N, ∀ n ≥ N, (3 : R) ^ k ∣ coeff n V := by
  obtain ⟨a, b, _, hb, hm⟩ := hm
  intro k
  refine ⟨e * (k + b.factorization 3), fun n hn => ?_⟩
  apply cancel_three_denom hb
  have hs := pow_dvd_pow_of_dvd he (k + b.factorization 3)
  rw [← pow_mul] at hs
  have h : (3 : R) ^ (k + b.factorization 3) ∣
      coeff n ((a : PowerSeries R) * scaledV s) := by
    rw [coeff_natCast_mul, scaledV, coeff_rescale]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hs.trans (pow_dvd_pow _ hn)) _) _
  rcases hm with hpos | hneg
  · rwa [hpos, coeff_natCast_mul] at h
  · rwa [eq_neg_of_add_eq_zero_left hneg, map_neg, coeff_natCast_mul, dvd_neg] at h

variable {F : Type*} [Field F] [CharP F 3]
  {A V : PowerSeries R} {s : R}

/-- At a pole the reduction of the matched norm is identically one. -/
theorem PressureRows.pole_reduction (hm : PressureRows s V) (ρ : R →+* F)
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    {e : ℕ} (he : (3 : R) ∣ s ^ e) : PowerSeries.map ρ A = 1 := by
  apply reduction_of_logDerivative_decay Nat.prime_three (Nat.cast_ne_zero.mpr (by decide))
    hA hv (hm.decay he) ρ
  rw [map_natCast, CharP.cast_eq_zero F 3]

/-- An exceptional reduction is impossible in either scale regime. The
assumption on the scale is automatic in a discrete valuation ring at three. -/
theorem PressureRows.exclude_exceptional (hm : PressureRows s V) (ρ : R →+* F)
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    (hs : (∃ e : ℕ, (3 : R) ∣ s ^ e) ∨ ρ s ≠ 0)
    {c : F} (hc : c ≠ 0) (hn : Residue.NormReduction (PowerSeries.map ρ A) c) : False := by
  rcases hs with ⟨e, he⟩ | hs
  · have h := Residue.norm_order hc hn
    rw [hm.pole_reduction ρ hA hv he] at h
    simp at h
  · obtain ⟨a, b, ha, hb, hm⟩ := hm
    have h := powers_of_logDerivative (scaledUnit_derivative s) hv (scaledUnit_one s) hA hm
    have hne := exceptional_pressure_no_match hc hn hs ha hb
    rcases h with h | h
    · apply hne.1
      simpa only [map_pow, map_scaledUnit] using! congrArg (PowerSeries.map ρ) h
    · apply hne.2
      simpa only [map_mul, map_pow, map_scaledUnit, map_one] using! congrArg (PowerSeries.map ρ) h

/-- With the finite residue certificates and the norm recurrence at the
exceptional point, any match must therefore have straight residue. -/
theorem PressureRows.straight (hm : PressureRows s V) (ρ : R →+* F)
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    (hs : (∃ e : ℕ, (3 : R) ∣ s ^ e) ∨ ρ s ≠ 0)
    {rows : ℕ → Residue.Poly} {p : Residue.Var → F}
    (cert : Residue.Certificates rows) (hfinite : Residue.FiniteMatch rows p)
    (hn : Residue.Exceptional p → Residue.NormReduction (PowerSeries.map ρ A) (p .c)) :
    Residue.Straight p := by
  rcases Residue.finite_split cert hfinite with h | h
  · exact h
  · exact (hm.exclude_exceptional ρ hA hv hs h.1 (hn h)).elim


variable {K : Type*} [Field K] [CharZero K]

omit [IsDomain R] [CharZero R] in
/-- Recover the scalar multiplying the normalized pressure coefficients
in any characteristic-zero field containing the coefficients. -/
theorem PressureRows.coeff_match (hm : PressureRows s V) (ι : R →+* K) :
    ∃ q : K, q ≠ 0 ∧ ∀ n, ι (coeff n V) = q * (Pressure.z n : K) * ι s ^ n := by
  obtain ⟨a, b, ha, hb, hm⟩ := hm
  have hb' : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  let q : K := (a : K) * 12 / (b : K)
  have hq : q ≠ 0 := div_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr ha) (by norm_num)) hb'
  have ht : q * (b : K) = (a : K) * 12 := div_mul_cancel₀ _ hb'
  have hf (n : ℕ) : ι (coeff n ((a : PowerSeries R) * scaledV s)) =
      (q * (Pressure.z n : K) * ι s ^ n) * b := by
    rw [coeff_natCast_mul, scaledV, coeff_rescale, coeff_map, coeff_mk,
      Int.coe_castRingHom, Pressure.V, map_mul, map_mul, map_pow, map_natCast, map_intCast,
      Int.cast_mul, Int.cast_ofNat]
    calc
      _ = q * (b : K) * Pressure.z n * ι s ^ n := by rw [ht]; ring
      _ = _ := by ring
  rcases hm with h | h
  · refine ⟨q, hq, fun n => ?_⟩
    apply mul_right_cancel₀ hb'
    rw [← hf, h, coeff_natCast_mul, map_mul, map_natCast, mul_comm]
  · refine ⟨-q, neg_ne_zero.mpr hq, fun n => ?_⟩
    apply mul_right_cancel₀ hb'
    rw [neg_mul, neg_mul, neg_mul, ← hf, eq_neg_of_add_eq_zero_left h,
      map_neg, map_neg, neg_neg, coeff_natCast_mul, map_mul, map_natCast, mul_comm]

/-- Both residue alternatives are impossible at unit scale. The straight
input exhibits the quotient by the straight factors as a small perturbation
of one and identifies its projected logarithmic derivative with `V`.
The exceptional input is only the finite recurrence through degree 36. -/
theorem PressureRows.unit_no_match [IsHausdorff (Ideal.span {(3 : R)}) R]
    (hm : PressureRows s V) (ρ : R →+* F)
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    (hs : IsUnit s) {rows : ℕ → Residue.Poly} {p : Residue.Var → F}
    (cert : Residue.Certificates rows) (hfinite : Residue.FiniteMatch rows p)
    (hn : Residue.Exceptional p → Residue.NormReduction (PowerSeries.map ρ A) (p .c))
    {T S : Type*} [CommRing T] [Algebra R T] [CommRing S] [Algebra ℚ S]
    (ι : R →+* K) (hi : Function.Injective ι) (j : T →+* S)
    (φ : T →ₗ[R] R) (ψ : S →ₗ[ℚ] K) (hproj : ∀ a, ψ (j a) = ι (φ a))
    (hun : ∀ n : ℕ, ¬3 ∣ n → IsUnit (n : R))
    (hstraight : Residue.Straight p → ∃ (π : R) (e : ℕ) (P : PowerSeries S) (B : PowerSeries T),
      π ≠ 0 ∧ (3 : R) ∣ π ^ e ∧ constantCoeff P = 1 ∧ P - 1 = PowerSeries.map j (π • B) ∧
      ∀ n : ℕ, (n : K) * ψ (coeff n (logOf P)) = ι (coeff n V)) :
    False := by
  have ht := hm.straight ρ hA hv (Or.inr (hs.map ρ).ne_zero) cert hfinite hn
  obtain ⟨π, e, P, B, hπ, he, hP, hB, hlog⟩ := hstraight ht
  obtain ⟨q, hq, hqeq⟩ := hm.coeff_match ι
  exact straight_unit_no_match ι hi j φ ψ hproj hun hπ he hP hB hs hq
    (fun n _ _ => (hlog n).trans (hqeq n))

end
end Turns.Euler
