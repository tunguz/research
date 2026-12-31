import Turns.ReversalDecayBackwardSupport
import Turns.AxisLog
import Turns.UnitParity

/-!
# The backward test for the actual formal logarithm

Expand the ratio to the straight product at each Taylor degree. Long
tails vanish identically there, independently of their adic bounds.
Those bounds become necessary when using a *single* cutoff for arbitrarily
many Taylor degrees in the backward recurrence.
-/

noncomputable section
namespace Turns.Decay.Backward
open PowerSeries Walk ReversalTensor

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem base_log (a d : K) (n : ℕ) :
    (coeff n (logOf (base a d))).coeff 0 = 0 := by
  let r : Fin 8 → K := ![a,0,0,d,0,0,0,0]
  have h : IsStraight r := by simp [IsStraight, r]
  have he := straight_log h n
  rw [restore_straight h] at he
  exact he

omit [CharZero K] in
theorem map_base (φ : R →+* K) (a d : R) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (base a d) = base (φ a) (φ d) := by
  simp only [base, straightProduct, straight, map_prod, map_mul, map_sub,
    map_add, map_one, map_pow, map_weight, map_scalar]

omit [CharZero K] in
theorem map_inverse_base (φ : R →+* K) (a d : R) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (invOfUnit (base a d) 1) =
      invOfUnit (base (φ a) (φ d)) 1 := by
  refine left_inv_eq_right_inv ?_ (mul_invOfUnit _ _ (base_zero _ _))
  rw [← map_base, ← map_mul, invOfUnit_mul _ _ (base_zero a d), map_one]

/-- The j-th logarithm weight with scale π. Uniformly multiplying these
by a single λ clears every denominator when π is small. -/
def logWeight (π : K) (j : ℕ) : K :=
  algebraMap ℚ K (-1 / (j : ℚ)) * (-π)^j

/-- The exact origin coefficient at length n. -/
theorem coeff_perturbation (a d : K) {T : Blocks K} {π : K}
    {U : (Walk.Laurent K)⟦X⟧}
    (hU : LogDet.detSeries (Walk.symbol T) = (1 - scalar (-π) * U) * base a d)
    (n : ℕ) :
    (coeff n (logOf (LogDet.detSeries (Walk.symbol T)))).coeff 0 =
      ∑ j ∈ Finset.range (n+1), logWeight π j * coeff n (Moment.ct K (U^j)) := by
  have h₀ := congrArg constantCoeff hU
  rw [LogDet.constantCoeff_detSeries, map_mul, base_zero, mul_one] at h₀
  have h₁ : constantCoeff (scalar (-π) * U) = 0 := by
    rw [map_sub, map_one] at h₀
    exact (sub_eq_self.mp h₀.symm)
  rw [hU, Axis.logOf_mul _ _ h₀.symm (base_zero a d), map_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, base_log, add_zero,
    Axis.coeff_log_complement _ h₁, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← map_pow, logWeight, Moment.ct, coeff_mk]
  change (AddMonoidAlgebra.single (0 : Site) (algebraMap ℚ K _) *
    coeff n (C (AddMonoidAlgebra.single (0 : Site) ((-π)^j)) * U^j)).coeff 0 = _
  rw [coeff_C_mul, AddMonoidAlgebra.coeff_single_zero_mul,
    AddMonoidAlgebra.coeff_single_zero_mul, mul_assoc]

variable {a d : R} {φ : R →+* K} {T : Blocks K} {π D : K} {c : ℕ → R}
    {E : (Walk.Laurent R)⟦X⟧}

omit [CharZero K] in
private theorem ratio
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base (φ a) (φ d)) :
    LogDet.detSeries (Walk.symbol T) = (1 - scalar (-π) *
      PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ)
        (E * invOfUnit (base a d) 1)) * base (φ a) (φ d) := by
  rw [map_mul, map_inverse_base, map_neg, neg_mul, sub_neg_eq_add, add_mul, one_mul,
    mul_assoc, mul_assoc, invOfUnit_mul _ _ (base_zero _ _), mul_one, hE]
  abel

omit [CharZero K] in
private theorem constant_E (hφ : Function.Injective φ) (hπ : π ≠ 0)
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base (φ a) (φ d)) : constantCoeff E = 0 := by
  have h := congrArg constantCoeff hE
  rw [map_mul, map_sub, LogDet.constantCoeff_detSeries, base_zero, sub_self,
    show scalar π = C (AddMonoidAlgebra.single (0:Site) π) from rfl, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply] at h
  ext v
  apply hφ
  have h' := congrArg (fun P : Walk.Laurent K ↦ P.coeff v) h
  rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_mapRingHom,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h'
  simpa using (mul_eq_zero.mp h').resolve_left hπ

private def logLift (c : ℕ → R) (U : (Walk.Laurent R)⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ ∑ j ∈ Finset.range (2*n+1), c j * coeff (2*n) (Moment.ct R (U^j))

private theorem map_logLift
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base (φ a) (φ d))
    (hc : ∀ j, φ (c j) = D * logWeight π j) (n : ℕ) :
    φ (coeff n (logLift c (E * invOfUnit (base a d) 1))) =
      D * (coeff (2*n) (logOf (LogDet.detSeries (Walk.symbol T)))).coeff 0 := by
  rw [coeff_perturbation _ _ (ratio hE), logLift, coeff_mk, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, hc, mul_assoc, Moment.ct, Moment.ct, coeff_mk, coeff_mk, ← map_pow,
    coeff_map, AddMonoidAlgebra.coeff_mapRingHom]

private theorem adic_logLift (I : Ideal R) (c : ℕ → R)
    {U : (Walk.Laurent R)⟦X⟧} (hU : constantCoeff U = 0) (n : ℕ) :
    HasAdicSum I (fun j ↦ c j * coeff (2*n) (Moment.ct R (U^j))) (coeff n (logLift c U)) := by
  intro b
  refine ⟨2*n+1, fun m hm ↦ ?_⟩
  rw [logLift, coeff_mk]
  apply congrArg
  symm
  refine Finset.sum_subset (Finset.range_mono hm) fun j _ hj ↦ ?_
  obtain ⟨G,hG⟩ := X_dvd_iff.mpr hU
  rw [Finset.mem_range] at hj
  rw [hG, mul_pow, Moment.ct, coeff_mk, coeff_X_pow_mul', ite_eq_right (by omega)]
  simp

/-- A fixed D ≠ 0 clears the logarithm weights and identifies the
adic decay test on the integral ring with one on the original field.
The logarithm is the actual formal logarithm of the walk determinant.
There are no assumptions on the spectrum of the quadratic factor. -/
theorem zero_of_log {I : Ideal R} [IsHausdorff I R]
    (hd : IsUnit d) (hπ : π ≠ 0) (hφ : Function.Injective φ)
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base (φ a) (φ d))
    (hD : D ≠ 0) (hc : ∀ j, φ (c j) = D * logWeight π j) (e : ℕ)
    (hw : ∀ j, c j ∈ I ^ (j - e * (1 + Nat.log 3 j)))
    (hf : ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      D * (coeff (2*n) (logOf (LogDet.detSeries (Walk.symbol T)))).coeff 0 ∈
        φ '' ((I^b : Ideal R) : Set R)) (n : ℕ) :
    (coeff n (logOf (LogDet.detSeries (Walk.symbol T)))).coeff 0 = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · let U := E * invOfUnit (base a d) 1
    have hu : constantCoeff U = 0 := by
      rw [show U = _ from rfl, map_mul, constant_E hφ hπ hE, zero_mul]
    have hvan : logLift c U = 0 := by
      refine zero_of_det_levels hd hπ φ hφ hE ?_ ?_ e hw (adic_logLift I c hu)
      · intro b
        obtain ⟨N, hN⟩ := hf b
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨x,hx,he⟩ := hN n hn
        exact hφ (he.trans (map_logLift hE hc n).symm) ▸ hx
      · apply hφ
        rw [← coeff_zero_eq_constantCoeff_apply, map_logLift hE hc, mul_zero,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (LogDet.constantCoeff_detSeries _)]
        simp
    apply mul_left_cancel₀ hD
    rw [mul_zero, ← map_logLift hE hc, hvan, map_zero, map_zero]
  · rw [LogDet.coeff_logDet, show algebraMap ℚ (Walk.Laurent K) (-(↑(2*k) + 1 : ℚ)⁻¹) =
        AddMonoidAlgebra.single 0 (algebraMap ℚ K (-(↑(2*k)+1:ℚ)⁻¹)) from rfl,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
    exact mul_eq_zero_of_right _ (Unit.moment_odd _ _ (by omega))

end Turns.Decay.Backward
