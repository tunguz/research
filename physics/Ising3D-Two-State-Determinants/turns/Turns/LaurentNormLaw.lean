import Turns.LaurentNorm

/-! # Multiplicativity, rescaling and the original walk determinant -/
noncomputable section
namespace Turns.LaurentNorm
open Walk PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]

def V (Q : Series R) : PowerSeries R := X * mk (ghost Q)
theorem Solves.eq {Q : Series R} {A : PowerSeries R} (h : Solves Q A) :
    V Q * A = X * derivative A := by
  rw [V, mul_assoc]
  congr 1
  ext n
  rw [coeff_derivative, mul_comm (coeff (n+1) A), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [coeff_mk, Nat.cast_succ] using (h.2 n).symm

theorem V_mul {P Q : Series R} (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    V (P * Q) = V P + V Q := by
  have hPQ : constantCoeff (P * Q) = 1 := by rw [map_mul, hP,hQ,mul_one]
  have he : logarithmic (P * Q) = logarithmic P + logarithmic Q := by
    apply (isUnit_iff_constantCoeff.mpr (hPQ.symm ▸ isUnit_one) : IsUnit (P*Q)).mul_right_cancel
    rw [← dlog hPQ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dlog hP, dlog hQ]
    ring
  rw [V, V, V, ← mul_add]
  congr 1
  ext n
  simp [ghost, he]

theorem mul_domain [IsDomain R] [CharZero R] {P Q : Series R}
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    normSeries (P * Q) = normSeries P * normSeries Q := by
  have h := solves (show constantCoeff (P * Q) = 1 by rw [map_mul,hP,hQ,mul_one])
  refine Euler.eq_of_logDerivative h.eq ?_ h.1 (by simp [normSeries_constant])
  rw [V_mul hP hQ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    _ = normSeries P * (V Q * normSeries Q) + normSeries Q * (V P * normSeries P) := by ring
    _ = _ := by rw [(solves hP).eq, (solves hQ).eq]; ring

theorem normSeries_mul {P Q : Series R}
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    normSeries (P * Q) = normSeries P * normSeries Q := by
  have h := congrArg (PowerSeries.map (spec R)) (mul_domain (lift_one P) (lift_one Q))
  rwa [map_mul, map_normSeries, map_normSeries, map_normSeries, map_mul,
    eval_lift hP, eval_lift hQ] at h

def scaled (s : R) := rescale (AddMonoidAlgebra.single (0 : Site) s)

theorem V_scaled (s : R) {Q : Series R} (hQ : constantCoeff Q = 1) :
    V (scaled s Q) = rescale s (V Q) := by
  have hQ' : constantCoeff (scaled s Q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, scaled, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hQ, pow_zero, one_mul]
  have he : X * logarithmic (scaled s Q) = scaled s (X * logarithmic Q) := by
    apply (isUnit_iff_constantCoeff.mpr (hQ'.symm ▸ isUnit_one) :
      IsUnit (scaled s Q)).mul_right_cancel
    rw [← map_mul, mul_assoc, mul_assoc, ← dlog hQ, ← dlog hQ']
    ext n p
    simp only [scaled, coeff_rescale, Ising3D.coeff_X_mul_derivative, mul_left_comm]
  ext n
  cases n with
  | zero => simp [V]
  | succ n =>
    have h := congrArg (fun f : Series R => (coeff (n+1) f).coeff 0) he
    simpa only [V, coeff_rescale, coeff_succ_X_mul, coeff_mk, ghost, scaled,
      AddMonoidAlgebra.single_pow, smul_zero, AddMonoidAlgebra.coeff_single_mul_apply,
      neg_zero, zero_add] using h

theorem normSeries_scaled_domain [IsDomain R] [CharZero R] (s : R) {Q : Series R}
    (hQ : constantCoeff Q = 1) : normSeries (scaled s Q) = rescale s (normSeries Q) := by
  have h := solves (show constantCoeff (scaled s Q) = 1 by
    rw [← coeff_zero_eq_constantCoeff_apply, scaled, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hQ, pow_zero, one_mul])
  apply Euler.eq_of_logDerivative h.eq _ h.1
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      normSeries_constant, pow_zero, one_mul]
  rw [V_scaled _ hQ, ← map_mul, (solves hQ).eq]
  ext n
  simp only [coeff_rescale, Ising3D.coeff_X_mul_derivative, mul_left_comm]

theorem change_scaled (ρ : R →+* S) (s : R) (Q : Series R) :
    change ρ (scaled s Q) = scaled (ρ s) (change ρ Q) := by
  ext n p
  simp only [change, scaled, coeff_map, coeff_rescale, map_mul, map_pow,
    AddMonoidAlgebra.mapRingHom_single]

theorem normSeries_scaled (s : R) {Q : Series R} (hQ : constantCoeff Q = 1) :
    normSeries (scaled s Q) = rescale s (normSeries Q) := by
  have h := congrArg (PowerSeries.map (spec R))
    (normSeries_scaled_domain (liftScalar s) (lift_one Q))
  rw [map_normSeries, change_scaled, spec_lift, eval_lift hQ] at h
  rw [h]
  ext n
  rw [coeff_map, coeff_rescale, map_mul, map_pow, spec_lift, coeff_rescale, ← coeff_map,
    map_normSeries, eval_lift hQ]

theorem ghost_det (T : Blocks R) (n : ℕ) :
    ghost (LogDet.detSeries (symbol T)) n = -moment T (n+1) := by
  rw [ghost, logarithmic, mul_comm, LogDet.coeff_logDerivative, moment,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

theorem V_det (T : Blocks R) : V (LogDet.detSeries (symbol T)) =
    mk (fun n => if n = 0 then 0 else -moment T n) := by
  ext n
  cases n <;> simp [V, coeff_succ_X_mul, ghost_det]

theorem normSeries_det [IsDomain R] [CharZero R] (T : Blocks R) :
    normSeries (LogDet.detSeries (symbol T)) = CycleExcept.normSeries T := by
  have e := (solves (LogDet.constantCoeff_detSeries (symbol T))).eq
  rw [V_det] at e
  exact Euler.eq_of_logDerivative e (CycleExcept.normSeries_derivative T) (normSeries_constant _)
    (CycleExcept.normSeries_constant _)

/-- Integral models need only the same projected ghost coefficients as
the walk after normalization, even when the matrices are not integral. -/
theorem norm_of_rows {Q : Series R} (hQ : constantCoeff Q = 1)
    {s : R} (h : Euler.PressureRows s (V Q)) [IsDomain R] [CharZero R]
    {K : Type*} [Field K] [CharP K 3] (ρ : R →+* K)
    {e : ℕ} (hs : (3 : R) ∣ s ^ e) :
    normSeries (change ρ Q) = 1 := by
  rw [← map_normSeries]
  exact h.pole_reduction ρ (normSeries_constant Q) (solves hQ).eq hs

end Turns.LaurentNorm
