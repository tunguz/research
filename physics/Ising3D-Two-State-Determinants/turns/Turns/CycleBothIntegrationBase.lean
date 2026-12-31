import Turns.ReversalPolesReduce
import Turns.CycleBothTracked
import Turns.ReversalWalkTensorMap

/-!
# Both roots units at a uniform pole

The valuation ring contains the normalized invariant coordinates. Lifting
the determinant and taking the Euler derivative here keeps every order
integral, even if the entries of the underlying matrices have poles.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk PowerSeries CycleBoth

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

theorem Normalized.restored (h : Normalized Q s A B D p) :
    coords A B D = ReversalTensor.restore ((integers K).subtype ∘ p) := by
  rw [show (integers K).subtype ∘ p = compressed A B D from h.repr]
  funext i
  fin_cases i <;> simp [coords, ReversalTensor.restore, compressed, det_reversal h.eq.reversal]
  ring

private theorem euler_moment {R : Type*} [CommRing R] (T : Blocks R)
    (n : ℕ) (hn : 0 < n) :
    (coeff n (logDer (LogDet.detSeries (symbol T)))).coeff 0 = -moment T n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [logDer, mul_assoc, coeff_succ_X_mul, LogDet.coeff_logDerivative,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  rfl

/-- The pressure fixes the projection of the integral Euler derivative at
every positive even order. There is no division by the coefficient index. -/
theorem Normalized.ct_logDer (h : Normalized Q s A B D p) (n : ℕ) (hn : 0 < n) :
    (integers K).subtype (coeff n (ct (logDer (ReversalTensor.series (ReversalTensor.restore p))))) =
      -(6 * (Q : K) * Pressure.z (2*n) * s^(2*n)) := by
  have h2 : 0 < 2*n := by omega
  rw [coeff_ct, ← AddMonoidAlgebra.coeff_mapRingHom, ← coeff_map,
    map_logDer _ _ (ReversalTensor.constant_series _),
    ← ReversalTensor.series_lift _ _ _ _ _ h.restored, euler_moment _ _ h2,
    ← h.eq _ h2, ruleOf]

omit [CharZero K] in
theorem integral_dvd {x y : integers K} (hy : (integers K).subtype y ≠ 0)
    (h : ‖(integers K).subtype x‖ ≤ ‖(integers K).subtype y‖) : y ∣ x := by
  have hz : ‖(integers K).subtype x / (integers K).subtype y‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hy)]
    exact h
  exact ⟨⟨(x : K) / (y : K), hz⟩, Subtype.ext (mul_div_cancel₀ (x : K) hy).symm⟩

/-- At each precision the same order threshold works for the entire tail.
The rational multiplier contributes one fixed norm with no integrality hypothesis. -/
theorem Normalized.euler_decays (h : Normalized Q s A B D p) (hs : ‖s‖ < 1) :
    Decay.Decays (Ideal.span {(3 : integers K)})
      (ct (logDer (ReversalTensor.series (ReversalTensor.restore p)))) := by
  intro d
  have hy : (integers K).subtype ((3 : integers K)^d) ≠ 0 := by
    rw [map_pow, map_ofNat]
    exact pow_ne_zero _ (by norm_num)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg s) hs).const_mul ‖6 * (Q : K)‖
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (norm_pos_iff.mpr hy))
  refine ⟨N+1, fun n hn => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  apply integral_dvd hy
  rw [h.ct_logDer n (by omega), norm_neg, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))
    (pow_nonneg (norm_nonneg s) _)).trans (hN (2*n) (by omega)).le

theorem Normalized.euler_four_ne (h : Normalized Q s A B D p) (hq : Q ≠ 0) :
    coeff 2 (ct (logDer (ReversalTensor.series (ReversalTensor.restore p)))) ≠ 0 := by
  intro hz
  have hc := h.ct_logDer 2 (by decide)
  have hp : Pressure.z (2*2) = 1 := Euler.z_table_le_twelve 4 (by decide)
  rw [hz, map_zero, hp, Int.cast_one, mul_one] at hc
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
    (Rat.cast_ne_zero.mpr hq)) (pow_ne_zero _ h.nonzero))) hc.symm

theorem straight_of_strata {F : Type*} [Field F] [CharP F 3] {r : Pt F}
    (h : Stratum1 r ∨ Stratum2 r) : ReversalTensor.IsStraight r := by
  rcases h with ⟨hb,hr,he,hg,hh,hi⟩ | ⟨_,hb,he,hg,hi,hh,hd⟩
  · exact ⟨hb, he, hg, hi, by rw [hr, mul_zero, hh], Or.inl hr⟩
  · have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    refine ⟨hb, he, hg, hi, hh, Or.inr ?_⟩
    linear_combination 4 * hd + (r 0)^2 * h3

end Turns.Reversal.Poles
