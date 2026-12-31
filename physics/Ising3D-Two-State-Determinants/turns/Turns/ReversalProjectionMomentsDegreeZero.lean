import Turns.ReversalProjectionMomentsGradedRegular

/-!
# The remaining degree-zero term of the logarithm

With every axis inactive the leading denominator specializes to 1.
Consequently the whole logarithm becomes a finite polynomial at
any fixed moment order. Its Y-support need not be bounded uniformly
in the moment order.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula RepeatDegree Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem inactive_log {U : PS R} (hp : Poly U) (hc : constantCoeff U = 0)
    (hl : Local 0 U) (r : ℕ) : Poly (output 0 r (logOf (1-U))) := by
  let f (k : ℕ) := output 0 r (C (algebraMap ℚ (Phases R⟦X⟧) (-1 / (k : ℚ))) * U^k)
  have hzero (k : ℕ) (hk : 6*r < k) : f k = 0 := by
    have hrat (q : ℚ) : Bound 0 (C (algebraMap ℚ (Phases R⟦X⟧) q) : PS R) := by
      rw [← RingHom.map_rat_algebraMap (scalar R), ← map_C]
      exact bound_scalar _
    exact output_nil k (by omega : 3 * max (2*r) 0 < k) (hrat _) hl
  have hcoeff (j k : ℕ) (h : j < k) : coeff j (f k) = 0 := by
    obtain ⟨v,hv⟩ := X_dvd_iff.mpr hc
    unfold f
    rw [output, coeff_mk, coeff_C_mul, hv, mul_pow,
      coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, map_zero]
  have he : output 0 r (logOf (1-U)) = ∑ k ∈ range (6*r+1), f k := by
    ext1 j
    rw [output, coeff_mk, Axis.coeff_log_complement U hc, map_sum, map_sum]
    have ht (k : ℕ) : test R 0 r (algebraMap ℚ (Phases R⟦X⟧) (-1 / (k : ℚ)) *
        coeff j (U^k)) = coeff j (f k) := by simp only [f, output, coeff_mk, coeff_C_mul]
    simp_rw [ht]
    rcases le_total j (6*r) with h|h
    · apply sum_subset (range_mono (by omega))
      intro k _ hk
      exact hcoeff j k (by simp only [mem_range] at hk; omega)
    · symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      rw [hzero k (by simp only [mem_range] at hk; omega), map_zero]
  rw [he]
  exact Poly.sum _ _ fun k _ => Poly.output _ _ ((Poly.const _).mul (hp.pow k))

variable (A : Input R⟦X⟧⟦X⟧) (M B : R)

theorem projected_active_zero (m r n : ℕ) (hm : m ≤ 3) (hn : n < m) :
    projected A m r n = 0 := by
  ext1 j
  rw [projected, output, coeff_mk, coeff_transpose, map_zero]
  change coeff r (active (omegaSeries R) (xi R) _ m) = _
  rw [active_vanish _ _ (fun e he => by simp [xi_eq, not_lt_of_ge he])
      ((graded_good A).log (graded_constant A) j n) hn hm, map_zero]

theorem projected_inactive_zero (h : AtBase A M B) (r : ℕ) :
    Poly (projected A 0 r 0) := by
  have hbase := graded_base A M B h
  have hc : constantCoeff (leading M B) = 1 := by
    rw [← hbase, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      graded_constant, map_one]
  have hl := (leading_near M B (m := 0) (by decide)).localVar
  rw [D, ite_eq_left rfl, Polynomial.coe_one, map_one] at hl
  rw [projected, coeff_zero_eq_constantCoeff_apply, transpose_constant, ← log_map _ _ (graded_constant A),
    hbase]
  have h' := inactive_log (Poly.one.sub (leading_poly M B)) (by rw [map_sub, hc, map_one, sub_self]) hl r
  rwa [sub_sub_cancel] at h'

/-- Any moment order and any parameter degree, with explicit exponents
and no hypothesis on the multiplicities of the three possible factors. -/
theorem all_orders (h : AtBase A M B) (m r n : ℕ) (hm : m ≤ 3) :
    Decay.Regular ((D M B m)^(3 * max (2*r) n + n + 1)) (projected A m r n) := by
  by_cases hn : 0 < n
  · exact graded_regular A M B h m r n hm hn
  have hn' : n = 0 := by omega
  subst n
  by_cases h0 : m = 0
  · subst m
    obtain ⟨p,hp⟩ := (projected_inactive_zero A M B h r).polynomial
    rw [hp]
    exact Decay.Regular.polynomial _
  rw [projected_active_zero _ _ _ _ hm (by omega)]
  exact Decay.Regular.zero _

end Turns.Reversal.ProjectionMoments.Pole
