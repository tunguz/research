import Turns.ReversalProjectionMomentsDenominator
import Turns.ReversalRepeatDegreeTranspose

/-!
# Rationality of positive parameter coefficients of the actual logarithm

First normalize away the whole leading series in Y, which is a unit.
This normalization allows the two series variables to be interchanged
inside the logarithm. The coefficient in parameter degree n then uses
only n powers, even though its Y-expansion can have an infinite tail.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole

open PowerSeries RepeatDegree Finset
variable {R : Type*} [CommRing R]

theorem transpose_map_C (f : R⟦X⟧) : transpose R (PowerSeries.map C f) = C f := by
  rw [← transpose_C, transpose_involution]

theorem Poly.slice {f : R⟦X⟧⟦X⟧} (h : Poly f) (n : ℕ) :
    Poly (coeff n (transpose R f)) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun j hj => ?_⟩
  rw [coeff_transpose, hd _ hj, map_zero]

theorem Poly.sum {ι : Type*} (t : Finset ι) (f : ι → R⟦X⟧)
    (h : ∀ i ∈ t, Poly (f i)) : Poly (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Poly.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

variable [Algebra ℚ R]

private theorem normalize_log {F : R⟦X⟧⟦X⟧} {Q : R⟦X⟧} (hc : constantCoeff F = 1)
    (hq : PowerSeries.map constantCoeff F = Q) {n : ℕ} (hn : 0 < n) :
    ∃ U : R⟦X⟧⟦X⟧, constantCoeff U = 0 ∧
      U * C Q = transpose R (PowerSeries.map C Q - F) ∧
      coeff n (transpose R (logOf F)) = coeff n (logOf (1-U)) := by
  have hcq : constantCoeff Q = 1 := by
    rw [← hq, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hc, map_one]
  obtain ⟨W,hw⟩ := (isUnit_iff_constantCoeff.mpr (hcq.symm ▸ isUnit_one : IsUnit (constantCoeff Q))).exists_right_inv
  have hwc : constantCoeff W = 1 := by
    have h := congrArg constantCoeff hw
    rwa [map_mul, hcq, one_mul, map_one] at h
  have hc' : constantCoeff (PowerSeries.map C W) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hwc, map_one]
  have hx : constantCoeff (transpose R (F*PowerSeries.map C W)) = 1 := by
    rw [map_mul, transpose_map_C, map_mul, transpose_constant, hq, constantCoeff_C, hw]
  have he := transpose_log (F*PowerSeries.map C W) (by rw [map_mul,hc,hc',one_mul]) hx
  rw [Axis.logOf_mul _ _ hc hc', log_map C W hwc, map_add, transpose_map_C] at he
  have hn' := congrArg (coeff n) he
  rw [map_add, coeff_C, ite_eq_right hn.ne', add_zero] at hn'
  let U := 1 - transpose R (F*PowerSeries.map C W)
  refine ⟨U, by unfold U; rw [map_sub, hx, map_one, sub_self], ?_, ?_⟩
  · unfold U
    rw [map_mul, transpose_map_C, sub_mul, one_mul, mul_assoc, ← map_mul C, mul_comm W,
      hw, map_one, mul_one, map_sub, transpose_map_C]
  · unfold U
    rw [sub_sub_cancel]
    exact hn'

omit [Algebra ℚ R] in
private theorem term_poly {F U : R⟦X⟧⟦X⟧} {Q : R⟦X⟧}
    (hp : Poly F) (hqp : Poly Q)
    (heq : U * C Q = transpose R (PowerSeries.map C Q - F)) {k n : ℕ} (hk' : k ≤ n) :
    Poly (coeff n (U^k) * Q^n) := by
  have hterm : coeff n (U^k) * Q^n =
      coeff n (transpose R ((PowerSeries.map C Q - F)^k)) * Q^(n-k) := by
    rw [map_pow (transpose R), ← heq, mul_pow, ← map_pow C, coeff_mul_C, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hk']
  rw [hterm]
  have u : Poly (PowerSeries.map C Q - F) := (hqp.map (C : R →+* R⟦X⟧)).sub hp
  have v := (u.pow k).slice n
  exact v.mul (hqp.pow (n-k))

theorem positive_log {F : R⟦X⟧⟦X⟧} {Q : R⟦X⟧} (hc : constantCoeff F = 1)
    (hq : PowerSeries.map constantCoeff F = Q) (hp : Poly F) {n : ℕ} (hn : 0 < n) :
    Poly (coeff n (transpose R (logOf F)) * Q^n) := by
  obtain ⟨U,hu,heq,he⟩ := normalize_log hc hq hn
  rw [he, Axis.coeff_log_complement U hu n, sum_mul]
  have hqp : Poly Q := hq ▸ hp.map constantCoeff
  refine Poly.sum _ _ fun k hk => ?_
  have hk' : k ≤ n := by simpa using hk
  have hrat (q : ℚ) : Poly (algebraMap ℚ R⟦X⟧ q) := by
    rw [← RingHom.map_rat_algebraMap (C : R →+* R⟦X⟧)]
    exact Poly.const _
  rw [mul_assoc]
  exact (hrat _).mul (term_poly hp hqp heq hk')

/-- All positive orders with one scalar denominator per sector. -/
theorem log_regular (M B : R) (m r n : ℕ) (hm : m ≤ 3) (hn : 0 < n)
    {F : Double R⟦X⟧} (hf : Good F) (hc : constantCoeff F = 1)
    (hq : PowerSeries.map constantCoeff F = leading M B) (hp : Poly F) :
    Decay.Regular ((D M B m)^(3 * max (2*r) n + n + 1))
      (output m r (coeff n (transpose _ (logOf F)))) := by
  apply projected_regular M B hm n _ (positive_log hc hq hp hn)
  intro j
  rw [coeff_transpose]
  exact hf.log hc j n

end Turns.Reversal.ProjectionMoments.Pole
