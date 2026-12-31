import Turns.ReversalStraightLimitDlog
import Turns.AxisLog

/-! # Evaluating a bounded logarithm window at the origin

The logarithm can be truncated after any degree N at least as large
as the bond degree. The Euler derivative is taken before the constant
phase term, with no sign change or factorial division in the target.
-/

namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Boundary LaurentNorm Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem coeff_log_window (f : R⟦X⟧) (hf : constantCoeff f = 1) {n N : ℕ} (hN : n ≤ N) :
    coeff n (∑ j ∈ range N, C (algebraMap ℚ R (-1 / (j+1 : ℚ))) * (1 - f)^(j+1)) =
      coeff n (logOf f) := by
  have hz : constantCoeff (1-f) = 0 := by rw [map_sub,map_one,hf,sub_self]
  have ha := Axis.coeff_log_complement (1-f) hz n
  rw [sub_sub_cancel,Finset.sum_range_succ',Nat.cast_zero,div_zero,map_zero,zero_mul,add_zero] at ha
  rw [ha,map_sum]
  simp only [coeff_C_mul,Nat.cast_succ]
  symm
  refine sum_subset (range_mono hN) fun j _ hj => ?_
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hz
  rw [mem_range] at hj
  rw [hg,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega),mul_zero]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem log_origin (f : Series A) (hf : constantCoeff f = 1) {n N : ℕ} (hN : n ≤ N) :
    (n:A) * origin n (∑ j ∈ range N,
      constantPhase A (C (algebraMap ℚ A (-1 / (j+1 : ℚ)))) * (1-f)^(j+1)) =
      coeff n (V f) := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  have hd : derivative (logOf f) = logarithmic f :=
    hu.mul_right_cancel ((Axis.derivative_logOf_mul_self f hf).trans (dlog hf))
  rw [coeff_V,← hd,origin_def,origin_def,Ising3D.coeff_X_mul_derivative,
    AddMonoidAlgebra.coeff_natCast_mul]
  rw [← coeff_log_window f hf hN]
  simp only [constantPhase,RingHom.map_rat_algebraMap]

end Turns.Reversal.Straight.Infinity.Jet
