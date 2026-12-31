import Turns.ReversalMixedAxis
import Turns.AxisLog
import Turns.ReversalProjectionMoments

/-!
# Vanishing of negative τ-powers after the active projection at ρ=0

Use a separate formal marker for total degree in d V and g/V. An arbitrary
coefficient d can live over a larger ring, for example a field of Laurent
series in τ. The second amplitude g has positive perturbation order and
coefficients in the smaller regular ring. At perturbation order n a mixed
term d^a g^b contributes to the active projection only if a < b ≤ n.
Consequently the marker can be set to one after projection coefficientwise.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Finset
open AddMonoidAlgebra (single)
open Turns.Reversal.ProjectionMoments (xi xi_eq omega_coeff)

variable {R K : Type*} [CommRing R] [CommRing K]

/-- At ρ=0, the active projection is minus the sum of negative powers. -/
def project (f : LaurentPolynomial R) : R :=
  f.coeff.sum fun j x => if j < 0 then -x else 0

theorem project_xi (f : LaurentPolynomial R) :
    project f = f.coeff.sum fun j x => x * constantCoeff (xi R j) := by
  apply Finsupp.sum_congr
  intro j _
  rw [xi_eq]
  split
  · rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, omega_coeff]
    simp
  · simp

theorem project_single (j : ℤ) (x : R) :
    project (single j x) = if j < 0 then -x else 0 := by
  rw [project, AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem project_add (f g : LaurentPolynomial R) : project (f+g) = project f + project g := by
  rw [project, AddMonoidAlgebra.coeff_add,Finsupp.sum_add_index' (by simp)]
  · rfl
  · intros
    split <;> simp [add_comm]

/-- Bound before logarithmic cancellations, even if d has nonzero constant term.
The multiplier c can include rational weights or further regular factors. -/
theorem mixed_bound (d g c : R⟦X⟧) (hg : constantCoeff g = 0) (a b n : ℕ)
    (hab : 2*n ≤ a+b) :
    coeff n (project (single ((a:ℤ)-b) (c*d^a*g^b))) = 0 := by
  rw [project_single]
  split
  · rw [map_neg,neg_eq_zero]
    refine (X_pow_dvd_iff (n := b)).mp ?_ n (by omega)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) _) _
  · exact map_zero _

variable [Algebra ℚ R]

theorem log_linear (s : R) (m : ℕ) :
    coeff m (logOf (1-C s*X)) = algebraMap ℚ R (-1/(m:ℚ))*s^m := by
  rw [Turns.Axis.coeff_log_complement _ (by simp)]
  rw [sum_eq_single_of_mem m (by simp)]
  · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self,mul_one]
  · intro j _ hj
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow,ite_eq_right (Ne.symm hj),mul_zero,mul_zero]

/-- Logarithm with a total degree marker, after removing the V-independent
normalization. Here d is the negative of the normalized V-coefficient. -/
def marked (d g : R) : (LaurentPolynomial R)⟦X⟧ :=
  (1-C (single 1 d)*X)*(1-C (single (-1) g)*X)

theorem proj_linear (s : R) (j : ℤ) (m : ℕ) :
    project (coeff m (logOf (1-C (single j s)*X))) =
    if (m:ℤ)*j < 0 then -(algebraMap ℚ R (-1/(m:ℚ))*s^m) else 0 := by
  rw [log_linear, AddMonoidAlgebra.single_pow, nsmul_eq_mul,
    ← RingHom.map_rat_algebraMap LaurentPolynomial.C]
  change project (single 0 _ * single _ _) = _
  rw [AddMonoidAlgebra.single_mul_single,zero_add,project_single]

theorem project_degree (d g : R) (m : ℕ) :
    project (coeff m (logOf (marked d g))) = -(algebraMap ℚ R (-1/(m:ℚ))*g^m) := by
  rw [marked, Turns.Axis.logOf_mul _ _ (by simp) (by simp),map_add,project_add,
    proj_linear,proj_linear]
  cases m <;> simp
  rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add]

variable [Algebra ℚ K]

theorem project_pullback (ι : R →+* K) (d : K⟦X⟧) (g : R⟦X⟧) (n m : ℕ) :
    coeff n (project (coeff m (logOf (marked d (PowerSeries.map ι g))))) =
      -ι (algebraMap ℚ R (-1/(m:ℚ)) * coeff n (g^m)) := by
  rw [project_degree,map_neg, ← RingHom.map_rat_algebraMap PowerSeries.C,
    coeff_C_mul, ← map_pow, coeff_map,map_mul, RingHom.map_rat_algebraMap]

/-- The full projection has coefficients in the image of the regular ring.
The value is independent of the upper cutoff as soon as N ≥ n. -/
theorem project_log (ι : R →+* K) (d : K⟦X⟧) (g : R⟦X⟧) (hg : constantCoeff g = 0)
    (n N : ℕ) (hn : n ≤ N) :
    ∑ m ∈ range (N+1), coeff n (project (coeff m (logOf (marked d (PowerSeries.map ι g))))) =
      ι (coeff n (-logOf (1-g))) := by
  rw [map_neg,Turns.Axis.coeff_log_complement _ hg,map_neg,map_sum,← sum_neg_distrib]
  simp only [project_pullback]
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right hn 1))
  intro m _ hm
  have h : coeff n (g^m) = 0 := X_pow_dvd_iff.mp
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) m) n (by simp only [mem_range] at hm; omega)
  rw [h,mul_zero,map_zero,neg_zero]

end Turns.ReversalMixed.Axis
