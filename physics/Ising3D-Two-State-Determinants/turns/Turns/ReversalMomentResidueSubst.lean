import Turns.ReversalRepeatDegreeTranspose
import Turns.ReversalMomentResidueSubstBonds

/-!
# Moving the parameter expansion back to the walk determinant

The three removed factors D have logarithms of zero constant term
in the walk phases. After removing them, the normalized symbol has
constant term one in both variables. Thus at each bidegree the two
orders of expanding the logarithm agree by finite coefficient identities.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Walk ReversalTensor RepeatDegree

variable {K : Type*} [CommRing K]

def atZero : Laurent K →+ K where
  toFun a := a.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Algebra ℚ K]

theorem log_ray (b : Bool) (i : Fin 3) (n : ℕ) :
    atZero (coeff n (logOf (1 - weight (R:=K) b i))) = 0 := by
  rw [Axis.coeff_log_complement _ (weight0 b i), map_sum]
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases hk : k = 0
  · simp [hk]
  have he : (0 : Site) ≠ k • step (i,b) := by
    intro h
    have hh := congrFun h i
    cases b <;> simp [step, hk] at hh; omega
  rw [weight, mul_comm X, mul_pow, ← map_pow C, coeff_C_mul_X_pow]
  split
  · rw [← Algebra.smul_def, map_rat_smul, AddMonoidAlgebra.single_pow]
    change _ • (AddMonoidAlgebra.single _ (1^k : K)).coeff (0:Site) = 0
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he,smul_zero]
  · rw [mul_zero,map_zero]

theorem log_bondD (i : Fin 3) (n : ℕ) :
    atZero (coeff n (logOf (bondD (K:=K) i))) = 0 := by
  rw [bondD_split, Axis.logOf_mul _ _ (by simp [weight0]) (by simp [weight0]),
    map_add, map_add, log_ray, log_ray, add_zero]

def denominator (K : Type*) [CommRing K] : Bond K := bondD 0 * bondD 1 * bondD 2

omit [Algebra ℚ K] in
@[simp] theorem denominator_zero : constantCoeff (denominator K) = 1 := by
  simp [denominator]

theorem log_denominator (n : ℕ) : atZero (coeff n (logOf (denominator K))) = 0 := by
  rw [denominator, Axis.logOf_mul _ _ (by simp) (by simp), Axis.logOf_mul _ _ (by simp) (by simp),
    map_add, map_add, map_add, map_add, log_bondD, log_bondD, log_bondD, zero_add, zero_add]

theorem log_denominator_lift (m n : ℕ) :
    atZero (coeff m (coeff n (logOf (PowerSeries.map C (denominator K))))) = 0 := by
  rw [log_map _ _ denominator_zero, coeff_map, coeff_C]
  split
  · exact log_denominator n
  · exact map_zero _

/-- P has the bond variable on the outside. R has the parameter variable
on the outside. The identity before taking logarithms is given with all
denominators cleared. -/
theorem project_log {P R : (Bond K)⟦X⟧} (hp : constantCoeff P = 1) (hr : constantCoeff R = 1)
    (he : transpose _ P = C (denominator K) * R) (m n : ℕ) :
    (coeff m (coeff n (logOf P))).coeff 0 = (coeff n (coeff m (logOf R))).coeff 0 := by
  have h := congrArg (transpose _) he
  rw [transpose_involution,map_mul,transpose_C] at h
  have hd : constantCoeff (PowerSeries.map C (denominator K)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      denominator_zero,map_one]
  have ht : constantCoeff (transpose _ R) = 1 := by
    rwa [h, map_mul, hd, one_mul] at hp
  change atZero (coeff m (coeff n (logOf P))) = atZero (coeff n (coeff m (logOf R)))
  rw [h, Axis.logOf_mul _ _ hd ht, ← transpose_log _ hr ht,
    map_add, map_add, map_add, log_denominator_lift, zero_add, coeff_transpose]

end Turns.ReversalMoment.Cone
