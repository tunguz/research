import Magnetization.BTestLaw
import Magnetization.TorusGraph
import Magnetization.FourierQuadVar

/-!
# The variance test for arbitrary weights in Appendix A

We first test by any odd observable of the spins on a marked set, centering
at its mean under the original Gibbs law. The result for a linear combination
keeps all real weights, even when the one-site means depend on the site.
On the torus a vector of mass one has mean equal to the pressure derivative.
-/

namespace Magnetization
open Ising3D Finset
noncomputable section

namespace SpinGraph

variable {V : Type} [DecidableEq V]

/-- Average under the original finite-volume spin distribution. -/
def graphAverage (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (X : Finset V → ℝ) : ℝ :=
  (∑ s ∈ A.powerset, X s * boltz E K h A s) / part E K h A

/-- Second centered moment, expressed through the two raw moments. -/
def graphVariance (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (X : Finset V → ℝ) : ℝ :=
  graphAverage E K h A (fun s => X s ^ 2) - graphAverage E K h A X ^ 2

theorem graphVariance_centered (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (X : Finset V → ℝ) :
    graphVariance E K h A X =
      graphAverage E K h A (fun s => (graphAverage E K h A X - X s)^2) := by
  let m := graphAverage E K h A X
  have hcen : graphAverage E K h A (fun s => (m - X s)^2) =
      graphAverage E K h A (fun s => X s ^ 2) - 2 * m * graphAverage E K h A X + m ^ 2 := by
    calc
      _ = ((∑ s ∈ A.powerset, X s ^ 2 * boltz E K h A s) -
          2 * m * (∑ s ∈ A.powerset, X s * boltz E K h A s) +
          m ^ 2 * part E K h A) / part E K h A := by
        unfold graphAverage
        congr 1
        simp only [part, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring
      _ = _ := by
        rw [add_div, sub_div, mul_div_assoc, mul_div_assoc, div_self (part_pos E K h A).ne',
          mul_one]
        rfl
  rw [graphVariance, hcen]
  unfold m
  ring

private theorem odd_test (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) (ht : T ⊆ A) (m : ℝ) (X : Finset V → ℝ)
    (hX : ∀ u ⊆ T, X (T \ u) = -X u) :
    |m| * miss E K h A T ≤ Real.sqrt (∑ u ∈ T.powerset, (m - X u)^2 * law E K h A T u) := by
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm]
    exact (oddCopies E hK hh A T ht m X hX).bound hm
  · rw [abs_of_nonpos hm]
    have ht' := (oddCopies E hK hh A T ht (-m) (fun u => -X u)
      (fun u hu => congrArg Neg.neg (hX u hu))).bound (neg_nonneg.mpr hm)
    simpa only [neg_sub_neg, sub_sq_comm (X _) m] using ht'

/-- A local odd observable may be chosen separately for each marked set. -/
theorem odd_variance_test (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) (ht : T ⊆ A) (X : Finset V → ℝ)
    (hX : ∀ u ⊆ T, X (T \ u) = -X u) (hloc : ∀ s, X (s ∩ T) = X s) :
    |graphAverage E K h A X| * miss E K h A T ≤ Real.sqrt (graphVariance E K h A X) := by
  apply (odd_test E hK hh A T ht (graphAverage E K h A X) X hX).trans_eq
  rw [graphVariance_centered, law_sum E K h A T (fun u => (graphAverage E K h A X - X u)^2)]
  simp only [hloc, graphAverage]

theorem graphAverage_weighted (E : Finset (V × V)) (K h : ℝ) (A T : Finset V)
    (b : V → ℝ) :
    graphAverage E K h A (fun s => ∑ i ∈ T, b i * spin s i) =
      ∑ i ∈ T, b i * mean E K h A i := by
  simp only [graphAverage, mean, meanNum, sum_mul, ← mul_div_assoc, ← sum_div, mul_sum, mul_assoc]
  rw [sum_comm]

/-- The test on a finite graph, without translation invariance or a sign
condition on the weights. -/
theorem graph_variance_test (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) (ht : T ⊆ A) (b : V → ℝ) :
    |∑ i ∈ T, b i * mean E K h A i| * miss E K h A T ≤
      Real.sqrt (graphVariance E K h A (fun s => ∑ i ∈ T, b i * spin s i)) := by
  rw [← graphAverage_weighted]
  apply odd_variance_test E hK hh A T ht
  · intro u _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [siteField_spin_sdiff T u hi, mul_neg]
  · intro s
    exact sum_congr rfl fun i hi => by simp [spin, hi]

end SpinGraph

open SpinGraph

theorem graphAverage_torus {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K h : ℝ)
    (X : Finset (InfraSite L) → ℝ) :
    graphAverage (torusEdges L) K h univ X = p2E_gibbs L K h X := by
  simp only [graphAverage, powerset_univ, torus_boltz hL, torus_part hL, p2E_gibbs]

/-- Homogeneous form of the variance test. Signed weights and arbitrary mass
are permitted. Both moments are computed in the original torus Gibbs law. -/
theorem torus_variance_test_weighted {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (N : ℕ) (T : Finset (InfraSite (2 * (N + 2)))) (b : InfraSite (2 * (N + 2)) → ℝ)
    (hb : ∀ i, i ∉ T → b i = 0) :
    |(∑ i, b i) * torusMag K N h| * miss (torusEdges (2 * (N + 2))) K h univ T ≤
      Real.sqrt (Fourier.spinVar K h b) := by
  have hL : 3 ≤ 2 * (N + 2) := by omega
  have hsum : (∑ i ∈ T, b i) = ∑ i, b i :=
    sum_subset (subset_univ _) fun i _ hi => hb i hi
  have hx (s : Finset (InfraSite (2 * (N + 2)))) :
      (∑ i ∈ T, b i * spin s i) = ∑ i, b i * spin s i :=
    sum_subset (subset_univ _) fun i _ hi => by rw [hb i hi, zero_mul]
  have test := graph_variance_test (torusEdges (2 * (N + 2))) hK hh univ T (subset_univ _) b
  simp only [mean, torus_mean, ← sum_mul, hsum, graphVariance, graphAverage_torus hL, hx] at test
  exact test

/-- Equation (test) of Appendix A. Every probability vector supported on `T`
is admissible. In fact the proof uses only its support and total mass. -/
theorem torus_variance_test {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (N : ℕ) (T : Finset (InfraSite (2 * (N + 2)))) (b : InfraSite (2 * (N + 2)) → ℝ)
    (hb : ∀ i, i ∉ T → b i = 0) (hb1 : ∑ i, b i = 1) :
    torusMag K N h * miss (torusEdges (2 * (N + 2))) K h univ T ≤
      Real.sqrt (Fourier.spinVar K h b) := by
  have test := torus_variance_test_weighted hK hh N T b hb
  rw [hb1, one_mul] at test
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) ?_).trans test
  rw [miss_eq_affinity _ hK hh]
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _

end
end Magnetization
