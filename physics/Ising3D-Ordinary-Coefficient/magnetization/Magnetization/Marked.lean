import Magnetization.MarkedCounts
import Magnetization.Limits
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree

/-!
# The ordinary coefficient from one finite marked graph

The finite prescription of Section 3 uses the side `2n + 1` periodic torus.
LLQS volume independence identifies all the required coefficients there.
The final formula holds for any marked site and any column, including columns
beyond the polynomial degree.
-/

open IsingGalois Polynomial Filter Topology
open scoped PowerSeries

namespace Magnetization

theorem marked_stabilizes (n : ℕ) (o : Torus (2*n+1)) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 n) :
    -(PowerSeries.coeff j (markedSeries (2*n+1) o)).map (Int.castRingHom ℚ) = G j := by
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
  rw [marked_newton, G]
  exact volume_independence j hj₀ _ _ (by omega) (by omega)

/-- The paper's finite prescription, with both coefficient extractions over ℤ. -/
theorem finite_prescription {n : ℕ} (hn : 0 < n) (k : ℕ) (o : Torus (2*n+1)) :
    ordinary n k = ↑(unmarked n k - jointCoeff n k (markedSeries (2*n+1) o)) := by
  obtain ⟨P, hP, hB, _⟩ := divisibility_and_degree n hn
  rw [jointCoeff_eq hn k _ (marked_zero _ o) (marked_stabilizes n o) P hP]
  simp [ordinary, hB, coeff_map]

/-- Equivalently the integer can be obtained by a finite recursion applied
to the two tables of counts of occupied sets. -/
theorem ordinary_eq_finiteCoefficient {n : ℕ} (hn : 0 < n) (k : ℕ) (o : Torus (2*n+1)) :
    ordinary n k = ↑(finiteCoefficient (graphTable (QV (2*n+1)))
      (graphTable (markedQ (torusGraph (2*n+1)) o)) n k) := by
  rw [finiteCoefficient_eq _ o hn k, finite_prescription hn k o]

/-- The executable integer algorithm returns the ordinary LLQS coefficient.
The formula is valid for every column, including zero. -/
theorem ordinary_eq_torusCoefficient {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ordinary n k = torusCoefficient n k := by
  rw [torusCoefficient, activityTable_eq, markedActivityTable_eq]
  exact ordinary_eq_finiteCoefficient hn k 0

/-- The single-coefficient limit, using only finite counting in the numerator. -/
theorem UniformEstimate.at_coupling_counting (h : UniformEstimate) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦
      let k := ⌊(n:ℝ) / (Real.exp (4*K)-1)⌋₊
      2 * (torusCoefficient n k : ℝ) /
        (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)))
      atTop (𝓝 (spontaneousMag (Real.exp (-4*K)))) := by
  refine (h.at_coupling hK).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [← ordinary_eq_torusCoefficient hn, ordinary]

end Magnetization
