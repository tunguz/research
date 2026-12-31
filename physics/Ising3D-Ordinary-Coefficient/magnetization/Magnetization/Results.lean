import Magnetization.AppendixA
import Magnetization.Coupling
import Magnetization.Main
import Magnetization.Marked
import Magnetization.Response

/-!
# Spontaneous magnetization from one signed ordinary coefficient

The main results of Section 1, with all analytic inputs proved for the
simple cubic lattice. The only parameter of the boxed formula is K > 0.
See `response_couplings` for the supremum expressed in K coordinates.
-/

open Filter Topology IsingGalois

namespace Magnetization

/-- The explicit-constant proof via translated dyadic flows. -/
theorem uniform_response_flow : FieldEstimate :=
  field_estimate_of_pointwise response_upper

/-- The main coefficient theorem uses the switching and Fourier proofs. -/
theorem uniform_response : FieldEstimate :=
  AppendixA.uniform_response

/-- The field estimate of Appendix A, including the lower bound. -/
theorem field_response_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1,
      0 ≤ response h ∧ response h ≤ C * fieldRate h :=
  AppendixA.response_estimate

theorem ordinary_coefficient : UniformEstimate :=
  ordinary_of_field uniform_response

/-- Section 1. The constants are chosen before the order and the temperature. -/
theorem main_theorem :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ n : ℕ, 0 < n →
      sSup ((fun y => |entry n (column n y) - M y|) '' Set.Ico (0:ℝ) 1)
        ≤ A₁ * response (1 / Real.sqrt n) ∧
      A₁ * response (1 / Real.sqrt n) ≤ A₂ * rate n :=
  ordinary_coefficient.sup_bound

theorem uniform_limit :
    TendstoUniformlyOn (fun n y => entry n (column n y)) M atTop (Set.Ico (0:ℝ) 1) :=
  ordinary_coefficient.uniform

/-- The boxed formula in the paper, in the original coupling coordinate. -/
theorem spontaneous_magnetization {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n:ℝ) / (Real.exp (4*K)-1)⌋₊
      2 * ((Bpoly n).coeff k : ℝ) /
        (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)))
      atTop (𝓝 (spontaneousMag (Real.exp (-4*K)))) :=
  ordinary_coefficient.at_coupling hK

/-- The same limit with an executable integer numerator from a finite torus. -/
theorem spontaneous_magnetization_counting {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n:ℝ) / (Real.exp (4*K)-1)⌋₊
      2 * (torusCoefficient n k : ℝ) /
        (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)))
      atTop (𝓝 (spontaneousMag (Real.exp (-4*K)))) :=
  ordinary_coefficient.at_coupling_counting hK

theorem grid_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n →
      ∀ k : ℕ, |entry n k - M (node n k)| ≤ B * rate n :=
  ordinary_coefficient.grid

theorem continuous_spontaneous : ContinuousOn M (Set.Icc 0 1) :=
  continuous_of_row_bound row_error uniform_response

theorem moving_limit {k : ℕ → ℕ} {y : ℝ}
    (hy : Tendsto (fun n => node n (k n)) atTop (𝓝 y)) :
    Tendsto (fun n => entry n (k n)) atTop (𝓝 (M y)) :=
  moving_of_field uniform_response hy

theorem ordered_positivity {S : Set ℝ} (hc : IsCompact S) (hS : S ⊆ Set.Icc 0 1)
    (hp : ∀ y ∈ S, 0 < M y) :
    ∀ᶠ n in atTop, ∀ k : ℕ, node n k ∈ S → 0 < (Bpoly n).coeff k :=
  ordinary_coefficient.eventually_positive hc (continuous_spontaneous.mono hS) hp

/-- Section 2. Uniform convergence of the Bernstein entries at their grid points. -/
theorem wang_limit :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j ≤ 6*n,
      |Pairs.wang n j (ordinary n) - M ((1 - j/(6*(n:ℝ)))^2)| < ε :=
  wang_of_field uniform_response

end Magnetization
