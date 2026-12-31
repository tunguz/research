import Turns.CommonCutoff
import Turns.FixedMultiplier
import Turns.ReversalStraightComplete

/-!
# Exclusion of two-state rules with a common internal rotation action

A separate basis change is allowed on each ray. In the resulting gauge
one internal matrix must implement each proper rotation on all rays.
-/
namespace Turns
open Walk Reversal.Straight

/-- The repeated-root chart at three is empty, including the straight branch. -/
theorem no_repeated {Q : ℚ} (hQ : Q ≠ 0) :
    IsEmpty (Reversal.Poles.RepeatScaled Q ℂ_[3]) :=
  (Taylor.identities ℂ_[3]).empty hQ

/-- One cutoff for all complex multipliers and all gauges. -/
theorem common_finite : CommonFinite :=
  (Taylor.identities ℂ_[3]).finite

/-- The ten-parameter family, with unrestricted reversals. -/
theorem no_uniform (μ : ℂ) (A B C : Mat ℂ) :
    μ • ctLogDet (rule A C fun _ _ => B) ≠
      PowerSeries.map (algebraMap ℚ ℂ) Pressure.series :=
  (Taylor.identities ℂ_[3]).no_uniform μ A B C

/-- Direct specialization without the general rationality step. -/
theorem quarter_excluded (A B C : Mat ℂ) :
    (1/4 : ℂ) • ctLogDet (rule A C fun _ _ => B) ≠
      PowerSeries.map (algebraMap ℚ ℂ) Pressure.series :=
  (Taylor.identities ℂ_[3]).quarter A B C

/-- Uniform moment obstruction in arbitrary characteristic-zero fields. -/
theorem no_uniform_match {K : Type*} [Field K] [CharZero K] (μ : K) (A B C : Mat K) :
    ¬ Matches Pressure.coeff μ (rule A C fun _ _ => B) :=
  (Taylor.identities ℂ_[3]).no_match μ A B C

/-- Direction-dependent turns with a common internal action after gauge. -/
theorem no_common (μ : ℂ) (T : Blocks ℂ) (P : Ray → (Mat ℂ)ˣ)
    (hP : Cube.CommonAction (Walk.gauge P T)) :
    μ • ctLogDet T ≠ PowerSeries.map (algebraMap ℚ ℂ) Pressure.series :=
  common_finite.excludes μ T P hP

/-- A finite discrepancy in the actual pressure coefficients. -/
theorem common_discrepancy :
    ∃ N : ℕ, ∀ (μ : ℂ) (T : Blocks ℂ) (P : Ray → (Mat ℂ)ˣ),
      Cube.CommonAction (Walk.gauge P T) → ∃ k ≤ N,
      PowerSeries.coeff k (μ • ctLogDet T) ≠
        PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ ℂ) Pressure.series) :=
  common_finite.discrepancy

/-- The first impossible order is even and at least fourteen. -/
theorem common_cutoff :
    ∃ m : ℕ, 7 ≤ m ∧ ∀ n, CommonFit n ↔ n < 2*m :=
  common_finite.sharp

end Turns
