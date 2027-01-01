import IsingI.Wall.Basic
import IsingI.Magnetic.Thermodynamic
import QFTModel.Ising3D.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Standalone statement of the uniform deficit in terms of the Gibbs
mean and partition function. This file imports no local proof module. -/
namespace Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter IsingI.Magnetic
open scoped Topology

def expected_uniform_deficit : Prop :=
  let K (n : ℕ) (x y : Fin 3 → ZMod n) :=
    ∑ i : Fin 3, if y = x + Pi.single i 1 then criticalBeta else 0
  let f (h : ℝ) (n : ℕ) := if hn : n = 0 then (0 : ℝ) else
    letI : NeZero n := ⟨hn⟩
    Real.log (DSS.part (K n) (fun _ => h)) / (n : ℝ)^3
  let m (h : ℝ) (n : ℕ) := if hn : n = 0 then (0 : ℝ) else
    letI : NeZero n := ⟨hn⟩
    (∑ x, DSS.mean (K n) (fun _ => h) x) / (n : ℝ)^3
  ∃ (p : ℝ → ℝ) (A : ℝ),
    let U (n : ℕ) (h : ℝ) := (n:ℝ)^3 * (p h - p 0)
    let D (n : ℕ) (h : ℝ) := (n:ℝ)^3 * (f h n - p h)
    0 < A ∧
    (∀ h, Tendsto (fun r : ℕ => Real.log (DSS.part (IsingI.Wall.J (box r)) (fun _ => h)) /
      ((box r).card : ℝ)) atTop (𝓝 (p h))) ∧
    (∀ h, Tendsto (f h) atTop (𝓝 (p h))) ∧
    (∀ h : ℝ, 0 < h → 0 < homogeneous h) ∧
    (∀ᶠ n : ℕ in atTop,
      (∀ h : ℝ, 0 < h → m h n ≤ homogeneous h / (1 + Real.exp (-(A * U n h)))) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b →
        1 / A * Real.log ((1 + Real.exp (-(A * U n a))) / (1 + Real.exp (-(A * U n b))))
          ≤ D n a - D n b) ∧
      (∀ h : ℝ, 1 / A * Real.log (1 + Real.exp (-(A * U n h))) ≤ D n h)) ∧
    ∃ (ν : QFTModel.Ising3D.CriticalState) (w : QFTModel.Ising3D.NormalizationTest)
      (δ B : ℝ),
      let H (n : ℕ) := ((n : ℝ)^3 * QFTModel.Ising3D.normalization ν w (n : ℝ)⁻¹)⁻¹
      3 < δ ∧ δ < 5 ∧ 0 < B ∧ Tendsto H atTop (𝓝[>] 0) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun h : ℝ => homogeneous (t * h) / homogeneous h)
        (𝓝[>] 0) (𝓝 (t ^ δ⁻¹))) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => U n (t * H n))
        atTop (𝓝 (B * t^(1 + δ⁻¹)))) ∧
      ∀ T : ℝ, 0 < T → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ n : ℕ in atTop,
        (∀ h : ℝ, 0 < h → h ≤ T * H n → m h n / homogeneous h ≤ 1 - ε) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T * H n →
          ε * ((n:ℝ)^3 * (p b - p a)) ≤ D n a - D n b)

end Ising3D
