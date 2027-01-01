import IsingI.Wall.Basic
import IsingI.Magnetic.Thermodynamic
import QFTModel.Ising3D.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Scaling-limit statement in terms of finite Gibbs weights.
This reference imports no local proof modules. -/
namespace Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter IsingI.Magnetic
open scoped Topology

open MeasureTheory

def expected_scaling_limit : Prop :=
  let K (n : ℕ) (x y : Fin 3 → ZMod n) :=
    ∑ i : Fin 3, if y = x + Pi.single i 1 then criticalBeta else 0
  let f (h : ℝ) (n : ℕ) := if hn : n = 0 then (0 : ℝ) else
    letI : NeZero n := ⟨hn⟩
    Real.log (DSS.part (K n) (fun _ => h)) / (n : ℝ)^3
  let m (h : ℝ) (n : ℕ) := if hn : n = 0 then (0 : ℝ) else
    letI : NeZero n := ⟨hn⟩
    (∑ x, DSS.mean (K n) (fun _ => h) x) / (n : ℝ)^3
  let M (n : ℕ) (a : ℝ) (z : ℂ) : ℂ := if hn : n = 0 then 1 else
    letI : NeZero n := ⟨hn⟩
    (∑ σ : (Fin 3 → ZMod n) → Bool, (DSS.mass (K n) 0 σ : ℂ) *
      Complex.exp (z * ((a * ∑ x, DSS.sgn (σ x) : ℝ) : ℂ))) / (DSS.part (K n) (fun _ => 0) : ℂ)
  let D (p : ℝ → ℝ) (n : ℕ) (h : ℝ) := (n : ℝ)^3 * (f h n - p h)
  let response (L : ℂ → ℂ) (t : ℝ) := (deriv L (t : ℂ)).re / (L t).re
    ∃ (p : ℝ → ℝ) (A C : ℝ) (ν : QFTModel.Ising3D.CriticalState) (w : QFTModel.Ising3D.NormalizationTest) (δ B : ℝ),
    let H := fun n : ℕ => ((n:ℝ)^3 * QFTModel.Ising3D.normalization ν w (n : ℝ)⁻¹)⁻¹
    let q := 1 + δ⁻¹
    let X := fun (n : ℕ) (h : ℝ) => (n : ℝ)^3 * (p h - p 0)
    0 < A ∧ 0 < C ∧ 3 < δ ∧ δ < 5 ∧ 0 < B ∧
    (∀ h, Tendsto (fun r : ℕ => Real.log (DSS.part (IsingI.Wall.J (box r)) (fun _ => h)) /
      ((box r).card : ℝ)) atTop (𝓝 (p h))) ∧
    (∀ h, Tendsto (f h) atTop (𝓝 (p h))) ∧
    Tendsto H atTop (𝓝[>] 0) ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => X n (t * H n)) atTop (𝓝 (B*t^q))) ∧
    (∀ᶠ n : ℕ in atTop,
      (∀ h, 0 ≤ D p n h ∧ D p n h ≤ C) ∧
      (∀ h : ℝ, 0 < h → m h n ≤ homogeneous h / (1 + Real.exp (-(A * X n h)))) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y →
        1 / A * Real.log ((1 + Real.exp (-(A * X n x))) / (1 + Real.exp (-(A * X n y))))
          ≤ D p n x - D p n y) ∧
      (∀ h : ℝ, 1 / A * Real.log (1 + Real.exp (-(A * X n h))) ≤ D p n h)) ∧
    (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformly (fun j => M (ψ (φ j)) (H (ψ (φ j)))) f atTop) ∧
    ∀ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ →
      TendstoLocallyUniformly (fun j => M (φ j) (H (φ j))) f atTop →
      let G := fun t : ℝ => B * t^q - Real.log (f t).re
      let u := fun t : ℝ => B * q * t^(q-1)
      let g := fun t : ℝ => u t - response f t
      Differentiable ℂ f ∧ f 0 = 1 ∧ (∀ t : ℝ, 1 ≤ (f t).re ∧ (f t).im = 0) ∧
      G 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun j => D p (φ j) 0 - D p (φ j) (t * H (φ j))) atTop (𝓝 (G t)) ∧
        1 / A * Real.log (2 / (1 + Real.exp (-(A * (B * t^q))))) ≤ G t ∧ G t ≤ C) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 (u t)) ∧
        Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * m (t * H (φ j)) (φ j))
          atTop (𝓝 (response f t)) ∧
        HasDerivAt G (g t) t ∧ 0 < u t / (1 + Real.exp (A * (B*t^q))) ∧
        u t / (1 + Real.exp (A * (B*t^q))) ≤ g t) ∧
      IntegrableOn g (Set.Ioi 0) ∧ Real.log 2 / A ≤ (∫ t in Set.Ioi (0 : ℝ), g t) ∧
      (∫ t in Set.Ioi (0 : ℝ), g t) ≤ C

end Ising3D
