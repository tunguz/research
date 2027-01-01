import MagLimit
import PerMean
import ScaleSlopes
import ScaleLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Real inequalities for a subsequence of calibrated periodic cubes. -/
namespace Ising3D.Per
open Filter IsingI.Magnetic
open scoped Topology

/-- The finite relative deficit passes directly to the two limiting slopes. -/
theorem scale_comparison {p : ℝ → ℝ} {H : ℕ → ℝ} {φ : ℕ → ℕ}
    {A B q t u v : ℝ}
    (hH : ∀ᶠ n in atTop, 0 < H n) (hφ : StrictMono φ) (ht : 0 < t)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop (𝓝 (B * t^q)))
    (hb : Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * homogeneous (t * H (φ j))) atTop (𝓝 u))
    (hf : Tendsto (fun j => (φ j : ℝ)^3 * H (φ j) * periodicMean (t * H (φ j)) (φ j))
      atTop (𝓝 v))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h →
      periodicMean h n ≤ homogeneous h / (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0)))))) :
    u / (1 + Real.exp (A * (B * t^q))) ≤ u - v := by
  have hden := ((((hlim.comp hφ.tendsto_atTop).const_mul A).neg).rexp).const_add 1
  have h : v ≤ u / (1 + Real.exp (-(A * (B * t^q)))) := by
    apply le_of_tendsto_of_tendsto hf (hb.div hden (by positivity))
    filter_upwards [hφ.tendsto_atTop.eventually (hm.and hH)] with j hj
    simp only [Pi.div_apply, Function.comp_apply]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hj.1 _ (mul_pos ht hj.2))
      (mul_nonneg (by positivity) hj.2.le)
  rw [Real.exp_neg] at h
  apply le_trans _ (sub_le_sub_left h u)
  set x := Real.exp (A * (B * t^q))
  have hx : 0 < x := Real.exp_pos _
  apply le_of_eq
  field_simp
  ring

/-- Limit the integrated bound at the two fields 0 and t H_N. -/
theorem scale_pressure {p : ℝ → ℝ} {H : ℕ → ℝ} {φ : ℕ → ℕ}
    {A C B q t v : ℝ}
    (hH : ∀ᶠ n in atTop, 0 < H n) (hφ : StrictMono φ) (ht : 0 ≤ t)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop (𝓝 (B * t^q)))
    (hf : Tendsto (fun j => (φ j : ℝ)^3 *
      (pressure (t * H (φ j)) (φ j) - pressure 0 (φ j))) atTop (𝓝 v))
    (hu : ∀ᶠ n : ℕ in atTop, ∀ h, 0 ≤ excess p n h ∧ excess p n h ≤ C)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
      1 / A * Real.log (2 / (1 + Real.exp (-(A * ((n:ℝ)^3 * (p y - p 0)))))) ≤
        excess p n 0 - excess p n y) :
    1 / A * Real.log (2 / (1 + Real.exp (-(A * (B * t^q))))) ≤ B*t^q - v ∧
      B*t^q - v ≤ C := by
  have hx := hlim.comp hφ.tendsto_atTop
  have hv : Tendsto (fun j => excess p (φ j) 0 - excess p (φ j) (t * H (φ j)))
      atTop (𝓝 (B*t^q - v)) := by
    apply (hx.sub hf).congr'
    filter_upwards with j
    simp only [Function.comp_apply, excess]
    ring
  constructor
  · have ha := (((hx.const_mul A).neg).rexp).const_add 1
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    apply le_of_tendsto_of_tendsto (((htwo.div ha (by positivity)).log (by positivity)).const_mul
      (1 / A)) hv
    filter_upwards [hφ.tendsto_atTop.eventually (hd.and hH)] with j hj
    exact hj.1 _ (mul_nonneg ht hj.2.le)
  · apply le_of_tendsto hv
    filter_upwards [hφ.tendsto_atTop.eventually hu] with j hj
    exact (sub_le_self _ (hj _).1).trans (hj 0).2

end Ising3D.Per
