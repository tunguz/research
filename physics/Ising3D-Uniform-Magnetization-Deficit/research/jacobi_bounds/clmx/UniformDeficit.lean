import PeriodicPressure
import MagProbe
import DefPoint
import DefChi
import DefSus
import DefProfile
import DefWindow

/-!
# A uniform magnetization deficit on critical periodic cubes

The side threshold precedes the quantifier over the field. The same
constant works at all pairs of endpoints. Only the last assertion,
a relative gap on the calibrated scale, uses a window-dependent threshold.
-/

namespace Ising3D
open Per Filter IsingI.Magnetic QFTModel.Ising3D
open scoped Topology

/-- The per-site signed mean on a periodic cube has an explicit relative
deficit against the bulk mean. The two pressure bounds use the same A. -/
theorem uniform_magnetization_deficit :
    ∃ (p : ℝ → ℝ) (A : ℝ),
      let X := fun (n : ℕ) (h : ℝ) => (n : ℝ)^3 * (p h - p 0)
      0 < A ∧
      (∀ h, Tendsto (freePressure h) atTop (𝓝 (p h))) ∧
      (∀ h, Tendsto (pressure h) atTop (𝓝 (p h))) ∧
      (∀ h : ℝ, 0 < h → 0 < homogeneous h) ∧
      (∀ᶠ n : ℕ in atTop,
        (∀ h : ℝ, 0 < h →
          periodicMean h n ≤ homogeneous h / (1 + Real.exp (-(A * X n h)))) ∧
        (∀ x y : ℝ, 0 ≤ x → x ≤ y →
          1 / A * Real.log ((1 + Real.exp (-(A * X n x))) / (1 + Real.exp (-(A * X n y))))
            ≤ excess p n x - excess p n y) ∧
        (∀ h : ℝ, 1 / A * Real.log (1 + Real.exp (-(A * X n h))) ≤ excess p n h)) ∧
      ∃ (ν : CriticalState) (w : NormalizationTest) (δ B : ℝ),
        let H := probeField ν w
        3 < δ ∧ δ < 5 ∧ 0 < B ∧ Tendsto H atTop (𝓝[>] 0) ∧
        (∀ t : ℝ, 0 < t → Tendsto (fun h : ℝ => homogeneous (t * h) / homogeneous h)
          (𝓝[>] 0) (𝓝 (t ^ δ⁻¹))) ∧
        (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => X n (t * H n))
          atTop (𝓝 (B * t^(1 + δ⁻¹)))) ∧
        ∀ T : ℝ, 0 < T → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ n : ℕ in atTop,
          (∀ h : ℝ, 0 < h → h ≤ T * H n → periodicMean h n / homogeneous h ≤ 1 - ε) ∧
          (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T * H n →
            ε * ((n:ℝ)^3 * (p y - p x)) ≤ excess p n x - excess p n y) := by
  obtain ⟨p,C,_,hfree,hp,hs,hu⟩ := periodic_pressure_uniform
  obtain ⟨ν,w,δ,B,hδ,hδ',hB,hH,hlim,hr⟩ := bulk_probe hp
  obtain ⟨_,_,_,hpos,_⟩ := critical_isotherm_regular_variation
  let H := probeField ν w
  have hH' : ∀ᶠ n in atTop, 0 < H n := (tendsto_nhdsWithin_iff.mp hH).2
  have hq : 1 + δ⁻¹ < 2 := by
    linarith only [inv_lt_one_of_one_lt₀ (show 1 < δ by linarith)]
  obtain ⟨j,hj⟩ := sus_double hp hs hu hB hq hH' hlim mean_le_chi chi_bound
  let A := 2 * ((2:ℝ)^j)^3
  have hA : 0 < A := by unfold A; positivity
  have hpt : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h →
      periodicMean h n ≤ homogeneous h / (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0))))) := by
    filter_upwards [hj,eventually_gt_atTop 0] with n hχ hn
    let _ : NeZero n := ⟨hn.ne'⟩
    exact pointwise_deficit hp n j hχ
  refine ⟨p,A,hA,hfree,hp,fun h hh => (hpos h hh).1,?_,ν,w,δ,B,hδ,hδ',hB,hH,hr,hlim,?_⟩
  · filter_upwards [hpt,eventually_gt_atTop 0] with n hm hn
    exact ⟨hm,integrated_deficit hp hA hn hm,deficit_profile hp hs hA hn hm⟩
  intro T hT
  let M := B * T^(1 + δ⁻¹) + 1
  have hupper := (hlim T hT.le).eventually_lt_const (lt_add_of_pos_right _ one_pos)
  refine ⟨1 / (1 + Real.exp (A*M)), by positivity, ?_, ?_⟩
  · exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (Real.exp_pos _))
  filter_upwards [hpt,eventually_gt_atTop 0,hupper] with n hm hn hR
  exact deficit_window hp hA hn hm (M := M) hR.le

end Ising3D

#print axioms Ising3D.uniform_magnetization_deficit
