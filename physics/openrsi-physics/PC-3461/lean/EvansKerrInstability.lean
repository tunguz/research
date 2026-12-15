import EvansRealLie

/-! The growing mode in the real coordinates of the exterior. Arbitrary
rotations may accompany the time translation. The vector fields in the
gauge exclusion are ordinary C¹ functions with the two Hopf periods. -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans
open Symbol Geometry

def BiaxialGrowth (s : Rate) (H : MetricField) : Prop :=
  ∀ T : ℝ, ∀ x ∈ chartInterior, ∀ y : RealChart,
    y 4 = x 4 → y 2 = x 2 → y 0 = x 0 + Kerr.ω*T →
    chartLift s H y = Real.exp (s.val*T) • chartLift s H x

theorem biaxial_growth {s : Rate} {H : MetricField} (h : ExteriorMode s H) :
    BiaxialGrowth s H := by
  intro T x hx y hr hm ht
  have hy : y ∈ chartInterior := ⟨hr.symm ▸ hx.1,hm.symm ▸ hx.2⟩
  have he : chartPoint s y = chartPoint s x := by
    simp [chartPoint,hy,hx,hr,hm]
  have hω := Kerr.ω_pos.ne'
  have hs := fun t => h.separated t (chartPoint s x) (chartPoint_eq s hx).2.2
  have ha := hs (x 0/Kerr.ω)
  have hb := hs (T+x 0/Kerr.ω)
  rw [mul_div_cancel₀ _ hω] at ha
  rw [mul_add,mul_div_cancel₀ _ hω,mul_add s.val,Real.exp_add,mul_smul,← ha,add_comm] at hb
  rw [chartLift,chartLift,he,ht,hb]

def NonGauge (s : Rate) (H : MetricField) : Prop :=
  ∀ d ∈ Ioc (0:ℝ) 1, ∀ X : Idx → RealChart → ℝ,
    (∀ k, ContDiffOn ℝ 1 (X k) (realPatch d)) →
    (∀ k, hopfPeriodic d (X k)) → ¬ realizesMetric d s H X

/-- At least one real growing gravitational mode with regular axes,
smooth exterior-side future horizon and fixed conformal boundary metric.
The rate and reciprocal are in units of the nonrotating boundary clock. -/
theorem kerr_mode_instability :
    ∃ s : Rate, s.val ∈ Ioo lo hi ∧ 0 < s.val ∧
      354584 / 1000 < 1 / s.val ∧ 1 / s.val < 354585 / 1000 ∧
      ∃ H : MetricField, ExteriorMode s H ∧ BiaxialGrowth s H ∧ NonGauge s H := by
  obtain ⟨s,hs,hpos,hl,hr,H,h⟩ := verified_kerr_instability
  exact ⟨s,hs,hpos,hl,hr,H,h,biaxial_growth h,fun _ hd _ => exterior_no_real h hd⟩

#print axioms biaxial_growth
#print axioms kerr_mode_instability
end PC3461.Evans
