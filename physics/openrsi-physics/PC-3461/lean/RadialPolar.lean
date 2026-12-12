import RadialBasis

/- Construct the Cartesian polar chart required for proper-distance
regularity. The only matching hypothesis is equality of the metric
and one-form coefficients on the inward ray. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Orbit Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

namespace Spin

theorem disk_small {R ε : ℝ} (hr : 0<R) (he : R≤ε) {z : Base} (hz : z ∈ Polar.disk R) :
    z ∈ Metric.ball 0 ε := by
  change z.1^2+z.2^2 < R^2 at hz
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply lt_of_lt_of_le _ he
  rw [max_lt_iff,abs_lt,abs_lt]
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

theorem disk_neg {R : ℝ} {z : Base} (hz : z ∈ Polar.disk R) : -z ∈ Polar.disk R := by
  change z.1^2+z.2^2 < R^2 at hz
  change (-z.1)^2+(-z.2)^2 < R^2
  simpa using hz

end Spin

open Spin

theorem polar [ContinuousVAdd Torus H] (a : Data H) {p : H} {b : Action.Frame} {P Q : Rod}
    (d : Action.Axis (a.action.chart p) b P Q) {s : ℝ} {k : Raw} (hs : s^2=1) (hl : 0<k.L)
    (link : ∀ᶠ t in 𝓝[≥] (0:ℝ),
      (∀ i j, k.H.gram (k.ray s t) i j = a.G p (t • b.f) i j) ∧
      (∀ i, k.beta (k.ray s t) i = a.B p (t • b.f) i) ∧
      k.radial (k.ray s t) = s*a.h p (t • b.f) b.f) :
    ∃ c : Polar.Chart k s, c.u=rod P := by
  obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp (regular_near d)
  obtain ⟨δ,hδ,e⟩ := Metric.mem_nhdsWithin_iff.mp link
  let R := min (k.L/2) (min ε δ)
  have hr : 0<R := by unfold R; positivity
  have rl : R<k.L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have re : R≤ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have rd : R≤δ := le_trans (min_le_right _ _) (min_le_right _ _)
  have reg (z : Base) (hz : z ∈ Polar.disk R) : Regular a p b Q z := u (disk_small hr re hz)
  have ray (t : ℝ) (ht : t ∈ Ico 0 R) : t • b.f ∈ (a.coord p).source := by
    have m : (t,(0:ℝ)) ∈ Polar.disk R := by
      change t^2+0^2 < R^2
      nlinarith [ht.1,ht.2]
    simpa using (reg _ m).1
  have h (t : ℝ) (ht : t ∈ Ico 0 R) : t ∈ Metric.ball 0 δ ∩ Ici 0 := by
    exact ⟨by simpa [Metric.mem_ball,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2.trans_le rd,
      ht.1⟩
  let c : Polar.Chart k s :=
    { R := R
      pos := hr
      small := rl
      sign := hs
      M := basis P Q
      unit := (det_one d).trans_ne one_ne_zero
      g := metric a p b Q
      h := form a p b Q
      cg := fun x y z hz => (metric_smooth (reg z hz).1 Q x y).contDiffWithinAt
      ch := fun x z hz => (form_smooth (reg z hz).1 Q x).contDiffWithinAt
      sym := fun z hz x y => a.sym p _ (reg _ hz).1 _ _
      positive := fun z hz x hx => a.positive p _ (reg _ hz).1 _ (push_nonzero (reg _ hz) hx)
      half_g := fun z hz => (half_turn d (reg z hz).1 (reg _ (disk_neg hz)).1).1
      half_h := fun z hz => (half_turn d (reg z hz).1 (reg _ (disk_neg hz)).1).2
      center := quarter_turn d
      proper := fun t ht => by
        rw [metric_eq,at_real,push_x]
        exact a.unit_speed p _ (ray t ht) b.ff
      angular := fun t ht i j => ((e (h t ht)).1 i j).trans (link_metric d (ray t ht) i j).symm
      beta := fun t ht i => ((e (h t ht)).2.1 i).trans (link_form d (ray t ht) i).symm
      radial := fun t ht => by
        rw [form_eq,at_real,push_x]
        exact (e (h t ht)).2.2 }
  refine ⟨c,?_⟩
  have m : c.M.det=1 := det_one d
  rw [Polar.Chart.u,m]
  simp [c,basis,rod]

#print axioms polar
end PC3461.Field
end
