import NormalResult

/- The original smooth metric and one-form in arbitrary centered
coordinates. No Gauss identity, normalization of the metric at the
origin, or linearity of angular isometries is required. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action

structure MetricAtlas (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  coord : H → Action.Chart H
  at_zero : ∀ p, 0 ∈ (coord p).source
  point : ∀ p, coord p 0=p
  effective : ∀ t : Torus, (∀ p : H, t +ᵥ p=p) → t=0
  g : H → T → T →L[ℝ] T →L[ℝ] ℝ
  h : H → T → T →L[ℝ] ℝ
  smooth_g : ∀ p u, u ∈ (coord p).source → ContDiffAt ℝ ∞ (g p) u
  smooth_h : ∀ p u, u ∈ (coord p).source → ContDiffAt ℝ ∞ (h p) u
  sym : ∀ p u, u ∈ (coord p).source → ∀ v w, g p u v w = g p u w v
  positive : ∀ p u, u ∈ (coord p).source → ∀ v : T, v ≠ 0 → 0 < g p u v v
  smooth : ∀ p q (x : Plane × T), x.2 ∈ (coord p).source →
    LensLattice.reduce x.1 +ᵥ coord p x.2 ∈ (coord q).target →
    ContDiffAt ℝ ∞ (fun z : Plane × T =>
      transition (coord p) (coord q) (LensLattice.reduce z.1) z.2) x
  invariant : ∀ p q (t : Torus) u, u ∈ (coord p).source →
    t +ᵥ coord p u ∈ (coord q).target →
    let f := transition (coord p) (coord q) t
    (∀ v w, g q (f u) (fderiv ℝ f u v) (fderiv ℝ f u w) = g p u v w) ∧
    ∀ v, h q (f u) (fderiv ℝ f u v) = h p u v

namespace MetricAtlas
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

structure Rechart (a : MetricAtlas H) (d : Data H) where
  φ : H → Action.Chart T
  centered : ∀ p, φ p 0=0
  domain : ∀ p, (d.coord p).source ⊆ (φ p).source
  range : ∀ p, MapsTo (φ p) (d.coord p).source (a.coord p).source
  smooth : ∀ p, ContDiffOn ℝ ∞ (φ p) (φ p).source
  reverse : ∀ p, ContDiffOn ℝ ∞ (φ p).symm (φ p).target
  chart : ∀ p, EqOn (d.coord p) (a.coord p ∘ φ p) (d.coord p).source
  metric : ∀ p x, x ∈ (d.coord p).source → ∀ v w,
    d.g p x v w = a.g p (φ p x) (fderiv ℝ (φ p) x v) (fderiv ℝ (φ p) x w)
  form : ∀ p x, x ∈ (d.coord p).source → ∀ v,
    d.h p x v = a.h p (φ p x) (fderiv ℝ (φ p) x v)

def Preserves (a : MetricAtlas H) (d : Data H) := Nonempty (Rechart a d)

theorem Rechart.here {a : MetricAtlas H} {d : Data H} (j : Rechart a d) (p : H) :
    0 ∈ (j.φ p).source := j.domain p (d.action.chart p).at_zero

theorem Rechart.regular {a : MetricAtlas H} {d : Data H} (j : Rechart a d) (p : H) {u : T}
    (hu : u ∈ (d.coord p).source) :
    ContDiffAt ℝ ∞ (j.φ p) u ∧ Function.Bijective (fderiv ℝ (j.φ p) u) := by
  have b : Function.Injective (fderiv ℝ (j.φ p) u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra ne
    have h := d.positive p _ hu v ne
    rw [j.metric _ _ hu,hv,map_zero] at h
    simp at h
  exact ⟨(j.smooth p).contDiffAt ((j.φ p).open_source.mem_nhds (j.domain p hu)),b,
    LinearMap.surjective_of_injective (f:=(fderiv ℝ (j.φ p) u).toLinearMap) b⟩

#print axioms Rechart.here
#print axioms Rechart.regular
end MetricAtlas
end PC3461.Field
end
