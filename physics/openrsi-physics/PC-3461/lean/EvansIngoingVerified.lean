import EvansIngoingMetric
import EvansFutureRadial

/-! One-sided smooth extension in exact advanced coordinates. The
background is smooth and nondegenerate on a neighborhood extending to
negative y. The perturbation has derivatives of every order up to y=0. -/
open Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
namespace PC3461.Evans.Future
open Symbol

def SmoothFuture (H : Coord → Square) : Prop :=
  ∃ G : Coord → Square, (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) collar) ∧
    ∀ x ∈ collar, 0 < x 4 → pullback H x = G x

theorem smooth_background : SmoothFuture kerrChart := by
  refine ⟨advancedMetric, fun i j => (metric_smooth i j).mono collar_subset, ?_⟩
  intro x hx hy
  have s : Rate := ⟨lo,le_rfl,bracket.2.le⟩
  exact pullback_kerr s (show x ∈ chartInterior from ⟨hy,hx.2⟩)

theorem smooth_future {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g) :
    SmoothFuture (chartMode s a B g) := by
  obtain ⟨q,hq,h⟩ := radial_regular s a
  exact ⟨mode s q,mode_smooth s hq,fun _ hx hy => pullback_mode hg q h hx hy⟩

#print axioms smooth_background
#print axioms smooth_future
end PC3461.Evans.Future
