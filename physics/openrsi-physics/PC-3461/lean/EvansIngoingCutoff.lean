import EvansIngoingVerified
import EvansCutoff

/-! The stationary gauge cutoff leaves the entire advanced collar
unchanged. -/
open Set
noncomputable section
set_option autoImplicit false
namespace PC3461.Evans.Future
open Symbol

theorem pullback_cutoff (s : Rate) (a B g : Amplitude) {x : Coord}
    (hx : x ∈ collar) (hy : 0 < x 4) :
    pullback (chartLift s (cutoffField s a B g)) x = pullback (chartMode s a B g) x := by
  have hh := chartPoint_eq s (stationary_mem (show x ∈ chartInterior from ⟨hy,hx.2⟩))
  have hr : (chartPoint s (stationary x)).r ≤ 1 :=
    hh.1.le.trans (hx.1.2.trans (Pack.cut_lt .inner)).le
  simp only [pullback,chartLift,chartMode,cutoff_inner s a B g _ _ hh.2.2 hr]

theorem smooth_cutoff {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g) :
    SmoothFuture (chartLift s (cutoffField s a B g)) := by
  obtain ⟨G,hG,h⟩ := smooth_future hg
  exact ⟨G,hG,fun x hx hy => (pullback_cutoff s a B g hx hy).trans (h x hx hy)⟩

#print axioms pullback_cutoff
#print axioms smooth_cutoff
end PC3461.Evans.Future
