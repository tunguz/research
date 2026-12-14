import ThreeAnnulus
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Deriv

/- From inner-disk curvature, upper capture and a local maximum of K
on the abstract profile space, derive its uniqueness globally and its
value as a supremum. No connectedness of the profile space is assumed. -/
open Set Metric Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Three

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Ω]

/-- S is the real parameter plane in the complex chart. -/
def disk (S : Set E) := S ∩ ball 0 inner

def chord (Γ : E → ℂ) (x y : E) (r : ℝ) :=
  (Γ ((1-r) • x + r • y)).re

/-- The hypothesis on the chord derivatives follows from the inner
Hessian estimate in THREE_PATH.md, supplied here as an analytic input. -/
structure Surface (K : Ω → ℝ) (realize : E → Ω) (S : Set E) (Γ P : E → ℂ) : Prop where
  chart : Chart Γ P
  plane : Convex ℝ S
  positive : ∀ p, 0 < K p
  cont : ContinuousOn realize (disk S)
  identity : ∀ x ∈ disk S, (Γ x).re = logValue (K (realize x))
  capture : ∀ p, cutoff ≤ K p → ∃ x ∈ S, realize x = p ∧ Slice Γ P x (K p)
  curvature : ∀ x ∈ disk S, ∀ y ∈ disk S, x ≠ y →
    ∀ r ∈ Ioo (0:ℝ) 1, deriv^[2] (chord Γ x y) r ≤ -7*‖x-y‖^2

variable {K : Ω → ℝ} {realize : E → Ω} {S : Set E} {Γ P : E → ℂ}
    {peak p : Ω} {x y : E} {U : Set Ω}

namespace Surface
variable (H : Surface K realize S Γ P)
include H

theorem represent (hp : cutoff ≤ K p) : ∃ x ∈ disk S, realize x = p := by
  obtain ⟨z,hz,he,hs⟩ := H.capture p hp
  exact ⟨z,⟨hz,mem_ball_zero_iff.mpr (chartCapture H.chart hp hs)⟩,he⟩

theorem disk_convex : Convex ℝ (disk S) :=
  H.plane.inter (convex_ball _ _)

theorem concavity : StrictConcaveOn ℝ (disk S) fun x => (Γ x).re := by
  refine ⟨H.disk_convex,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hc : ContinuousOn (chord Γ x y) (Icc 0 1) := by
    have ha' : ContinuousOn Γ (disk S) := H.chart.analytic.continuousOn.mono (by
      intro z hz
      exact ball_subset_ball (by norm_num [inner,outer] : inner ≤ outer) hz.2)
    have hline : Continuous (fun r : ℝ => (1-r) • x + r • y) := by fun_prop
    exact Complex.continuous_re.comp_continuousOn (ha'.comp hline.continuousOn (by
      intro t ht
      exact H.disk_convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)))
  have hs : StrictConcaveOn ℝ (Icc 0 1) (chord Γ x y) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hc ?_
    intro t ht
    rw [interior_Icc] at ht
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact (H.curvature x hx y hy hxy t ht).trans_lt
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hp))
  have he := hs.2 (show (0:ℝ) ∈ Icc 0 1 by simp)
    (show (1:ℝ) ∈ Icc 0 1 by simp) zero_ne_one ha hb hab
  simpa [chord,show 1-b=a by linarith] using he

theorem localToDisk (hx : x ∈ disk S) (hm : IsLocalMax K (realize x)) :
    IsMaxOn (fun z => (Γ z).re) (disk S) x := by
  apply IsMaxOn.of_isLocalMaxOn_of_concaveOn hx _ H.concavity.concaveOn
  have h : ∀ᶠ z in 𝓝[ disk S ] x, K (realize z) ≤ K (realize x) :=
    (H.cont x hx).eventually hm
  filter_upwards [h,self_mem_nhdsWithin] with z hz hs
  rw [H.identity z hs,H.identity x hx]
  exact logValue_strict.monotoneOn (H.positive _) (H.positive _) hz

/-- All possible ties must already lie in the inner disk. -/
theorem globalPeak (habove : cutoff ≤ K peak) (hm : IsLocalMax K peak)
    (hne : p ≠ peak) : K p < K peak := by
  by_contra! hp
  obtain ⟨x,hx,he⟩ := H.represent habove
  obtain ⟨y,hy,he'⟩ := H.represent (habove.trans hp)
  have hmax := H.localToDisk hx (he.symm ▸ hm)
  have hle : (Γ x).re ≤ (Γ y).re := by
    rw [H.identity x hx,H.identity y hy,he,he']
    exact logValue_strict.monotoneOn (H.positive _) (H.positive _) hp
  have hmax' : IsMaxOn (fun z => (Γ z).re) (disk S) y := fun _ hz =>
    (hmax hz).trans hle
  have hxy := H.concavity.eq_of_isMaxOn hmax hmax' hx hy
  exact hne (he'.symm.trans ((congrArg realize hxy.symm).trans he))

theorem maximum (habove : cutoff ≤ K peak) (hm : IsLocalMax K peak)
    (hpeak : peak ∈ U) : (∃! p, p ∈ U ∧ IsMaxOn K U p) ∧ sSup (K '' U) = K peak := by
  have hmax : IsMaxOn K U peak := by
    intro p _
    by_cases hp : p = peak
    · exact le_of_eq (congrArg K hp)
    · exact (H.globalPeak habove hm hp).le
  have hg : IsGreatest (K '' U) (K peak) := by
    refine ⟨⟨peak,hpeak,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hmax hp
  refine ⟨⟨peak,⟨hpeak,hmax⟩,?_⟩,hg.csSup_eq⟩
  intro p hp
  by_contra hn
  exact (H.globalPeak habove hm hn).not_ge (hp.2 hpeak)

#print axioms represent
#print axioms disk_convex
#print axioms concavity
#print axioms localToDisk
#print axioms globalPeak
#print axioms maximum
end Surface
end PC3461.Projection.Three
end
