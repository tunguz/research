import FieldInverse

/- An overlap of unit horizontal geodesics is locally a constant torus translation and a signed distance translation. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}
variable {x : Domain} {s z : ℝ} {m : T}

theorem straight_coordinates {f : ℝ → Domain} (c : ContDiffAt ℝ 1 f s)
    (e : ∀ᶠ y in 𝓝 s, (deriv f y).1 = 0 ∧ (deriv f y).2^2=1) :
    ∃ b : ℝ, b^2=1 ∧ ∀ᶠ y in 𝓝 s, f y = f s + (y-s) • ((0:Plane),b) := by
  have E := e.self_of_nhds
  let b := (deriv f s).2
  have cont : ContinuousAt (fun y => (deriv f y).2) s :=
    ((c.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).snd
  have n : (deriv f s).2 ≠ -b := by unfold b; nlinarith [E.2]
  have h := cont.eventually (isOpen_ne.eventually_mem n)
  let v : Domain := (0,b)
  let F (y : ℝ) := f y - (y-s) • v
  have j : ∀ᶠ y in 𝓝 s, HasDerivAt F 0 y := by
    filter_upwards [e,h,c.eventually (by simp)] with y hy h' cy
    have p : (deriv f y).2 = b := by
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hy.2.trans E.2.symm)).resolve_right h'
    have d : deriv f y = v := Prod.ext hy.1 p
    have g := (cy.differentiableAt one_ne_zero).hasDerivAt.sub
      (((hasDerivAt_id' y).sub_const s).smul_const v)
    simpa [F,d] using! g
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp j
  refine ⟨b,E.2,?_⟩
  filter_upwards [Metric.ball_mem_nhds s hr] with y hy
  have eq : F y = F s :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
      (f:=F) (fun z hz => (show HasDerivAt F 0 z from hr' hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (show HasDerivAt F 0 z from hr' hz).deriv) hy (Metric.mem_ball_self hr)
  have z : F s = f s := by simp [F]
  exact sub_eq_iff_eq_add.mp (eq.trans z)

variable [T2Space H] [ContinuousVAdd Torus H]

theorem agreement (h : Straight a p n z) (j : Straight a q m s)
    (e : Rel a p q (z • n) (s • m) t) :
    ∃ b : ℝ, b^2=1 ∧ ∀ᶠ y in 𝓝 s, Rel a p q ((z+(y-s)*b) • n) (y • m) t := by
  obtain ⟨g,k,c,r⟩ := coordinates h e
  have c₁ := c.of_le (show 1 ≤ ∞ by simp)
  have w : Tendsto (fun x => (g x).2) (𝓝 s) (𝓝 z) := by
    simpa [k] using c.continuousAt.snd.tendsto
  have v : sweep a p q n t ∘ g =ᶠ[𝓝 s] fun y => y • m := by
    filter_upwards [r] with y hy using hy.at_point
  have f : ∀ᶠ y in 𝓝 s, (deriv g y).1=0 ∧ (deriv g y).2^2=1 := by
    filter_upwards [v.eventuallyEq_nhds,r,w.eventually h,j,c₁.eventually (by simp)]
      with y hv hr hh hj hc
    have d := (smooth_sweep hr).differentiableAt (by simp)
    have l := d.hasFDerivAt.comp_hasDerivAt y (hc.differentiableAt one_ne_zero).hasDerivAt
    have P : HasDerivAt (fun x : ℝ => x • m) m y := by
      simpa using! (hasDerivAt_id' y).smul_const m
    exact parallel hh hr hj (l.unique (P.congr_of_eventuallyEq hv))
  obtain ⟨b,hb,m⟩ := straight_coordinates c₁ f
  refine ⟨b,hb,?_⟩
  filter_upwards [r,m] with y hy ey
  simpa [ey,k] using hy

#print axioms straight_coordinates
#print axioms agreement
end PC3461.Field
end
