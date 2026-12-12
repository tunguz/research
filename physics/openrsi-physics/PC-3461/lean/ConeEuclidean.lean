import ConeForm

/- A C² map locally preserving lengths and the signed contact form
on an open part of the punctured cone agrees there with a linear
unitary or antiunitary map. No geodesic classification is needed. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Cone
open Hopf

variable {x : C} {f : C → C} {j : ℝ}
def ray (x u : C) (t : ℝ) := x+t • u
@[simp] theorem ray_zero (x u : C) : ray x u 0=x := by simp [ray]
theorem dray (x u : C) : HasDerivAt (ray x u) u 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

theorem along {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : C → A} (h : DifferentiableAt ℝ g x) (u : C) :
    HasDerivAt (fun t => g (ray x u t)) (fderiv ℝ g x u) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dray x u) (ray_zero _ _).symm

theorem dir {p : C → Prop} (h : ∀ᶠ y in 𝓝 x,p y) (u : C) :
    ∀ᶠ t in 𝓝 (0:ℝ),p (ray x u t) :=
  (dray x u).continuousAt.eventually (by simpa using h)

private theorem dot_deriv {U V : ℝ → C} {a b : C}
    (u : HasDerivAt U a 0) (v : HasDerivAt V b 0) :
    HasDerivAt (fun t => dot (U t) (V t))
      (dot a (V 0)+dot (U 0) b) 0 := by
  let l := ContinuousLinearMap.fst ℝ ℂ ℂ
  let r := ContinuousLinearMap.snd ℝ ℂ ℂ
  have d (p : C →L[ℝ] ℂ) :=
    ((p.comp bar).hasFDerivAt.comp_hasDerivAt 0 u).fun_mul
      (p.hasFDerivAt.comp_hasDerivAt 0 v)
  have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((d l).fun_add (d r))
  refine e.congr_deriv ?_
  change ((bar a).1 * (V 0).1 + (bar (U 0)).1 * b.1 +
      ((bar a).2 * (V 0).2 + (bar (U 0)).2 * b.2)).re = _
  simp only [bar_val,dot,herm,Complex.add_re]
  ring

private theorem dcontact {U : ℝ → C} {a : C} (u : HasDerivAt U a 0) (v : C) :
    HasDerivAt (fun t => contact (U t) v) (contact a v) 0 := by
  have e : HasDerivAt (fun t => mulI (U t)) (mulI a) 0 := u.const_smul Complex.I
  simpa only [contact_dot,show ∀ z, dot z 0 = 0 by intros; rw [dot_flip,dot_zero],add_zero]
    using dot_deriv e (hasDerivAt_const (0:ℝ) v)

abbrev D (f : C → C) := fderiv ℝ f
abbrev D₂ (f : C → C) := fderiv ℝ (D f)

theorem second_zero (c : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u, normSq (D f y u) = normSq u) :
    D₂ f x = 0 := by
  have df : DifferentiableAt ℝ (D f) x :=
    (c.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have sym (u v : C) : D₂ f x u v = D₂ f x v u := c.isSymmSndFDerivAt (by simp) u v
  have d (u v : C) : HasDerivAt (fun t => D f (ray x u t) v) (D₂ f x u v) 0 := by
    simpa only [map_zero,add_zero] using! (along df u).clm_apply (hasDerivAt_const (0:ℝ) v)
  have eq (u v w) : dot (D₂ f x u v) (D f x w)+dot (D₂ f x u w) (D f x v) = 0 := by
    have e : (fun t => dot (D f (ray x u t) v) (D f (ray x u t) w)) =ᶠ[𝓝 (0:ℝ)]
        (fun _ => dot v w) := by
      filter_upwards [dir h u] with t ht
      have a := ht (v+w)
      rw [map_add,norm_add,norm_add,ht,ht] at a
      linarith
    have b := (dot_deriv (d u v) (d u w)).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
    simpa only [ray_zero,dot_flip (D f x v) _] using b
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change D₂ f x u v = 0
  apply nondegenerate
  intro z
  obtain ⟨w,rfl⟩ := (bij h.self_of_nhds).2 z
  have a := eq u v w
  have b := eq v w u
  have e := eq w u v
  rw [sym v u] at b
  rw [sym w u,sym w v] at e
  rw [dot_zero]
  linarith

theorem linearization (sg : j^2 = 1) (c : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u, normSq (D f y u) = normSq u ∧
      contact (f y) (D f y u) = j*contact y u) :
    Unitary (D f x) j ∧ ∀ᶠ y in 𝓝 x, f y = D f x y := by
  have g := c.eventually (by simp)
  obtain ⟨r,hr,sub⟩ := Metric.eventually_nhds_iff_ball.mp (g.and h.eventually_nhds)
  have m : x ∈ ball x r := mem_ball_self hr
  have e : ∀ᶠ y in 𝓝 x, D f y = D f x := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    refine isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball x r).isPreconnected
      (fun z hz => ?_) (fun z hz => ?_) hy m
    · exact (((sub z hz).1.fderiv_right (m:=1) (by norm_num)).differentiableAt
        (by simp)).differentiableWithinAt
    · exact second_zero (sub z hz).1 ((sub z hz).2.mono (fun _ hu u => (hu u).1))
  have he : ∀ᶠ y in 𝓝 x, ∀ u, contact (f y) (D f x u) = j*contact y u := by
    filter_upwards [e,h] with y hy h'
    exact fun u => hy ▸ (h' u).2
  have w : Unitary (D f x) j := by
    refine ⟨sg,fun u => (h.self_of_nhds u).1,fun u v => ?_⟩
    apply (dcontact (along (c.differentiableAt (by norm_num)) u) (D f x v)).unique
    apply ((dcontact (dray x u) v).const_mul j).congr_of_eventuallyEq
    filter_upwards [dir he u] with t ht
    exact ht v
  refine ⟨w,?_⟩
  filter_upwards [he] with y hy
  apply I_inj
  apply nondegenerate
  intro z
  obtain ⟨u,rfl⟩ := w.bijective.2 z
  rw [← contact_dot,← contact_dot,hy,w.skew]

#print axioms second_zero
#print axioms linearization
end PC3461.Cone
end
