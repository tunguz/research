import AdSSection

/- The velocity in the scalar matching test is an analytic function
of the section data. Evaluation uses the actual derivative of the
reconstructed orbit at fixed axis data. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSSection
open AdSResponse AdSOrbit AdSChart

def tangent (F : Input → Data) (p : Input) := fderiv ℝ F p (1,0)
def readAt (I : Input → Input) (p : Input) := I (p.1^2,p.2)
def velocity (F : Input → Data) (I : Input → Input) (p : Input) :=
  let u := readAt I p
  let q := p.1 * (F u).2.2.1
  (q*((tangent F u).1/p.2.1),q*((tangent F u).2.1/p.2.2.1))

variable {F : Input → Data} {I : Input → Input} {a : Data}

theorem speed (S : Section F I a) (ha : AnalyticAt ℝ F (0,a))
    (hg : 0 < a.1) (hp : 0 < a.2.1) :
    AnalyticAt ℝ (velocity F I) (0,a) := by
  have aa : AnalyticAt ℝ (fun p : Input => (p.1^2,p.2)) (0,a) :=
    (analyticAt_fst.fun_pow 2).prod analyticAt_snd
  have ai : AnalyticAt ℝ (readAt I) (0,a) :=
    (show AnalyticAt ℝ I ((0:ℝ)^2,a) by simpa using S.inverse).comp (f := fun p : Input => (p.1^2,p.2)) aa
  have eq : readAt I (0,a) = (0,a) := by simp [readAt,S.at_zero]
  have af : AnalyticAt ℝ F (readAt I (0,a)) := eq.symm ▸ ha
  have at' : AnalyticAt ℝ (tangent F) (readAt I (0,a)) :=
    ((ContinuousLinearMap.apply ℝ Data ((1,0):Input)).analyticAt _).comp af.fderiv
  have aq := analyticAt_fst.fun_mul (analyticAt_fst.comp
    (analyticAt_snd.comp (analyticAt_snd.comp (af.comp ai))))
  have dt := at'.comp ai
  exact (aq.fun_mul ((analyticAt_fst.comp dt).fun_div
    (analyticAt_fst.comp analyticAt_snd) hg.ne')).prod
    (aq.fun_mul ((analyticAt_fst.comp (analyticAt_snd.comp dt)).fun_div
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)) hp.ne'))

variable {G P Q X : ℝ → ℝ}

def measured (G P X : ℝ → ℝ) (a : Data) (t : ℝ) : Input :=
  (t,G (x X t),P (x X t),a.2.2)

theorem actual (S : Section F I a) (ha : AnalyticAt ℝ F (0,a))
    (hr : ∀ᶠ y in 𝓝 a, Represents F y) :
    ∀ᶠ y in 𝓝 a, ∀ G P Q X,
    Germ y.1 y.2.1 y.2.2.1 y.2.2.2 G P Q → Reciprocal G P Q X y.2.2.1 y.2.2.2 →
    ∀ᶠ t in 𝓝 (0:ℝ), readAt I (measured G P X y t) = (x X t,y) ∧
      velocity F I (measured G P X y t) = z G P Q X t := by
  have near := S.left.and ha.eventually_analyticAt
  have ct : Continuous (fun y : Data => ((0:ℝ),y)) := by fun_prop
  filter_upwards [hr,ct.continuousAt.eventually (eventually_eventually_nhds.mpr near)]
    with y hrep hy G P Q X h u
  have e := hrep G P Q h
  have tr : Tendsto (x X) (𝓝 0) (𝓝 0) := by
    have c := u.ax.continuousAt.tendsto
    simpa [x,u.zero] using c
  have ci : Tendsto (fun w : ℝ => (w,y)) (𝓝 0) (𝓝 (0,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have sq : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 2
  filter_upwards [tr.eventually (eventually_eventually_nhds.mpr e),
    tr.eventually (ci.eventually hy),tr.eventually h.ag.eventually_analyticAt,
    tr.eventually h.ap.eventually_analyticAt,tr.eventually h.aq.eventually_analyticAt,
    sq.eventually u.right] with t et ht ag ap aq rev
  have eq := et.self_of_nhds
  have l : readAt I (measured G P X y t) = (x X t,y) := by
    have j : observe F (x X t,y) = (t^2,G (x X t),P (x X t),y.2.2) := by
      unfold observe
      rw [eq]
      exact Prod.ext rev rfl
    exact (congrArg I j).symm.trans ht.1
  refine ⟨l,?_⟩
  have line : HasDerivAt (fun w : ℝ => (w,y)) (1,0) (x X t) :=
    (hasDerivAt_id' (x X t)).prodMk (hasDerivAt_const (x X t) y)
  have aj : AnalyticAt ℝ F (x X t,y) := ht.2
  have df := aj.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun w : ℝ => (w,y))
    (x X t) line
  have dg := ag.differentiableAt.hasDerivAt.prodMk (ap.differentiableAt.hasDerivAt.prodMk
    (aq.deriv.differentiableAt.hasDerivAt.prodMk aq.differentiableAt.hasDerivAt))
  have dt : tangent F (x X t,y) =
      (deriv G (x X t),deriv P (x X t),deriv (deriv Q) (x X t),deriv Q (x X t)) :=
    df.unique (dg.congr_of_eventuallyEq et)
  simp only [velocity,l,dt,eq]
  rfl

#print axioms speed
#print axioms actual
end PC3461.AdSSection
end
