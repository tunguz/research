import Comparison

/- Restrict a regular complex solution of the integral equations to the
real volume coordinate. The three scalar equations hold across the axis. -/
open Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSOrbit

abbrev E := ℂ × ℂ × ℂ

def source (K : ℝ) (U : E) : E :=
  (U.2.2, U.2.1 / U.1 - 2 + 2*U.1, (K:ℂ)/(U.1*U.2.1^2) - U.2.1/U.1 + 2*U.1)

def field (p : E × E) : E :=
  (p.1.1*p.2.2.1/p.2.1, p.1.2.1*p.2.2.2/p.2.1, -2+6*p.1.1)

structure Germ (g p κ K : ℝ) (G P Q : ℝ → ℝ) : Prop where
  g0 : G 0 = g
  p0 : P 0 = p
  q0 : Q 0 = 0
  slope : deriv Q 0 = κ
  ag : AnalyticAt ℝ G 0
  ap : AnalyticAt ℝ P 0
  aq : AnalyticAt ℝ Q 0
  pg : ∀ᶠ x in 𝓝 (0:ℝ), 0 < G x
  pp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < P x
  pq : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < Q x
  acc : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (deriv Q) (-2+6*G x) x
  u : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (fun y => Q y * (deriv G y / G y))
    (P x / G x - 2 + 2*G x) x
  v : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (fun y => Q y * (deriv P y / P y))
    (K / (G x * P x^2) - P x / G x + 2*G x) x

private def X (U : ℂ → E) (x : ℝ) := (U x).1.re
private def Y (U : ℂ → E) (x : ℝ) := (U x).2.1.re
private def Z (U : ℂ → E) (x : ℝ) := (U x).2.2.re
private def prod (V : ℂ → E) (w : ℂ) := w • V w

private theorem coord {U : ℂ → E} {x : ℝ} (h : star (U x) = U x) :
    U x = ((X U x : ℂ), (Y U x : ℂ), (Z U x : ℂ)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (Complex.conj_eq_iff_re.mp (congrArg Prod.fst h)).symm
  · exact (Complex.conj_eq_iff_re.mp (congrArg (fun u : E => u.2.1) h)).symm
  · exact (Complex.conj_eq_iff_re.mp (congrArg (fun u : E => u.2.2) h)).symm

private def π₁ : E →L[ℂ] ℂ := ContinuousLinearMap.fst _ _ _
private def π₂ : E →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
private def π₃ : E →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)

private theorem components {U : ℂ → E} {x a b c : ℝ}
    (d : HasDerivAt U ((a:ℂ),(b:ℂ),(c:ℂ)) (x:ℂ)) :
    HasDerivAt (X U) a x ∧ HasDerivAt (Y U) b x ∧ HasDerivAt (Z U) c x :=
  ⟨(π₁.hasFDerivAt.comp_hasDerivAt _ d).real_of_complex,
   (π₂.hasFDerivAt.comp_hasDerivAt _ d).real_of_complex,
   (π₃.hasFDerivAt.comp_hasDerivAt _ d).real_of_complex⟩

private theorem analytic {U : ℂ → E} (a : AnalyticAt ℂ U 0) :
    AnalyticAt ℝ (X U) 0 ∧ AnalyticAt ℝ (Y U) 0 ∧ AnalyticAt ℝ (Z U) 0 := by
  have h : AnalyticAt ℂ U ((0:ℝ):ℂ) := by simpa using a
  exact ⟨(π₁.analyticAt _).comp h |>.re_ofReal, (π₂.analyticAt _).comp h |>.re_ofReal,
    (π₃.analyticAt _).comp h |>.re_ofReal⟩

private theorem product (V : ℂ → E) (x : ℝ) :
    X (prod V) x = x * X V x ∧ Y (prod V) x = x * Y V x ∧ Z (prod V) x = x * Z V x := by
  simp [X,Y,Z,prod,Complex.mul_re]

private theorem restriction {U V : ℂ → E} {x K : ℝ}
    (hu : HasDerivAt U (field (U x,V x)) (x:ℂ))
    (hv : HasDerivAt (prod V) (source K (U x)) (x:ℂ))
    (ru : star (U x) = U x) (rv : star (V x) = V x) :
    (HasDerivAt (X U) (X U x * Y V x / X V x) x ∧
     HasDerivAt (Y U) (Y U x * Z V x / X V x) x ∧
     HasDerivAt (Z U) (-2+6*X U x) x) ∧
    (HasDerivAt (X (prod V)) (Z U x) x ∧
     HasDerivAt (Y (prod V)) (Y U x/X U x - 2 + 2*X U x) x ∧
     HasDerivAt (Z (prod V)) (K/(X U x*Y U x^2) - Y U x/X U x + 2*X U x) x) := by
  constructor
  · apply components
    refine hu.congr_deriv ?_
    rw [coord ru, coord rv]
    simp [field]
  · apply components
    refine hv.congr_deriv ?_
    rw [coord ru]
    simp [source]

/-- Cancel only the regular factors of the system. In particular the
identity of the fluxes holds without dividing by x or by Q. -/
private theorem cancel {x G v W : ℝ} (hg : 0 < G) (hv : 0 < v) :
    x * v * (G * W / v / G) = x * W := by
  field_simp

/-- Restriction to the real axis produces an analytic orbit with the
prescribed positive initial data and arbitrary positive inward slope.
The scalar flux equations hold on an open neighborhood of zero. -/
theorem realize (g p κ K : ℝ) (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ)
    {r : ℝ} (hr : 0 < r) {U V : ℂ → E}
    (u0 : U 0 = ((g:ℂ),(p:ℂ),(κ:ℂ))) (v0 : V 0 = source K (U 0))
    (du : ∀ z ∈ ball (0:ℂ) r, HasDerivAt U (field (U z,V z)) z)
    (dv : ∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun w => w • V w) (source K (U z)) z)
    (ru : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) r → star (U x) = U x)
    (rv : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) r → star (V x) = V x)
    (av : DifferentiableOn ℂ V (ball 0 r)) :
    ∃ G P Q, Germ g p κ K G P Q := by
  have disk : ball (0:ℂ) r ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hr)
  have near : ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ) ∈ ball (0:ℂ) r :=
    Complex.continuous_ofReal.continuousAt (by simpa using disk)
  have au : DifferentiableOn ℂ U (ball 0 r) :=
    fun z hz => (du z hz).differentiableAt.differentiableWithinAt
  have aq : DifferentiableOn ℂ (prod V) (ball 0 r) :=
    fun z hz => (dv z hz).differentiableAt.differentiableWithinAt
  obtain ⟨ag,ap,_⟩ := analytic (au.analyticAt disk)
  have g0 : X U 0 = g := by simp [X,u0]
  have p0 : Y U 0 = p := by simp [Y,u0]
  have k0 : X V 0 = κ := by simp [X,v0,u0,source]
  have pg : ∀ᶠ x in 𝓝 (0:ℝ), 0 < X U x :=
    continuousAt_const.eventually_lt ag.continuousAt (g0.symm ▸ hg : 0 < X U 0)
  have pp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < Y U x :=
    continuousAt_const.eventually_lt ap.continuousAt (p0.symm ▸ hp : 0 < Y U 0)
  have pk : ∀ᶠ x in 𝓝 (0:ℝ), 0 < X V x :=
    continuousAt_const.eventually_lt (analytic (av.analyticAt disk)).1.continuousAt
      (k0.symm ▸ hk : 0 < X V 0)
  have dr := near.mono (fun x hx =>
    restriction (du _ hx) (dv _ hx) (ru x hx) (rv x hx))
  have eqR : deriv (X (prod V)) =ᶠ[𝓝 0] Z U :=
    dr.mono (fun _ h => h.2.1.deriv)
  have eqG : (fun y => X (prod V) y * (deriv (X U) y / X U y)) =ᶠ[𝓝 0] Y (prod V) := by
    filter_upwards [dr,pg,pk] with x hx gx vx
    rw [hx.1.1.deriv, (product V x).1, (product V x).2.1]
    exact cancel gx vx
  have eqP : (fun y => X (prod V) y * (deriv (Y U) y / Y U y)) =ᶠ[𝓝 0] Z (prod V) := by
    filter_upwards [dr,pp,pk] with x hx px vx
    rw [hx.1.2.1.deriv, (product V x).1, (product V x).2.2]
    exact cancel px vx
  refine ⟨X U, Y U, X (prod V), g0,p0,?_,?_,ag,ap,(analytic (aq.analyticAt disk)).1,
    pg,pp,?_,?_,?_,?_⟩
  · simp [X,prod]
  · rw [eqR.eq_of_nhds]
    simp [Z,u0]
  · filter_upwards [pk.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx pos
    rw [(product V x).1]
    exact mul_pos pos hx
  · filter_upwards [dr, eqR.eventually_nhds] with x hx e
    exact hx.1.2.2.congr_of_eventuallyEq e
  · filter_upwards [dr, eqG.eventually_nhds] with x hx e
    exact hx.2.2.1.congr_of_eventuallyEq e
  · filter_upwards [dr, eqP.eventually_nhds] with x hx e
    exact hx.2.2.2.congr_of_eventuallyEq e

#print axioms realize
end PC3461.AdSOrbit
end
