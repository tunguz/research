import AdSOrbit

/- Recover the reciprocal chart of MATCHING.md from the analytic
volume-coordinate germ. The inverse variable is τ=t². All chart
identities below are valid in a two-sided neighborhood of t=0. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSChart
open AdSOrbit

variable {g p κ K : ℝ} {G P Q X : ℝ → ℝ}

def τ (Q : ℝ → ℝ) (x : ℝ) := Q x / (deriv Q x)^2
def x (X : ℝ → ℝ) (t : ℝ) := X (t^2)
def q (Q X : ℝ → ℝ) (t : ℝ) := t * deriv Q (x X t)
def Z (G P X : ℝ → ℝ) (t : ℝ) :=
  (Real.log (G (x X t)), Real.log (P (x X t)))
def vel (W Q X : ℝ → ℝ) (t : ℝ) :=
  q Q X t * (deriv W (x X t) / W (x X t))
def z (G P Q X : ℝ → ℝ) (t : ℝ) :=
  (vel G Q X t, vel P Q X t)
def C (G : ℝ → ℝ) (y : ℝ) := -2+6*G y
def h₀ (G X : ℝ → ℝ) (t : ℝ) := 1-2*C G (x X t)*t^2

structure Inverse (Q X : ℝ → ℝ) (κ : ℝ) : Prop where
  analytic : AnalyticAt ℝ X 0
  zero : X 0 = 0
  slope : HasDerivAt X κ 0
  left : ∀ᶠ y in 𝓝 (0:ℝ), X (τ Q y) = y
  right : ∀ᶠ y in 𝓝 (0:ℝ), τ Q (X y) = y

private theorem inverse (h : Germ g p κ K G P Q) (hk : 0 < κ) :
    ∃ X, Inverse Q X κ := by
  have hq : deriv Q 0 ≠ 0 := h.slope ▸ hk.ne'
  have a : AnalyticAt ℝ (τ Q) 0 := h.aq.div (h.aq.deriv.pow 2) (pow_ne_zero _ hq)
  have q0 : τ Q 0 = 0 := by simp [τ,h.q0]
  have d : deriv (τ Q) 0 = κ⁻¹ := by
    unfold τ
    rw [((h.aq.differentiableAt.hasDerivAt).fun_div
      (h.aq.deriv.differentiableAt.hasDerivAt.fun_pow 2) (pow_ne_zero _ hq)).deriv]
    rw [h.q0,h.slope]
    field_simp
    ring
  have ne : deriv (τ Q) 0 ≠ 0 := d.trans_ne (inv_ne_zero hk.ne')
  let X := a.hasStrictDerivAt.localInverse _ _ _ ne
  have l : ∀ᶠ y in 𝓝 (0:ℝ), X (τ Q y) = y := a.hasStrictDerivAt.eventually_left_inverse ne
  have r : ∀ᶠ y in 𝓝 (τ Q 0), τ Q (X y) = y := a.hasStrictDerivAt.eventually_right_inverse ne
  have ax : AnalyticAt ℝ X (τ Q 0) := a.analyticAt_localInverse ne
  have dx : HasDerivAt X (deriv (τ Q) 0)⁻¹ (τ Q 0) :=
    (a.hasStrictDerivAt.to_localInverse ne).hasDerivAt
  have x0 := l.self_of_nhds
  rw [q0] at r ax dx x0
  rw [d,inv_inv] at dx
  exact ⟨X,ax,x0,dx,l,r⟩

private theorem analytic (h : Germ g p κ K G P Q) (u : Inverse Q X κ) :
    AnalyticAt ℝ (x X) 0 ∧ AnalyticAt ℝ (Z G P X) 0 ∧
    AnalyticAt ℝ (q Q X) 0 ∧ AnalyticAt ℝ (z G P Q X) 0 := by
  have sq : AnalyticAt ℝ (fun t : ℝ => t^2) 0 := analyticAt_id.pow 2
  have ax : AnalyticAt ℝ (x X) 0 := (show AnalyticAt ℝ X ((0:ℝ)^2) by simpa using u.analytic).comp (f := fun t : ℝ => t^2) sq
  have e : x X 0 = 0 := by simp [x,u.zero]
  have comp {W : ℝ → ℝ} (a : AnalyticAt ℝ W 0) :
      AnalyticAt ℝ (fun t => W (x X t)) 0 := (show AnalyticAt ℝ W (x X 0) from e.symm ▸ a).comp ax
  have ag := comp h.ag
  have ap := comp h.ap
  have pg : 0 < G (x X 0) := by rw [e]; exact h.pg.self_of_nhds
  have pp : 0 < P (x X 0) := by rw [e]; exact h.pp.self_of_nhds
  have aq : AnalyticAt ℝ (q Q X) 0 := analyticAt_id.mul (comp h.aq.deriv)
  exact ⟨ax, (ag.log pg).prod (ap.log pp), aq,
    (aq.mul ((comp h.ag.deriv).div ag pg.ne')).prod (aq.mul ((comp h.ap.deriv).div ap pp.ne'))⟩

private theorem change (h : Germ g p κ K G P Q) (hk : 0 < κ) (u : Inverse Q X κ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < deriv Q (x X t) ∧ 0 < h₀ G X t ∧
      q Q X t ^ 2 = Q (x X t) ∧ h₀ G X t * deriv (x X) t = 2*q Q X t := by
  have ax := (analytic h u).1
  have ex : x X 0 = 0 := by simp [x,u.zero]
  have tx : Tendsto (x X) (𝓝 0) (𝓝 0) := by simpa only [ex] using ax.continuousAt.tendsto
  have sq : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id.pow 2 : ContinuousAt (fun t : ℝ => t^2) 0).tendsto
  have eq : (fun t => τ Q (x X t)) =ᶠ[𝓝 0] (fun t => t^2) := sq.eventually u.right
  have cp : ∀ᶠ y in 𝓝 (0:ℝ), 0 < deriv Q y :=
    continuousAt_const.eventually_lt h.aq.deriv.continuousAt (by rw [h.slope]; exact hk)
  have ch : ContinuousAt (h₀ G X) 0 := by
    have ag : ContinuousAt G (x X 0) := by rw [ex]; exact h.ag.continuousAt
    unfold h₀ C
    have cx := ax.continuousAt
    fun_prop
  have ph : ∀ᶠ t in 𝓝 (0:ℝ), 0 < h₀ G X t :=
    continuousAt_const.eventually_lt ch (by simp [h₀])
  filter_upwards [tx.eventually cp, ph, eq.eventually_nhds, ax.eventually_analyticAt,
    tx.eventually h.aq.eventually_analyticAt, tx.eventually h.acc] with t hp ht he ad aq dd
  have e0 : (fun t => τ Q (x X t)) =ᶠ[𝓝 t] (fun t => t^2) := he
  have er : Q (x X t) = t^2 * deriv Q (x X t)^2 :=
    (div_eq_iff (pow_ne_zero 2 hp.ne')).mp e0.eq_of_nhds
  refine ⟨hp,ht,by rw [q,mul_pow,er],?_⟩
  have dt : HasDerivAt (τ Q) (h₀ G X t / deriv Q (x X t)) (x X t) := by
    refine ((aq.differentiableAt.hasDerivAt).fun_div (dd.fun_pow 2)
      (pow_ne_zero 2 hp.ne')).congr_deriv ?_
    rw [er]
    unfold h₀ C
    field_simp
    ring
  have der := (dt.comp t ad.differentiableAt.hasDerivAt).unique
    (((hasDerivAt_id' t).fun_pow 2).congr_of_eventuallyEq he)
  have ds : h₀ G X t / deriv Q (x X t) * deriv (x X) t = 2*t := by simpa using der
  unfold q
  linear_combination (norm := (field_simp; ring)) deriv Q (x X t) * ds

/-- The regular reciprocal ODE in one logarithmic component. There
is no division by t, so the differential identities include the axis. -/
def Component (G Q X W H : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ),
    h₀ G X t * deriv (fun s => Real.log (W (x X s))) t = 2*vel W Q X t ∧
    h₀ G X t * deriv (fun s => s*vel W Q X s) t =
      2*t*H (x X t)-2*C G (x X t)*t^2*vel W Q X t

private theorem component (h : Germ g p κ K G P Q) (hk : 0 < κ) (u : Inverse Q X κ)
    {W H : ℝ → ℝ} (hw : AnalyticAt ℝ W 0) (pw : ∀ᶠ y in 𝓝 (0:ℝ), 0 < W y)
    (dh : ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (fun r => Q r*(deriv W r/W r)) (H y) y) :
    Component G Q X W H := by
  have ax := (analytic h u).1
  have ex : x X 0 = 0 := by simp [x,u.zero]
  have tx : Tendsto (x X) (𝓝 0) (𝓝 0) := by simpa only [ex] using ax.continuousAt.tendsto
  have eq : (fun s => s*vel W Q X s) =ᶠ[𝓝 0]
      (fun s => Q (x X s)*(deriv W (x X s)/W (x X s))/deriv Q (x X s)) := by
    filter_upwards [change h hk u] with t ht
    rw [← ht.2.2.1]
    have nn := ht.1.ne'
    unfold vel q
    field_simp
  filter_upwards [tx.eventually dh,tx.eventually pw,tx.eventually hw.eventually_analyticAt,
    tx.eventually h.acc,ax.eventually_analyticAt,change h hk u,eq.eventually_nhds]
    with t hd hp aw dd ad ht he
  have dx := ad.differentiableAt.hasDerivAt
  have nn := ht.1.ne'
  have de := ht.2.2.2
  constructor
  · have ld := ((aw.differentiableAt.hasDerivAt.log hp.ne').comp t dx).deriv
    change h₀ G X t * deriv ((fun y => Real.log (W y)) ∘ x X) t = _
    rw [ld]
    unfold vel
    linear_combination (deriv W (x X t)/W (x X t)) * de
  · have d := ((hd.fun_div dd nn).comp t dx).congr_of_eventuallyEq
      (show (fun s => s*vel W Q X s) =ᶠ[𝓝 t]
        ((fun y => Q y * (deriv W y/W y) / deriv Q y) ∘ x X) from he)
    rw [d.deriv, ← ht.2.2.1]
    unfold C vel q
    unfold q at de
    linear_combination (norm := (field_simp; ring))
      ((H (x X t)*deriv Q (x X t)-(t*deriv Q (x X t))^2*
        (deriv W (x X t)/W (x X t))*(-2+6*G (x X t))) / deriv Q (x X t)^2) * de

structure Reciprocal (G P Q X : ℝ → ℝ) (κ K : ℝ) : Prop extends Inverse Q X κ where
  ax : AnalyticAt ℝ (x X) 0
  aZ : AnalyticAt ℝ (Z G P X) 0
  aq : AnalyticAt ℝ (q Q X) 0
  az : AnalyticAt ℝ (z G P Q X) 0
  even_x : ∀ t, x X (-t) = x X t
  even_Z : ∀ t, Z G P X (-t) = Z G P X t
  odd_q : ∀ t, q Q X (-t) = -q Q X t
  odd_z : ∀ t, z G P Q X (-t) = -z G P Q X t
  qpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < q Q X t
  radial : ∀ᶠ t in 𝓝 (0:ℝ), 0 < deriv Q (x X t) ∧ 0 < h₀ G X t ∧
    q Q X t ^ 2 = Q (x X t) ∧ h₀ G X t * deriv (x X) t = 2*q Q X t
  first : Component G Q X G (fun y => P y/G y-2+2*G y)
  second : Component G Q X P (fun y => K/(G y*P y^2)-P y/G y+2*G y)

/-- An analytic orbit with positive inward slope admits the reciprocal
axis chart with its analytic parity, its signed square root and the
differential equations giving the two integral equations. -/
theorem chart (h : Germ g p κ K G P Q) (hk : 0 < κ) : ∃ X, Reciprocal G P Q X κ K := by
  obtain ⟨X,u⟩ := inverse h hk
  obtain ⟨ax,aZ,aq,az⟩ := analytic h u
  have even (t : ℝ) : x X (-t) = x X t := by simp [x]
  have odd (t : ℝ) : q Q X (-t) = -q Q X t := by simp [q,even]
  have rad := change h hk u
  refine ⟨X,u,ax,aZ,aq,az,even,?_,odd,?_,?_,rad,
    component h hk u h.ag h.pg h.u, component h hk u h.ap h.pp h.v⟩
  · intro t; simp only [Z,even]
  · intro t; simp [z,vel,odd,even]
  · filter_upwards [rad.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht pos
    exact mul_pos pos ht.1

#print axioms chart
end PC3461.AdSChart
end
