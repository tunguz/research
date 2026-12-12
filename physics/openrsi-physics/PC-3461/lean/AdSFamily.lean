import AdSResponse
import AdSFlux
import AdSEndpoint

/- Identify the jointly real analytic response with the actual scalar
solutions, including the two fluxes at the degenerate axis. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSResponse
open AdSPaths AdSOrbit
local notation "I" => Icc (0:ℝ) 1

variable {G P Q : ℝ → ℝ} {g p κ K : ℝ}

def curves (G P Q : ℝ → ℝ) (K x : ℝ) : Box :=
  (path G x,path P x,path (deriv Q) x,c K)

theorem limit (h : Germ g p κ K G P Q) :
    Tendsto (curves G P Q K) (𝓝 0) (𝓝 (flat (g,p,κ,K))) := by
  have g' := scales h.ag
  have p' := scales h.ap
  have r' := scales h.aq.deriv
  rw [h.g0] at g'
  rw [h.p0] at p'
  rw [h.slope] at r'
  exact g'.prodMk_nhds (p'.prodMk_nhds (r'.prodMk_nhds tendsto_const_nhds))

private theorem unit (hk : 0 < κ) (h : Germ g p κ K G P Q) :
    ∀ᶠ x in 𝓝 (0:ℝ), IsUnit (avg (path (deriv Q) x)) := by
  have h' := avg.continuous.continuousAt.tendsto.comp (scales h.aq.deriv)
  rw [avg_const,h.slope] at h'
  have hu : IsUnit (ContinuousMap.const I κ) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun _ => hk.ne')
  exact h' (Units.isOpen.mem_nhds hu)

theorem equation (hk : 0 < κ) (h : Germ g p κ K G P Q) :
    ∀ᶠ x in 𝓝 (0:ℝ), let v := curves G P Q K x
      v - x • inc v = flat (g,p,κ,K) ∧ out x v = (G x,P x,deriv Q x,Q x) := by
  filter_upwards [tracks h.ag,tracks h.ap,tracks h.aq.deriv,tracks h.aq, unit hk h,
      near h.ag.eventually_analyticAt,near h.ap.eventually_analyticAt,
      near h.aq.eventually_analyticAt,near h.pg,near h.pp,near h.acc,near h.u,near h.v]
    with x tg tp tr tq un ag ap aq pg pp acc du dv
  intro v
  have Ht : Tracks (H v) (fun y => P y/G y - 2 + 2*G y) x := by
    have gu : IsUnit (path G x) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
      (fun s => by rw [tg]; exact (pg _ s.property).ne')
    intro s
    change path P x s * Ring.inverse (path G x) s - 2 + 2*path G x s = _
    rw [inv_at gu,tg,tp]
    simp only [div_eq_mul_inv]
  have Jt : Tracks (J v) (fun y => K/(G y*P y^2) - P y/G y + 2*G y) x := by
    have gu : IsUnit (path G x) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
      (fun s => by rw [tg]; exact (pg _ s.property).ne')
    have pu : IsUnit (path P x) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
      (fun s => by rw [tp]; exact (pp _ s.property).ne')
    intro s
    change K * Ring.inverse (path G x) s * (Ring.inverse (path P x) s)^2 -
        path P x s * Ring.inverse (path G x) s + 2*path G x s = _
    rw [inv_at gu,inv_at pu,tg,tp]
    simp [div_eq_mul_inv,inv_pow,mul_assoc,mul_comm]
  have qd := primitive (g := deriv Q) tq tr (fun s hs =>
    (aq s hs).differentiableAt.hasDerivAt) 1
  rw [tq,h.q0] at qd
  constructor
  · by_cases nx : x = 0
    · rw [nx,zero_smul,sub_zero]
      subst x
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
      · ext s
        exact (tg s).trans (by simp [h.g0,flat,c])
      · ext s
        exact (tp s).trans (by simp [h.p0,flat,c])
      · ext s
        exact (tr s).trans (by simp [h.slope,flat,c])
    have first := flux nx h.q0 tg tr Ht
      (fun s => by rw [tg]; exact (pg _ s.property).ne') un aq ag du
    have second := flux nx h.q0 tp tr Jt
      (fun s => by rw [tp]; exact (pp _ s.property).ne') un aq ap dv
    have last' := primitive (g := fun t => -2+6*G t) (b := c (-2) + c 6 * path G x)
      tr (fun s => by change -2+6*path G x s = _; rw [tg]) acc
    apply Prod.ext _ (Prod.ext _ (Prod.ext _ _))
    · ext s
      change path G x s - x * (s.val * avg (path G x * avg (H v) *
        Ring.inverse (avg (path (deriv Q) x))) s) = g
      linear_combination first s + h.g0
    · ext s
      change path P x s - x * (s.val * avg (path P x * avg (J v) *
        Ring.inverse (avg (path (deriv Q) x))) s) = p
      linear_combination second s + h.p0
    · ext s
      change path (deriv Q) x s - x * (s.val * avg (c (-2) + c 6 * path G x) s) = κ
      linear_combination last' s + h.slope
    · change c K - x • (0 : AdSPaths.Path) = c K
      simp
  · simp [out,v,curves,tg 1,tp 1,tr 1] at qd ⊢
    exact qd.symm

/-- The quantifier order is joint analyticity of a single function on
the product, with equality of each nearby germ in the volume coordinate. -/
def Represents (F : ℝ × Data → Data) (y : Data) : Prop :=
  ∀ G P Q, Germ y.1 y.2.1 y.2.2.1 y.2.2.2 G P Q →
    ∀ᶠ x in 𝓝 (0:ℝ), F (x,y) = (G x,P x,deriv Q x,Q x)

theorem family (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ∃ F : ℝ × Data → Data, AnalyticAt ℝ F (0,g,p,κ,K) ∧
      ∀ᶠ y in 𝓝 (g,p,κ,K), Represents F y := by
  obtain ⟨F,ha,nearby⟩ := response hg hp hk K
  have ct : Continuous (fun y : Data => ((0:ℝ),flat y)) := by unfold flat; fun_prop
  have pos : ∀ᶠ y : Data in 𝓝 (g,p,κ,K), 0 < y.2.2.1 :=
    (show Continuous (fun y : Data => y.2.2.1) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hk)
  refine ⟨F,ha,?_⟩
  filter_upwards [ct.continuousAt.eventually (eventually_eventually_nhds.mpr nearby),pos]
    with y hy ky G P Q h
  have ht := tendsto_id.prodMk_nhds (limit h)
  filter_upwards [ht.eventually hy,equation ky h] with x uv eq
  exact (uv y eq.1).trans eq.2

#print axioms limit
#print axioms equation
#print axioms family
end PC3461.AdSResponse
end
