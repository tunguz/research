import GlobalConstant
import AdSTwist

/- A regular-patch differential has one base Jacobian throughout the
patch. Its vertical and horizontal derivatives are obtained separately
from the bracket calculation and the horizontal metric block. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist

structure Space where
  chart : Chart
  G : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  ω : ℝ → ℝ
  K : ℝ
  model : Model K G P Q
  metric : Biaxial chart G (fun t => Q t/G t) P ω
  unit : chart.c = 1

structure Rel (a b : Space) (s : Set E) (f : E → E) : Prop
    extends LeafIso a.chart b.chart s f where
  connected : IsConnected s
  left : ∀ x ∈ s, X x ∈ J
  right : ∀ x ∈ s, X (f x) ∈ J

variable {a b : Space} {s : Set E} {f : E → E} {x : E}

def ξ : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
def θ : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
def η : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))

theorem Space.dx (a : Space) (hx : X x ∈ J) (u : E) :
    fderiv ℝ a.chart.G x u = deriv a.G (X x) * ξ u := by
  have dx := (PositiveReduction.dif a.model.cg hx).comp_hasFDerivAt x ξ.hasFDerivAt
  have eq : a.G ∘ X = a.chart.G := funext fun z => (a.metric.warp z).symm
  rw [eq] at dx
  rw [dx.fderiv]
  rfl

theorem horizontal_zero (x u : E) : ξ (hor x u) = 0 := by
  simp [hor,L,show ξ T = 0 from rfl,show ξ e = 0 from rfl,show ξ M = 0 from rfl]

theorem Rel.hor (h : Rel a b s f) (hx : x ∈ s) (u : E) :
    ξ (D f x (AdSGeometry.hor x u)) = 0 := by
  have eq := h.horizontal hx (AdSGeometry.hor x u) (by
    intro z hz
    simp [AdSGeometry.hor,(h.src x hx).l z hz,(h.src x hx).m z hz])
  exact (congrArg ξ eq).trans (horizontal_zero _ _)

theorem Rel.log (h : Rel a b s f) (hx : x ∈ s) (u : E) :
    logPart b.chart (f x) (D f x u) = logPart a.chart x u := by
  obtain ⟨σ,_,ori⟩ := h.orientation h.connected.isPreconnected
  have hu : u - AdSGeometry.hor x u ∈ V := by simp [memV,AdSGeometry.hor]
  have eq := h.warp ori hx hu
  simp only [logPart,b.dx (h.right x hx), a.dx (h.left x hx), map_sub,h.hor hx,
    horizontal_zero, sub_zero] at eq ⊢
  exact eq

theorem constant {g : E → ℝ} (op : IsOpen s) (conn : IsPreconnected s)
    (d : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (dr : ∀ x ∈ s, ∀ u : E, HasDerivAt (fun t => g (ray x u t)) 0 0) :
    ∃ c : ℝ, ∀ x ∈ s, g x = c := by
  refine op.exists_is_const_of_fderiv_eq_zero conn
    (fun x hx => (d x hx).differentiableWithinAt) ?_
  intro x hx
  exact ContinuousLinearMap.ext (fun u => (along (d x hx) u).unique (dr x hx u))

theorem Rel.factor (h : Rel a b s f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, b.G (X (f x)) = c*a.G (X x) := by
  let g := fun x => b.chart.G (f x)/a.chart.G x
  have d (x) (hx : x ∈ s) : DifferentiableAt ℝ g x := by
    simp only [g,div_eq_mul_inv]
    exact ((h.tgt _ hx).diff.comp x (h.df hx)).mul
      ((h.src _ hx).diff.inv (h.src _ hx).pos.ne')
  have dr (x) (hx : x ∈ s) (u : E) : HasDerivAt (fun t => g (ray x u t)) 0 0 := by
    have hb := (h.tgt x hx).diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (along (h.df hx) u) (by simp)
    have ha := along (h.src x hx).diff u
    refine (hb.fun_div ha (by rw [ray_zero]; exact (h.src _ hx).pos.ne')).congr_deriv ?_
    have eq := h.log hx u
    unfold logPart at eq
    rw [div_eq_div_iff (h.tgt _ hx).pos.ne' (h.src _ hx).pos.ne'] at eq
    simp only [Function.comp_apply, ray_zero]
    rw [eq, mul_comm _ (b.chart.G _), sub_self, zero_div]
  obtain ⟨c,hc⟩ := constant h.dom h.connected.isPreconnected d dr
  obtain ⟨x,hx⟩ := h.connected.nonempty
  refine ⟨c, (div_pos (h.tgt x hx).pos (h.src x hx).pos).trans_eq (hc x hx), ?_⟩
  intro y hy
  rw [← b.metric.warp,← a.metric.warp]
  exact (div_eq_iff (h.src _ hy).pos.ne').mp (hc y hy)

theorem Space.ee (a : Space) (x : E) : a.chart.g x e e = a.P (X x) := by
  rw [a.metric.vertical x _ eV _ eV]
  simp [X,α,β,e]

structure Scaled (a b : Space) (s : Set E) (f : E → E) (c j : ℝ) : Prop
    extends Rel a b s f where
  pos : 0 < c
  fixed : ∀ x ∈ s, jac f x = j
  sign : (c*j)^2 = 1
  warpEq : ∀ x ∈ s, b.G (X (f x)) = c*a.G (X x)
  normEq : ∀ x ∈ s, b.P (X (f x)) = c^2*a.P (X x)

theorem Rel.scaled (h : Rel a b s f) : ∃ c j, Scaled a b s f c j := by
  obtain ⟨c,hc,g⟩ := h.factor
  obtain ⟨σ,sq,ori⟩ := h.orientation h.connected.isPreconnected
  let j := σ/c
  have sj : (c*j)^2 = 1 := by unfold j; rw [mul_div_cancel₀ _ hc.ne',sq]
  have eq (x) (hx : x ∈ s) : jac f x = j := by
    have e := ori x hx
    rw [b.metric.warp,a.metric.warp,g x hx] at e
    apply (eq_div_iff hc.ne').mpr
    apply mul_right_cancel₀ (a.model.pg _ (Ioo_subset_Icc_self (h.left _ hx))).ne'
    linear_combination e
  refine ⟨c,j,h,hc,eq,sj,g,?_⟩
  intro x hx
  have e' := h.met x hx e e
  simp only [a.ee,h.bracket hx,eq x hx,map_smul,LinearMap.smul_apply,smul_eq_mul,b.ee] at e'
  rw [e']
  linear_combination -b.P (X (f x)) * sj

#print axioms Rel.log
#print axioms Rel.scaled
end PC3461.Global
end
