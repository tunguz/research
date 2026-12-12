import PairExtend

/- Recover the horizon pair in any adapted chart directly from
the five-dimensional quadratic form.  The logarithmic derivative
of the warp must be included in the horizon one-form. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

abbrev Field := E → E → ℝ
def warp (d : Field) (x : T) := d (0,0,x) (1,1,0)/2
def metric (d : Field) (x u : T) := d (0,0,x) (0,0,u)
def mixed (d : Field) (x u : T) :=
  (d (0,1,x) (1,0,u)-d (0,1,x) (1,0,0)-metric d x u)/2
def form (d : Field) (x u : T) :=
  (mixed d x u - fderiv ℝ (warp d) x u) / warp d x
def chart (a : Space) : Field := fun x u => a.chart.g x u u

def EqAt (d e : Field) (f : T → T) (x : T) : Prop :=
  ∀ u : T, metric d x u = metric e (f x) (D f x u) ∧
    form d x u = form e (f x) (D f x u)

def Transfer (d e : Field) (f : T → T) (x : T) : Prop :=
  ∀ R : ℝ, ∀ u : E, d (0,R,x) u = e (0,R,f x) (v u,r u,D f x (Cone.tail u))

variable {a b : Space} {x : T} {d e l : Field} {f g : T → T}

theorem EqAt.comp (h : EqAt d e f x) (k : EqAt e l g (f x))
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    EqAt d l (g ∘ f) x := by
  intro u
  unfold D
  rw [fderiv_comp _ dg df]
  exact ⟨(h u).1.trans (k _).1,(h u).2.trans (k _).2⟩

theorem Transfer.warp (h : Transfer d e f x) : Pair.warp d x = Pair.warp e (f x) := by
  unfold Pair.warp
  have e' := h 0 (1,1,0)
  rw [show Cone.tail (1,1,0) = 0 from rfl,map_zero] at e'
  exact congrArg (·/2) e'

theorem Transfer.eqAt (h : ∀ᶠ y in 𝓝 x, Transfer d e f y)
    (df : DifferentiableAt ℝ f x) (de : DifferentiableAt ℝ (Pair.warp e) (f x)) :
    EqAt d e f x := by
  have h0 := h.self_of_nhds
  have eq : Pair.warp d =ᶠ[𝓝 x] Pair.warp e ∘ f :=
    h.mono (fun _ hy => hy.warp)
  have dx := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ de df] at dx
  intro u
  have m : metric d x u = metric e (f x) (D f x u) := h0 0 (0,0,u)
  refine ⟨m,?_⟩
  have z := h0 1 (1,0,0)
  rw [show Cone.tail (1,0,0) = 0 from rfl,map_zero] at z
  rw [form,form,h0.warp,dx,mixed,mixed,m,h0 1 (1,0,u),z]
  rfl

theorem chart_metric (fa : Full a) (hx : x ∈ dom) (u : T) :
    metric (chart a) x u = gram a x u u := by
  have e := square fa (show ((0,0,x):E) ∈ band from hx) (0,0,u)
  simpa only [show v (0,0,u) = 0 from rfl,mul_zero,zero_pow (by decide : (2:ℕ)≠0),
    neg_zero,zero_mul,add_zero,zero_add,tilt,zero_smul] using! e

theorem chart_warp (fa : Full a) (hx : x ∈ dom) : warp (chart a) x = a.G x.1 := by
  rw [warp,chart,square fa (show ((0,0,x):E) ∈ band from hx)]
  simp [tilt,show r (0,0,x) = 0 from rfl,show v (1,1,0) = 1 from rfl,show r (1,1,0)=1 from rfl,
    show Cone.tail (1,1,0)=0 from rfl,gram,diag,shear,show Cone.tail (0,0,x) = x from rfl]

theorem chart_diff (fa : Full a) (hx : x ∈ dom) :
    HasFDerivAt (warp (chart a)) (deriv a.G x.1 • X) x := by
  have h := (PositiveReduction.dif a.model.cg (show X x ∈ J from hx)).comp_hasFDerivAt x X.hasFDerivAt
  have e : warp (chart a) =ᶠ[𝓝 x] a.G ∘ X :=
    (opened.eventually_mem hx).mono (fun _ hy => chart_warp fa hy)
  apply HasFDerivAt.congr_of_eventuallyEq _ e
  exact h

theorem chart_form (fa : Full a) (hx : x ∈ dom) (u : T) :
    form (chart a) x u = one a x u := by
  have p : ((0,1,x):E) ∈ band := hx
  rw [form,(chart_diff fa hx).fderiv,chart_warp fa hx,mixed,chart_metric fa hx]
  unfold chart
  rw [square fa p,square fa p]
  simp only [tilt,show v (1,0,u) = 1 from rfl,show v (1,0,0) = 1 from rfl,
    show r (1,0,u) = 0 from rfl,show r (1,0,0) = 0 from rfl,show r (0,1,x)=1 from rfl,
    show Cone.tail (0,1,x)=x from rfl,show Cone.tail (1,0,u)=u from rfl,
    show Cone.tail (1,0,0)=0 from rfl,one_mul,one_smul,zero_add,
    smul_apply,smul_eq_mul,show X u = u.1 from rfl]
  simp [one,gram,diag,shear,j]
  ring

theorem chart_eq (fa : Full a) (fb : Full b) (hx : x ∈ dom) (hf : f x ∈ dom)
    (h : EqAt (chart a) (chart b) f x) : PairEq a b f x := by
  have m (z : T) := (chart_metric fa hx z).symm.trans
    ((h z).1.trans (chart_metric fb hf _))
  refine ⟨fun u w => ?_,fun u => (chart_form fa hx u).symm.trans
    ((h u).2.trans (chart_form fb hf _))⟩
  have pol (a : Space) (x u w : T) :
      gram a x (u+w) (u+w) = gram a x u u + 2*gram a x u w + gram a x w w := by
    simp only [gram,diag,shear,Prod.fst_add,Prod.snd_add]
    ring
  have e := m (u+w)
  rw [map_add,pol a,pol b] at e
  linarith [m u,m w]

#print axioms Transfer.eqAt
#print axioms chart_warp
#print axioms chart_form
#print axioms chart_eq
end PC3461.Pair
end
