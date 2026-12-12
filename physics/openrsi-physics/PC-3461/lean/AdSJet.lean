import AdSNormal

/- The metric on an adapted patch as a differentiable field of
bilinear maps. Relate its Fréchet derivatives to the ray formulas. -/
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PC3461.AdSJet
open AdSGeometry AdSNormal

abbrev Form := E →L[ℝ] E →L[ℝ] ℝ
set_option synthInstance.maxHeartbeats 500000
local instance iF : NormedAddCommGroup Form := inferInstance
local instance iF' : NormedSpace ℝ Form := inferInstance
local instance iG : NormedAddCommGroup (E →L[ℝ] Form) := inferInstance
local instance iG' : NormedSpace ℝ (E →L[ℝ] Form) := inferInstance
def coeff (a : Chart) (x : E) : Form :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp (a.g x))

variable {a b : Chart} {x : E} {s : Set E} {f : E → E}
@[simp] theorem app (a : Chart) (x u w : E) : coeff a x u w = a.g x u w := rfl

def Smooth (a : Chart) (x : E) := ContDiffAt ℝ 2 (coeff a) x

theorem Smooth.d (h : Smooth a x) (i j : E) :
    DifferentiableAt ℝ (fun y => a.g y i j) x :=
  ((ContDiffAt.differentiableAt h (by norm_num)).clm_apply
    (differentiableAt_const i)).clm_apply (differentiableAt_const j)

theorem Smooth.first (h : Smooth a x) (p i j : E) :
    dg a x p i j = fderiv ℝ (coeff a) x p i j := by
  have e := ((along (ContDiffAt.differentiableAt h (by norm_num)) p).clm_apply
    (hasDerivAt_const 0 i)).clm_apply (hasDerivAt_const 0 j)
  simpa only [dg,app,map_zero,add_zero] using e.deriv

theorem Smooth.d₂ (h : Smooth a x) : DifferentiableAt ℝ (fderiv ℝ (coeff a)) x :=
  (ContDiffAt.fderiv_right h (m := 1) (by norm_num)).differentiableAt (by simp)

theorem Smooth.second (h : Smooth a x) (u p i j : E) :
    ddg a x u p i j = fderiv ℝ (fderiv ℝ (coeff a)) x u p i j := by
  have e := (((along h.d₂ u).clm_apply (hasDerivAt_const 0 p)).clm_apply
    (hasDerivAt_const 0 i)).clm_apply (hasDerivAt_const 0 j)
  have eq : (fun t => dg a (ray x u t) p i j) =ᶠ[𝓝 (0:ℝ)]
      (fun t => fderiv ℝ (coeff a) (ray x u t) p i j) := by
    have cont : Tendsto (ray x u) (𝓝 0) (𝓝 x) := by
      simpa using (ray_d x u).continuousAt.tendsto
    filter_upwards [cont.eventually (ContDiffAt.eventually h (by norm_num))] with t ht
    exact Smooth.first ht p i j
  exact eq.deriv_eq.trans (by simpa only [map_zero,add_zero] using e.deriv)

theorem Smooth.symm (h : Smooth a x) (u p i j : E) :
    ddg a x u p i j = ddg a x p u i j := by
  rw [h.second,h.second,ContDiffAt.isSymmSndFDerivAt h (by norm_num) u p]

theorem first (h : AdSGeometry.Isometry a b s f) (hx : x ∈ s)
    (hb : Smooth b (f x)) (p i j : E) :
    dg a x p i j = dg b (f x) (D f x p) (D f x i) (D f x j) +
      b.g (f x) (D₂ f x p i) (D f x j) + b.g (f x) (D f x i) (D₂ f x p j) := by
  have dg' := (ContDiffAt.differentiableAt hb (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (along (h.df hx) p) (by simp)
  have d (w : E) := (along (h.d2 hx) p).clm_apply (hasDerivAt_const 0 w)
  have e := (dg'.clm_apply (d i)).clm_apply (d j)
  have eq : (fun t => a.g (ray x p t) i j) =ᶠ[𝓝 (0:ℝ)]
      (fun t => coeff b (f (ray x p t)) (D f (ray x p t) i) (D f (ray x p t) j)) := by
    filter_upwards [ray_mem h.dom hx p] with t ht
    exact h.met _ ht i j
  rw [hb.first]
  exact eq.deriv_eq.trans (by
    simpa only [Function.comp_apply,ray_zero,map_zero,add_zero,add_apply,
      app] using e.deriv)

#print axioms Smooth.first
#print axioms Smooth.second
#print axioms Smooth.symm
#print axioms first
end PC3461.AdSJet
end
