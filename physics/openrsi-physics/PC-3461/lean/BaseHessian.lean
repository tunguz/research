import BaseMetric

/- Compute the pullback Hessian of the target r-coordinate using the
polarized derivative of the base metric. No base transformation law
or geodesic-preservation hypothesis is needed. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

variable {x : E} {s : Set E} {f : E → E}

theorem Local.df (h : Local s f) (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (h.smooth x hx).differentiableAt (by norm_num)

theorem Local.d2 (h : Local s f) (hx : x ∈ s) : DifferentiableAt ℝ (D f) x :=
  ((h.smooth x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem Local.symm (h : Local s f) (hx : x ∈ s) (u w : E) :
    D₂ f x u w = D₂ f x w u :=
  (h.smooth x hx).isSymmSndFDerivAt (by simp) u w

theorem Local.second (h : Local s f) (hx : x ∈ s) (u w : E) (p : E →L[ℝ] ℝ) :
    HasDerivAt (fun t => p (D f (ray x u t) w)) (p (D₂ f x u w)) 0 := by
  simpa only [map_zero,add_zero] using proj p
    ((along (h.d2 hx) u).clm_apply (hasDerivAt_const (0:ℝ) w))

theorem Local.gradient (h : Local s f) (hx : x ∈ s) :
    ∃ p, v (D f x p) = 1 ∧ r (D f x p) = r (f x)^2 ∧
      v p = r (D f x M) ∧ r p = r (D f x T) + r x^2*r (D f x M) ∧
      ∀ u, g x u p = r (D f x u) := by
  obtain ⟨p,hp,hr⟩ := h.onto x hx (1,r (f x)^2,0,0,0)
  change v (D f x p) = 1 at hp
  change r (D f x p) = r (f x)^2 at hr
  have eq (u : E) : g x u p = r (D f x u) := by
    rw [h.met x hx,g,hp,hr]
    ring
  have vp : v p = r (D f x M) := by simpa [g] using eq M
  refine ⟨p,hp,hr,vp,?_,eq⟩
  have e := eq T
  simp only [g,vT,rT,vp] at e
  linarith

theorem Local.dR (h : Local s f) (hx : x ∈ s) (u : E) :
    r (D f x u) = r (D f x T)*v u+r (D f x M)*r u := by
  obtain ⟨p,_,_,vp,rp,e⟩ := h.gradient hx
  rw [← e u,g,vp,rp]
  ring

theorem Local.eikonal (h : Local s f) (hx : x ∈ s) :
    2*r (D f x M)*r (D f x T)+r x^2*r (D f x M)^2 = r (f x)^2 := by
  obtain ⟨p,_,hr,vp,rp,_⟩ := h.gradient hx
  rw [← hr,h.dR hx p,vp,rp]
  ring

private theorem metric_diff (h : Local s f) (hx : x ∈ s) (u w p : E) :
    g (f x) (D₂ f x u w) (D f x p) + g (f x) (D₂ f x u p) (D f x w) =
      2*r (f x)*r (D f x u)*v (D f x w)*v (D f x p) - 2*r x*r u*v w*v p := by
  have left := (((proj r (ray_d x u)).pow 2).mul_const (v w * v p)).const_sub
    (v w*r p+r w*v p)
  have dv (z) := h.second hx u z v
  have dr (z) := h.second hx u z r
  have right := (((dv w).fun_mul (dr p)).fun_add ((dr w).fun_mul (dv p))).fun_sub
    ((((proj r (along (h.df hx) u)).pow 2).fun_mul (dv w)).fun_mul (dv p))
  have e := left.unique (right.congr_of_eventuallyEq (by
    filter_upwards [ray_mem h.dom hx u] with t ht
    simpa only [g,mul_assoc,Pi.pow_apply] using h.met _ ht w p))
  simp only [ray_zero,Nat.reduceSub,pow_one,Pi.pow_apply] at e
  unfold g
  linear_combination -e

private theorem koszul (h : Local s f) (hx : x ∈ s) (u w p : E) :
    g (f x) (D₂ f x u w) (D f x p) =
    r (f x)*(r (D f x u)*v (D f x w)*v (D f x p)+
      r (D f x w)*v (D f x u)*v (D f x p)-r (D f x p)*v (D f x u)*v (D f x w)) -
    r x*(r u*v w*v p+r w*v u*v p-r p*v u*v w) := by
  have e := metric_diff h hx u w p
  have a := metric_diff h hx w u p
  have b := metric_diff h hx p u w
  rw [h.symm hx w u] at a
  rw [h.symm hx p u,h.symm hx p w] at b
  linear_combination (e+a-b)/2

/-- In covariant notation Hess R = R g. -/
theorem Local.hessian (h : Local s f) (hx : x ∈ s) (u w : E) :
    r (D₂ f x u w) =
      (r (f x)-r x*r (D f x M))*g x u w + r x*v u*v w*r (D f x T) := by
  obtain ⟨p,hp,hr,vp,rp,_⟩ := h.gradient hx
  have e := koszul h hx u w p
  rw [g,hp,hr,vp,rp] at e
  have m := h.met x hx u w
  unfold g at m ⊢
  linear_combination e - r (f x)*m

#print axioms Local.dR
#print axioms Local.eikonal
#print axioms Local.hessian
end PC3461.Base
end
