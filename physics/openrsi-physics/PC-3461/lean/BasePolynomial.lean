import BaseHessian

/- Integrate Hess R = R g on an arbitrary connected overlap. The three
successive coefficients are determined by R and its two first partial
derivatives everywhere on the overlap. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

variable {x : E} {s : Set E} {f : E → E}

def A (f : E → E) (x : E) := r (D f x M)
def B (f : E → E) (x : E) := r (f x)-r x*A f x
def C (f : E → E) (x : E) := r (D f x T)-r x*B f x

theorem Local.dA (h : Local s f) (hx : x ∈ s) (u : E) :
    HasDerivAt (fun t => A f (ray x u t)) (B f x * v u) 0 := by
  refine (h.second hx u M r).congr_deriv ?_
  simp [h.hessian hx,g,B,A]

theorem Local.dB (h : Local s f) (hx : x ∈ s) (u : E) :
    HasDerivAt (fun t => B f (ray x u t)) (C f x * v u) 0 := by
  refine ((proj r (along (h.df hx) u)).fun_sub
    ((proj r (ray_d x u)).fun_mul (h.dA hx u))).congr_deriv ?_
  simp only [ray_zero,C,A]
  change r (D f x u) - _ = _
  rw [h.dR hx u]
  ring

theorem Local.dC (h : Local s f) (hx : x ∈ s) (u : E) :
    HasDerivAt (fun t => C f (ray x u t)) 0 0 := by
  refine ((h.second hx u T r).fun_sub ((proj r (ray_d x u)).fun_mul (h.dB hx u))).congr_deriv ?_
  simp only [ray_zero,h.hessian hx,g,vT,rT,C,B,A]
  ring

theorem Local.constraint (h : Local s f) (hx : x ∈ s) :
    B f x^2 = 2*A f x*C f x := by
  unfold C B A
  linear_combination -h.eikonal hx

def poly (a b c V R : ℝ) := (a+b*V+c*V^2/2)*R + b+c*V

private theorem integrate {P : E → ℝ} (h : Local s f)
    (dP : ∀ x ∈ s, DifferentiableAt ℝ P x) {a b : ℝ}
    (dr : ∀ x ∈ s, ∀ u, HasDerivAt (fun t => P (ray x u t)) ((a+b*v x)*v u) 0) :
    ∃ c, ∀ x ∈ s, P x = c+a*v x+b*v x^2/2 := by
  let F (y : E) := P y - (a*v y+b*v y^2/2)
  have d (y) (hy : y ∈ s) : DifferentiableAt ℝ F y := by
    have dp := dP y hy
    unfold F
    fun_prop
  have dd (y) (hy : y ∈ s) (u : E) : HasDerivAt (fun t => F (ray y u t)) 0 0 := by
    have e := proj v (ray_d y u)
    refine ((dr y hy u).fun_sub ((e.const_mul a).fun_add
      (((e.pow 2).const_mul b).div_const 2))).congr_deriv ?_
    simp only [ray_zero,Nat.reduceSub,pow_one]
    ring
  obtain ⟨c,hc⟩ := Global.constant h.dom h.conn.isPreconnected d dd
  exact ⟨c,fun x hx => by unfold F at hc; linarith [hc x hx]⟩

theorem Local.polynomial (h : Local s f) :
    ∃ a b c, b^2=2*a*c ∧ ∀ x ∈ s, r (f x) = poly a b c (v x) (r x) := by
  have da (x) (hx : x ∈ s) : DifferentiableAt ℝ (A f) x :=
    r.differentiableAt.comp x ((h.d2 hx).clm_apply (differentiableAt_const _))
  have db (x) (hx : x ∈ s) : DifferentiableAt ℝ (B f) x :=
    (r.differentiableAt.comp x (h.df hx)).sub (r.differentiableAt.mul (da x hx))
  have dc (x) (hx : x ∈ s) : DifferentiableAt ℝ (C f) x :=
    (r.differentiableAt.comp x ((h.d2 hx).clm_apply (differentiableAt_const _))).sub
      (r.differentiableAt.mul (db x hx))
  obtain ⟨c,hc⟩ := Global.constant h.dom h.conn.isPreconnected dc (fun _ hy => h.dC hy)
  obtain ⟨b,hb⟩ := integrate (a := c) (b := 0) h db (fun x hx u =>
    (h.dB hx u).congr_deriv (by rw [hc x hx,zero_mul,add_zero]))
  simp only [zero_mul,zero_div,add_zero] at hb
  obtain ⟨a,ha⟩ := integrate (a := b) (b := c) h da (fun x hx u =>
    (h.dA hx u).congr_deriv (by rw [hb x hx]))
  refine ⟨a,b,c,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.conn.nonempty
    have e := h.constraint hx
    rw [ha x hx,hb x hx,hc x hx] at e
    linear_combination e
  intro x hx
  rw [poly,← ha x hx]
  have e := hb x hx
  unfold B at e
  linear_combination e

#print axioms Local.constraint
#print axioms Local.polynomial
end PC3461.Base
end
