import BaseRigid

/- Linear part of an arbitrary regular isometry of a varying profile.
The Jacobian is positive even for a simultaneous reversal of the
two base coordinates. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Nonhom
open Global AdSGeometry

variable {a b : Space} {x y : E} {s : Set E} {f : E → E} {j u c d : ℝ}

def linear (a b : Space) (c u : ℝ) : E →L[ℝ] E :=
  push a b 1 u + v.smulRight ((c-1) • T) + r.smulRight ((c⁻¹-1) • M)

theorem apply_linear (x : E) :
    linear a b c u x = push a b 1 u x + v x • (c-1) • T + r x • (c⁻¹-1) • M := rfl

@[simp] theorem linear_X (x : E) : ξ (linear a b c u x) = u*ξ x := by
  simp [apply_linear,show ξ T = 0 from rfl,show ξ M = 0 from rfl]

theorem linear_turn (sg : u^2 = 1) (x : E) (w : Plane) :
    linear a b c u (shift x w) = shift (linear a b c u x) (Angle a b u sg w) := by
  rw [apply_linear,apply_linear,shift_v,shift_r,push_shift a b sg]
  unfold shift
  module

theorem sign (h : Angular a b s f j u) (nz : c ≠ 0) (hx : x ∈ s)
    (base : D f x T = c • T ∧ D f x M = c⁻¹ • M) : j = 1 := by
  rw [← h.jacobian x hx,jac,base.1,base.2]
  simp [nz]

theorem derivative (ha : Twisted a) (vary : Varying a) (h : Angular a b s f 1 u)
    (hx : x ∈ s) (base : D f x T = c • T ∧ D f x M = c⁻¹ • M) :
    D f x = linear a b c u := by
  have ht : push a b 1 u T = T := by
    change ((1:ℝ),0,u*0,1*(0+gauge a b u*0),1*(u*0)) = T
    simp [T]
  have hm : push a b 1 u M = M := by
    change ((0:ℝ),1,u*0,1*(0+gauge a b u*0),1*(u*0)) = M
    simp [M]
  apply ContinuousLinearMap.ext
  intro w
  have hv : w-v w • T-r w • M ∈ V := by simp [memV]
  have e := h.vertical ha vary hx hv
  simp only [map_sub,map_smul,ht,hm,base.1,base.2] at e
  rw [apply_linear]
  linear_combination (norm := module) e

theorem patch (ha : Twisted a) (vary : Varying a) (h : Angular a b s f 1 u)
    (base : ∀ x ∈ s, D f x T = c • T ∧ D f x M = c⁻¹ • M)
    (hx : x ∈ s) (hy : y ∈ s) :
    f y = f x + linear a b c u (y-x) := by
  obtain ⟨z,hz⟩ := h.iso.dom.exists_eq_add_of_fderiv_eq h.iso.connected.isPreconnected
    (fun _ ht => (h.iso.df ht).differentiableWithinAt)
    (g := linear a b c u) (linear a b c u).differentiable.differentiableOn
    (fun t ht => (derivative ha vary h ht (base t ht)).trans
      (linear a b c u).hasFDerivAt.fderiv.symm)
  rw [hz hy,hz hx,map_sub]
  module

#print axioms linear_turn
#print axioms derivative
#print axioms patch

end PC3461.Nonhom
end
