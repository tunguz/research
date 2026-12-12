import NullDifferentiate

/- The spatial part of the all-lowered curvature, with an inverse-metric trace. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

def spatialR (c : Components) (x : Domain) (l i b j : Idx) :=
  (g2 c x b i l j + g2 c x j l i b - g2 c x j i l b - g2 c x b l i j)/2 +
    (∑ k, low c x k j l*c.Γ x k b i) - (∑ k, low c x k b l*c.Γ x k i j)

def trace (c : Components) (x : Domain) (f : Idx → Idx → ℝ) :=
  ∑ l, ∑ b, (c.g x)⁻¹ l b * f l b

namespace Regular
variable (a : Regular c x)
include a

theorem sym_here (i j : Idx) : c.g x i j=c.g x j i := a.sym.self_of_nhds _ _

theorem inv_sym (i j : Idx) : (c.g x)⁻¹ i j=(c.g x)⁻¹ j i := by
  have e : (c.g x).IsSymm := Matrix.ext fun _ _ => a.sym_here _ _
  exact congrArg (fun b => b j i) e.inv.eq

theorem inverse (i j : Idx) : ∑ k, (c.g x)⁻¹ i k*c.g x k j = if i=j then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul (c.g x) ((Matrix.isUnit_iff_isUnit_det _).mp a.inv)
  simpa only [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun b => b i j) h

theorem spatialR_eq (l i b j : Idx) :
    spatialR c x l i b j = ∑ m, c.g x l m * (upper c x m b i j - upper c x m j b i) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [a.upper_eq,a.upper_eq,a.dlow_eq,a.dlow_eq,spatialR,
    a.dd_sym b i j l,a.dd_sym j i b l,a.dd_sym j l b i,a.dd_comm j b i l]
  ring

theorem trace_R (i j : Idx) :
    trace c x (fun l b => spatialR c x l i b j) =
      ∑ b, (upper c x b b i j - upper c x b j b i) := by
  rw [trace,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let t : Idx → ℝ := fun m => upper c x m b i j - upper c x m j b i
  have z := Matrix.nonsing_inv_mul (c.g x) ((Matrix.isUnit_iff_isUnit_det _).mp a.inv)
  have e : (c.g x)⁻¹ *ᵥ (c.g x *ᵥ t)=t := by rw [Matrix.mulVec_mulVec,z,one_mulVec]
  refine Eq.trans ?_ (congrFun e b)
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  rw [a.inv_sym l b,a.spatialR_eq]
end Regular

#print axioms Regular.inv_sym
#print axioms Regular.inverse
#print axioms Regular.spatialR_eq
#print axioms Regular.trace_R
end PC3461.Null
end
