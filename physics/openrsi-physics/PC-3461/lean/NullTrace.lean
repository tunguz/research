import NullCurvature

/- Trace in the three spatial directions reproduces the intrinsic Ricci convention. The mixed and null contractions then have the indicated signs. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

namespace Regular
variable (a : Regular c x)
include a

theorem trace_ricci (i j : Idx) :
    trace c x (fun l b => spatialR c x l i b j) = c.ric x i j := by
  rw [a.trace_R,Components.ric,diff_sum (f:=fun m y => c.Γ y m m i)
    (fun m => a.smooth_Γ m m i)]
  simp only [upper,dΓ,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun b k => c.Γ x b b k * c.Γ x k i j),
    Finset.sum_comm (f:=fun b k => c.Γ x b j k * c.Γ x k b i)]
  ring
end Regular

def normH (c : Components) (x : Domain) :=
  trace c x (fun i j => c.h x i*c.h x j)

def cross (c : Components) (x : Domain) (i j : Idx) :=
  c.cov x i j/2 - c.h x i*c.h x j/4

theorem potential (c : Components) (x : Domain) (Λ : ℝ) :
    c.coefficient Λ x = Λ + normH c x/4 - trace c x (cross c x) := by
  unfold Components.coefficient normH cross trace
  simp only [mul_sub,mul_div_assoc',Finset.sum_sub_distrib,← Finset.sum_div]
  ring

theorem equation {Λ : ℝ} (h : ∀ i j, cross c x i j + cross c x j i +
    c.ric x i j = Λ*c.g x i j) : c.Equation Λ x := by
  intro i j
  rw [← h,cross,cross]
  ring

#print axioms Regular.trace_ricci
#print axioms potential
#print axioms equation
end PC3461.Null
end
