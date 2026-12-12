import NullSpatial

/- Differentiate the lowered Christoffel symbol without presupposing a derivative formula for the inverse metric. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

def dlow (c : Components) (x : Domain) (b a i j : Idx) :=
  diff b (fun y => low c y a i j) x

def upper (c : Components) (x : Domain) (m b i j : Idx) :=
  dΓ c x b m i j + ∑ k, c.Γ x m b k * c.Γ x k i j


namespace Regular
variable (a : Regular c x)
include a

theorem dlow_eq (b l i j : Idx) : dlow c x b l i j =
    (g2 c x b i j l + g2 c x b j i l - g2 c x b l i j)/2 := by
  have d (p q r : Idx) : HasDerivAt (fun t => g1 c (step x b t) p q r)
      (g2 c x b p q r) 0 :=
    diff_d ((diff_smooth (a.g q r) p).differentiableAt (by simp)) b
  exact ((((d i j l).fun_add (d j i l)).fun_sub (d l i j)).div_const _).deriv

theorem lower_diff (b l i j : Idx) : dlow c x b l i j =
    ∑ m, (g1 c x b l m*c.Γ x m i j + c.g x l m*dΓ c x b m i j) := by
  have e : (fun y => low c y l i j) =ᶠ[𝓝 x] fun y => ∑ m, c.g y l m * c.Γ y m i j :=
    a.nearby.mono (fun _ hy => (lower hy _ _ _).symm)
  rw [dlow,diff_congr e,diff_sum (f:=fun m y => c.g y l m * c.Γ y m i j)
    (fun m => (a.g l m).mul (a.smooth_Γ m i j))]
  exact Finset.sum_congr rfl fun m _ => diff_mul (a.g l m) (a.smooth_Γ m i j) b

theorem upper_eq (b l i j : Idx) :
    ∑ m, c.g x l m*upper c x m b i j =
    dlow c x b l i j - ∑ m, low c x m b l*c.Γ x m i j := by
  have q : (∑ m, c.g x l m * ∑ k, c.Γ x m b k * c.Γ x k i j) =
      ∑ k, low c x l b k*c.Γ x k i j := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_mul,lower a.inv]
  rw [a.lower_diff]
  simp only [upper,mul_add,Finset.sum_add_distrib,q]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [a.compatible]
  ring
end Regular

#print axioms Regular.dlow_eq
#print axioms Regular.lower_diff
#print axioms Regular.upper_eq
end PC3461.Null
end
