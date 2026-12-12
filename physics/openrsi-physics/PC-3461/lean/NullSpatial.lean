import NullDiff

/- Lower a spatial connection index by the metric and differentiate in genuine spatial coordinates. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

structure Regular (c : Components) (x : Domain) : Prop where
  sym : ∀ᶠ y in 𝓝 x, ∀ i j, c.g y i j = c.g y j i
  g : ∀ i j, ContDiffAt ℝ ∞ (fun y => c.g y i j) x
  h : ∀ i, ContDiffAt ℝ ∞ (fun y => c.h y i) x
  inv : IsUnit (c.g x)

def g1 (c : Components) (x : Domain) (i j k : Idx) :=
  diff i (fun y => c.g y j k) x

def g2 (c : Components) (x : Domain) (i j k l : Idx) :=
  diff i (fun y => g1 c y j k l) x

def low (c : Components) (x : Domain) (l i j : Idx) :=
  (g1 c x i j l + g1 c x j i l - g1 c x l i j)/2

def dΓ (c : Components) (x : Domain) (l m i j : Idx) :=
  diff l (fun y => c.Γ y m i j) x

theorem lower (h : IsUnit (c.g x)) (l i j : Idx) :
    ∑ m, c.g x l m * c.Γ x m i j = low c x l i j := by
  let t := fun r => low c x r i j
  have e : ((c.g x)⁻¹ *ᵥ t) = fun m => c.Γ x m i j := by
    ext m
    simp only [t,low,g1,Matrix.mulVec,dotProduct,Components.Γ,mul_div_assoc',Finset.sum_div]
  have b := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have d : c.g x *ᵥ ((c.g x)⁻¹ *ᵥ t)=t := by
    rw [Matrix.mulVec_mulVec,b,one_mulVec]
  rw [e] at d
  exact congrFun d l

namespace Regular
variable (a : Regular c x)
include a

theorem dg_sym (i j l : Idx) : g1 c x i j l=g1 c x i l j :=
  diff_congr (a.sym.mono fun _ h => h _ _) i

theorem dd_sym (i j k l : Idx) : g2 c x i j k l = g2 c x i j l k :=
  diff_congr (a.sym.eventually_nhds.mono fun _ h => diff_congr
    (h.mono fun _ e => e k l) j) i

theorem dd_comm (i j k l : Idx) : g2 c x i j k l=g2 c x j i k l :=
  commute (a.g k l) _ _

theorem nearby : ∀ᶠ y in 𝓝 x, IsUnit (c.g y) := by
  have n := ((Matrix.isUnit_iff_isUnit_det _).mp a.inv).ne_zero
  filter_upwards [(det_smooth a.g).continuousAt.eventually (isOpen_ne.eventually_mem n)] with y hy
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)

theorem smooth_Γ (m i j : Idx) : ContDiffAt ℝ ∞ (fun y => c.Γ y m i j) x :=
  (ContDiffAt.sum fun l _ => (inv_smooth a.g a.inv m l).mul
    (((diff_smooth (a.g j l) i).add (diff_smooth (a.g i l) j)).sub
      (diff_smooth (a.g i j) l))).div_const 2

theorem Γ_sym (m i j : Idx) : c.Γ x m i j=c.Γ x m j i := by
  simp only [Components.Γ]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [add_comm,show diff l (fun y => c.g y i j) x = _ from a.dg_sym l i j]
  rfl

theorem compatible (i j k : Idx) :
    g1 c x i j k = low c x j i k + low c x k i j := by
  rw [low,low,a.dg_sym i k j]
  ring
end Regular

#print axioms lower
#print axioms Regular.dg_sym
#print axioms Regular.dd_sym
#print axioms Regular.dd_comm
#print axioms Regular.nearby
#print axioms Regular.smooth_Γ
#print axioms Regular.Γ_sym
#print axioms Regular.compatible
end PC3461.Null
end
