import IntrinsicGram

/- Smoothness of the potential formula, including the matrix inverse
and the actual directional derivatives from the vacuum equation. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Section
variable {x : Domain}

theorem diff_smooth {f : Domain → ℝ} (h : ContDiffAt ℝ ∞ f x) (i : Idx) :
    ContDiffAt ℝ ∞ (diff i f) x := by
  have g := (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=basis i))
  apply g.congr_of_eventuallyEq
  filter_upwards [(h.of_le (m:=1) (by simp)).eventually (by simp)] with y hy
  exact (hy.differentiableAt one_ne_zero).lineDeriv_eq_fderiv

theorem det_smooth {M : Domain → Matrix Idx Idx ℝ}
    (g : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
  simp only [det_apply',Fintype.prod_option,Fin.prod_univ_two]
  exact ContDiffAt.sum fun _ _ =>
    contDiffAt_const.mul ((g _ _).mul ((g _ _).mul (g _ _)))

theorem inv_smooth {M : Domain → Matrix Idx Idx ℝ}
    (g : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x) (unit : IsUnit (M x)) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun y => (M y)⁻¹ i j) x := by
  have ne := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  apply ((det_smooth g).inv ne).mul
  apply det_smooth
  intro r s
  by_cases e : r=j
  · simp only [e,updateRow_self]
    exact contDiffAt_const
  simp only [updateRow_ne e]
  exact g r s

namespace Components
variable {c : Components}

theorem smooth_coefficient (Λ : ℝ)
    (g : ∀ i j, ContDiffAt ℝ ∞ (fun y => c.g y i j) x)
    (h : ∀ i, ContDiffAt ℝ ∞ (fun y => c.h y i) x) (unit : IsUnit (c.g x)) :
    ContDiffAt ℝ ∞ (c.coefficient Λ) x := by
  have a := inv_smooth g unit
  have b (m i j : Idx) : ContDiffAt ℝ ∞ (fun y => c.Γ y m i j) x :=
    (ContDiffAt.sum fun l _ => (a m l).mul
      (((diff_smooth (g j l) i).add (diff_smooth (g i l) j)).sub
        (diff_smooth (g i j) l))).div_const 2
  have d (i j : Idx) : ContDiffAt ℝ ∞ (fun y => c.cov y i j) x :=
    (diff_smooth (h j) i).sub (ContDiffAt.sum fun m _ => (b m i j).mul (h m))
  exact ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (a i j).mul (((h i).mul (h j)).sub (d i j))).div_const 2).add contDiffAt_const

end Components
#print axioms inv_smooth
#print axioms Components.smooth_coefficient
end PC3461.Intrinsic
end
