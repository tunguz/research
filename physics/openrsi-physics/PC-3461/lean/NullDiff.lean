import IntrinsicPotential

/- Directional derivatives in the spatial chart. Their product, trace and commutation rules use the actual constant coordinate directions. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Null
open PC3461.Field Intrinsic Section
variable {c : Components} {x : Domain}

def step (x : Domain) (i : Idx) (t : ℝ) := x+t • Intrinsic.basis i

@[simp] theorem step_zero (x : Domain) (i : Idx) : step x i 0=x := by simp [step]

theorem step_d (x : Domain) (i : Idx) : HasDerivAt (step x i) (Intrinsic.basis i) 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (Intrinsic.basis i)).const_add x)

theorem tend (x : Domain) (i : Idx) : Tendsto (step x i) (𝓝 0) (𝓝 x) := by
  simpa using (step_d x i).continuousAt.tendsto

theorem diff_congr {f g : Domain → ℝ} (e : f =ᶠ[𝓝 x] g) (i : Idx) :
    diff i f x=diff i g x := (e.comp_tendsto (tend x i)).deriv_eq

variable {f g : Domain → ℝ}

theorem diff_d (h : DifferentiableAt ℝ f x) (i : Idx) :
    HasDerivAt (fun t => f (step x i t)) (diff i f x) 0 := by
  exact ((show DifferentiableAt ℝ f (step x i 0) by simpa using h).comp 0
    (step_d x i).differentiableAt).hasDerivAt

theorem diff_mul (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x) (i : Idx) :
    diff i (fun y => f y*g y) x = diff i f x*g x + f x*diff i g x := by
  simpa only [step_zero] using! ((diff_d (a.differentiableAt (by simp)) i).fun_mul
    (diff_d (b.differentiableAt (by simp)) i)).deriv

theorem diff_sum {f : Idx → Domain → ℝ}
    (h : ∀ l, ContDiffAt ℝ ∞ (f l) x) (i : Idx) :
    diff i (fun y => ∑ l, f l y) x = ∑ l, diff i (f l) x :=
  (HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
    diff_d ((h l).differentiableAt (by simp)) i).deriv

theorem diff_second (h : ContDiffAt ℝ ∞ f x) (i j : Idx) :
    diff i (diff j f) x = fderiv ℝ (fderiv ℝ f) x (Intrinsic.basis i) (Intrinsic.basis j) := by
  have e : diff j f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Intrinsic.basis j) := by
    filter_upwards [(h.of_le (m:=1) (by simp)).eventually (by simp)] with y hy
    exact (hy.differentiableAt one_ne_zero).lineDeriv_eq_fderiv
  have df := (h.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 (step_d x i) (step_zero x i).symm
  rw [diff_congr e]
  simpa only [map_zero,add_zero] using! (d.clm_apply (hasDerivAt_const 0 (Intrinsic.basis j))).deriv

theorem commute (h : ContDiffAt ℝ ∞ f x) (i j : Idx) :
    diff i (diff j f) x = diff j (diff i f) x := by
  rw [diff_second h,diff_second h]
  exact h.isSymmSndFDerivAt (by simp) _ _

#print axioms diff_congr
#print axioms diff_d
#print axioms diff_mul
#print axioms diff_sum
#print axioms diff_second
#print axioms commute
end PC3461.Null
end
