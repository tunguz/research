import CreatedDual

/- The second derivatives of an arbitrary nonlinear coordinate map occur
in both the connection and the derivative of the one-form. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Intrinsic.Scalar
open PC3461.Field PC3461.Action Geodesic LensTorus Section
attribute [local instance] iD iD' iM iM' iT iT'

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {a : H} {f : Domain → T} {x : Domain}

def acc (f : Domain → T) (x : Domain) (i j : Idx) :=
  fderiv ℝ (fderiv ℝ f) x (Intrinsic.basis i) (Intrinsic.basis j)

theorem acc_sym (h : ContDiffAt ℝ ∞ f x) (i j : Idx) : acc f x i j = acc f x j i :=
  h.isSymmSndFDerivAt (by simp) _ _

theorem path (h : ContDiffAt ℝ ∞ f x) (i : Idx) :
    HasDerivAt (fun t => f (Null.step x i t)) (frame f x i) 0 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Null.step_d x i) (Null.step_zero x i).symm

theorem frame_d (h : ContDiffAt ℝ ∞ f x) (i j : Idx) :
    HasDerivAt (fun t => frame f (Null.step x i t) j) (acc f x i j) 0 := by
  have df := (h.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Null.step_d x i) (Null.step_zero x i).symm
  simpa only [map_zero,add_zero] using! d.clm_apply (hasDerivAt_const 0 (Intrinsic.basis j))

theorem dh (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x) (i j : Idx) :
    diff i (fun y => (pull (A.g a) (A.h a) f).h y j) x =
      fderiv ℝ (A.h a) (f x) (frame f x i) (frame f x j) + A.h a (f x) (acc f x i j) := by
  have d := ((A.smooth_h a _ u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (path h i) (by simp)
  simpa only [Null.step_zero,Function.comp_apply] using! (d.clm_apply (frame_d h i j)).deriv

theorem dg (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x) (i j k : Idx) :
    Null.g1 (pull (A.g a) (A.h a) f) x i j k =
      fderiv ℝ (A.g a) (f x) (frame f x i) (frame f x j) (frame f x k) +
      A.g a (f x) (acc f x i j) (frame f x k) +
      A.g a (f x) (frame f x j) (acc f x i k) := by
  have d := ((A.smooth_g a _ u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (path h i) (by simp)
  simpa only [Null.step_zero,Function.comp_apply,add_apply] using!
    ((d.clm_apply (frame_d h i j)).clm_apply (frame_d h i k)).deriv

def lower (B : Geodesic.Tensor) (i j : T) : Geodesic.Dual where
  toFun z := (B i j z + B j i z - B z i j) / 2
  map_add' := by
    intros
    simp only [map_add,add_apply]
    ring
  map_smul' := by
    intros
    simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  cont := by fun_prop

theorem lower_eval (B : Geodesic.Tensor) (i j z : T) :
    lower B i j z=(B i j z + B j i z - B z i j) / 2 := rfl

theorem law (u : f x ∈ (A.coord a).source) (h : ContDiffAt ℝ ∞ f x) (l i j : Idx) :
    Null.low (pull (A.g a) (A.h a) f) x l i j =
      lower (fderiv ℝ (A.g a) (f x)) (frame f x i) (frame f x j) (frame f x l) +
      A.g a (f x) (frame f x l) (acc f x i j) := by
  rw [Null.low,dg u h,dg u h,dg u h,lower_eval,acc_sym h j i,acc_sym h l i,acc_sym h l j,
    A.sym _ _ u (acc f x i j),A.sym _ _ u (acc f x i l)]
  ring

#print axioms dh
#print axioms law
end PC3461.Intrinsic.Scalar
end
