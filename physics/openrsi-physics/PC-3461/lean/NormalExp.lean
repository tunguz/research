import NormalSolve

/- The time-one endpoint map is smooth and tangent to the identity.
Time-rescaling and uniqueness of derivatives on the closed interval
identify its first and second radial differentials, including at
the endpoint itself. -/
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

def exp (b : T → Stage) := endpoint ∘ b
def DD (f : T → T) := fderiv ℝ (fderiv ℝ f)

theorem scale_D (x : T) (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
  simpa using! (hasDerivAt_id' t).smul_const x

namespace Spray.Family
variable {a : Spray} {b : T → Stage} {r : ℝ} (g : a.Family b r) {v : T}
include g

theorem smooth_exp (hv : v ∈ ball 0 r) : ContDiffAt ℝ ∞ (exp b) v :=
  endpoint.contDiff.contDiffAt.comp v (g.smooth _ hv)
theorem centered_exp : exp b 0=0 := by simp [exp,g.centered]
theorem derivative_exp : HasFDerivAt (exp b) (ContinuousLinearMap.id ℝ T) 0 := by
  have e : endpoint.comp start = ContinuousLinearMap.id ℝ T := by
    apply ContinuousLinearMap.ext
    exact straight
  rw [← e]
  exact endpoint.hasFDerivAt.comp 0 g.D

theorem image (hv : v ∈ ball 0 r) : exp b v ∈ a.U :=
  (g.ok v hv (1:Clock)).1

theorem ray (hv : v ∈ ball 0 r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    exp b (t • v)=sample (position (b v)) t := by
  let s : Clock := ⟨t,ht⟩
  change endpoint (b ((s:ℝ) • v))=sample _ s
  rw [g.scale v hv s,endpoint_eq,position_scale,mul_one,sample_val]

theorem velocity (hv : v ∈ ball 0 r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (exp b) (t • v) v=sample (speed (b v)) t := by
  have c : ContDiffAt ℝ ∞ (exp b) (t • v) := g.smooth_exp (scaled_mem hv ⟨t,ht⟩)
  have d := (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (scale_D v t)
  have e := (position_D (b v) ht).congr (f₁:=exp b ∘ (fun s : ℝ => s • v))
    (fun _ h => g.ray hv h) (g.ray hv ht)
  have k := uniqueDiffOn_Icc zero_lt_one _ ht
  exact (d.hasDerivWithinAt.derivWithin k).symm.trans (e.derivWithin k)

theorem acceleration (hv : v ∈ ball 0 r) :
    DD (exp b) v v v = a.force (exp b v,fderiv ℝ (exp b) v v) := by
  have i : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have c := ((g.smooth_exp hv).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have h := c.hasFDerivAt.comp_hasDerivAt_of_eq 1 (scale_D v 1) (by simp)
  have d : HasDerivAt (fun s : ℝ => fderiv ℝ (exp b) (s • v) v) (DD (exp b) v v v) 1 := by
    simpa only [map_zero,add_zero] using! (h.clm_apply (hasDerivAt_const (1:ℝ) v))
  have e := (speed_D (b v) i).congr
    (f₁:=fun s : ℝ => fderiv ℝ (exp b) (s • v) v) (fun _ h => g.velocity hv h)
    (g.velocity hv i)
  have k := uniqueDiffOn_Icc zero_lt_one _ i
  have m := (d.hasDerivWithinAt.derivWithin k).symm.trans (e.derivWithin k)
  have n : fderiv ℝ (exp b) v v=speed (b v) 1 := by
    simpa [sample,clip] using! (g.velocity hv i)
  rw [m,n,(a.equation_iff _ _).mp (g.solved v hv) |>.2]
  change sample _ ((1:Clock):ℝ)=_
  rw [sample_val,a.value (g.ok v hv)]
  rfl

#print axioms derivative_exp
#print axioms velocity
#print axioms acceleration
end Spray.Family
end PC3461.Geodesic
end
