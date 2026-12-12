import NormalExp

/- The smooth local spray of a Riemannian metric. Raising the
covector Dg[·](v,v)/2 - Dg[v](v,·) gives the coordinate acceleration
of the geodesic with velocity v. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

abbrev Dual := T →L[ℝ] ℝ
abbrev MetricForm := T →L[ℝ] Dual
abbrev Tensor := T →L[ℝ] MetricForm

local instance iD : NormedAddCommGroup Dual := inferInstance
local instance iD' : NormedSpace ℝ Dual := inferInstance
local instance iM : NormedAddCommGroup MetricForm := inferInstance
local instance iM' : NormedSpace ℝ MetricForm := inferInstance
local instance iT : NormedAddCommGroup Tensor := inferInstance
local instance iT' : NormedSpace ℝ Tensor := inferInstance

structure LocalMetric (g : T → MetricForm) (U : Set T) : Prop where
  opened : IsOpen U
  zero : 0 ∈ U
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ g x
  sym : ∀ x ∈ U, ∀ v w, g x v w = g x w v
  positive : ∀ x ∈ U, ∀ v, v ≠ 0 → 0<g x v v

def lower (A : Tensor) (v : T) : Dual := (2:ℝ)⁻¹ • ((A.flip v).flip v)-A v v
theorem lower_eval (A : Tensor) (v w : T) : lower A v w=A w v v/2-A v v w := by
  change (2:ℝ)⁻¹ * A w v v - A v v w = _
  ring

def force (g : T → MetricForm) (z : T × T) :=
  (g z.1).inverse (lower (fderiv ℝ g z.1) z.2)

theorem force_scale (g : T → MetricForm) (x v : T) (s : ℝ) :
    force g (x,s • v)=s^2 • force g (x,v) := by
  change (g x).inverse (lower _ _) = s^2 • (g x).inverse (lower _ _)
  rw [← map_smul]
  apply congrArg (g x).inverse
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply,lower_eval,map_smul,smul_eq_mul]
  ring

namespace LocalMetric
variable {U : Set T} {g : T → MetricForm} (d : LocalMetric g U) {x : T}
include d

theorem invertible (hx : x ∈ U) : (g x).IsInvertible := by
  have i : Function.Injective (g x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v ev
    by_contra n
    have k := d.positive x hx v n
    change g x v=0 at ev
    rw [ev,zero_apply] at k
    exact lt_irrefl _ k
  have dim : Module.finrank ℝ T = Module.finrank ℝ Dual := by
    have e : (T →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Dual := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap_self]
  exact ⟨(LinearEquiv.ofBijective _ ⟨i,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp i⟩).toContinuousLinearEquiv,
    rfl⟩

theorem force_smooth (hx : x ∈ U) (v : T) : ContDiffAt ℝ ∞ (force g) (x,v) := by
  have s := d.smooth x hx
  have b : ContDiffAt ℝ ∞ (fun z : T × T => (g z.1).inverse) (x,v) :=
    ((d.invertible hx).contDiffAt_map_inverse.comp x s).comp (x,v) contDiffAt_fst
  have k : ContDiffAt ℝ ∞ (fun z : T × T => fderiv ℝ g z.1) (x,v) :=
    (s.fderiv_right (m:=∞) (by simp)).comp (x,v) contDiffAt_fst
  have flip1 : ContDiff ℝ ∞ (fun q : Tensor => q.flip) := by
    let m : Tensor →L[ℝ] Tensor :=
      (ContinuousLinearMap.flipₗᵢ ℝ T T Dual).toContinuousLinearEquiv.toContinuousLinearMap
    exact m.contDiff
  have flip2 : ContDiff ℝ ∞ (fun q : MetricForm => q.flip) := by
    let m : MetricForm →L[ℝ] MetricForm :=
      (ContinuousLinearMap.flipₗᵢ ℝ T T ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact m.contDiff
  have p : ContDiffAt ℝ ∞ (fun z : T × T => (fderiv ℝ g z.1).flip z.2) (x,v) :=
    (flip1.contDiffAt.comp (x,v) k).clm_apply contDiffAt_snd
  have m : ContDiffAt ℝ ∞ (fun z : T × T => ((fderiv ℝ g z.1).flip z.2).flip z.2) (x,v) :=
    (flip2.contDiffAt.comp (x,v) p).clm_apply contDiffAt_snd
  exact b.clm_apply (((contDiffAt_const (c:=(2:ℝ)⁻¹)).smul m).sub
    ((k.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd))

def spray (d : LocalMetric g U) : Spray :=
  ⟨U,d.opened,d.zero,force g,fun _ hx => d.force_smooth hx,force_scale g⟩

theorem formula (hx : x ∈ U) (v w : T) :
    g x (d.spray.force (x,v)) w =
      fderiv ℝ g x w v v/2 - fderiv ℝ g x v v w := by
  have i : g x ((g x).inverse (lower (fderiv ℝ g x) v)) = lower (fderiv ℝ g x) v :=
    (ContinuousLinearMap.IsInvertible.inverse_apply_eq (d.invertible hx) |>.mp rfl).symm
  exact (DFunLike.congr_fun i w).trans (lower_eval _ _ _)

#print axioms force_scale
#print axioms invertible
#print axioms force_smooth
#print axioms formula
end LocalMetric
end PC3461.Geodesic
end
