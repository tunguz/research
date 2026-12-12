import RimDisk

/- Angular changes in the effective torus lift locally through the
rod basis. Only changes given in the covering plane need to lift. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Bridge.Rim
open LensTorus PC3461.Action Orbit Global

def adjust (P Q : Rod) (v : Action.Plane) : Action.Plane :=
  ((v.1*Q.2-v.2*Q.1)/(det P Q:ℝ), (P.1*v.2-P.2*v.1)/(det P Q:ℝ))

theorem smooth_adjust (P Q : Rod) : ContDiff ℝ ∞ (adjust P Q) := by
  unfold adjust
  fun_prop

theorem adjust_eq {P Q : Rod} (h : det P Q≠0) (v : Action.Plane) :
    turns P Q (LensLattice.reduce (adjust P Q v))=LensLattice.reduce v := by
  change circle P (↑(adjust P Q v).1) + circle Q (↑(adjust P Q v).2) = _
  rw [←flow_rod,←flow_rod,flow,flow,← map_add]
  apply congrArg LensLattice.reduce
  have nz : (det P Q:ℝ)≠0 := by exact_mod_cast h
  apply Prod.ext <;>
    simp only [adjust,direction,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> simp only [det,Int.cast_sub,Int.cast_mul] <;> ring

theorem rotate_smooth {F : T → S3} {L : T → Action.Plane}
    (h : ContDiffAt ℝ ∞ (fun x => (F x).val) 0) (g : ContDiffAt ℝ ∞ L 0) :
    ContDiffAt ℝ ∞ (fun x => (rotateS (LensLattice.reduce (L x)) (F x)).val) 0 := by
  have d (v : T → ℝ) (hv : ContDiffAt ℝ ∞ v 0) :
      ContDiffAt ℝ ∞ (fun x => (AddCircle.toCircle (v x : UnitAddCircle) : ℂ)) 0 := by
    simp only [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp]
    change ContDiffAt ℝ ∞ (fun x => Complex.exp (Complex.ofRealCLM (2*Real.pi*v x)*Complex.I)) 0
    fun_prop
  exact ((d _ g.fst).mul h.fst).prodMk ((d _ g.snd).mul h.snd)

#print axioms adjust_eq
#print axioms rotate_smooth
end PC3461.Bridge.Rim
end
