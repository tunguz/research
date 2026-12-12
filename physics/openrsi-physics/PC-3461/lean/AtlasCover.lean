import DiskMetric
import GlobalResult

/- Solid-torus charts, with the two real base coordinates restored.
Their images cover every quotient; the maps are local homeomorphisms
including at the exceptional circles. -/
open Set Filter Topology
open scoped Real ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

abbrev Box := ℝ × ℝ × Disk.Coord
def bundle (x : E) : Box := (v x,r x,(ξ x,θ x),η x)
def split (p : Box) : E := (p.1,p.2.1,p.2.2.1.1,p.2.2.1.2,p.2.2.2)
def regroup : E ≃ₜ Box where
  toFun := bundle
  invFun := split
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold bundle; fun_prop
  continuous_invFun := by unfold split; fun_prop
def sector (x : E) : Disk.Coord := (bundle x).2.2
def plane (x : E) : Disk.Base := (sector x).1
def vel (x : E) : Disk.Vel := x.2.2
def dom : Set E := {x | sector x ∈ Disk.domain}
def sphere (s ψ : ℝ) (x : E) := Disk.embed s ψ (sector x)

theorem sector_smooth : ContDiff ℝ ∞ sector := by unfold sector bundle; fun_prop
theorem plane_smooth : ContDiff ℝ ∞ plane := sector_smooth.fst
theorem vel_smooth : ContDiff ℝ ∞ vel := by unfold vel; fun_prop
theorem opened : IsOpen dom :=
  (Disk.chart 1 0).open_source.preimage sector_smooth.continuous

variable {m n : ℕ} [NeZero m] [NeZero n] {x : E} {a : Space}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {s ψ : ℝ}

def project (q : (ZMod m)ˣ) (s ψ : ℝ) (x : E) : Spacetime q :=
  (v x,r x,orbit q (sphere s ψ x))

theorem chart (q : (ZMod m)ˣ) (s ψ : ℝ) : IsLocalHomeomorphOn (project q s ψ) dom := by
  intro x hx
  obtain ⟨o,hz,e⟩ := (covering q).isLocalHomeomorph (sphere s ψ x)
  let R := (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let F := regroup.toOpenPartialHomeomorph.trans (R.prod (R.prod ((Disk.chart s ψ).trans o)))
  refine ⟨F,⟨trivial,trivial,trivial,hx,hz⟩,?_⟩
  funext y
  change (_,_,orbit q (sphere s ψ y)) = (_,_,o (sphere s ψ y))
  rw [e]
  rfl

theorem sphere_cont (s ψ : ℝ) (hx : x ∈ dom) : ContinuousAt (sphere s ψ) x :=
  ((Disk.chart s ψ).continuousAt hx).comp sector_smooth.continuous.continuousAt

theorem slit {z : ℂ} (h : z ≠ 0) : z * Disk.cis (-z.arg) ∈ Complex.slitPlane := by
  have e : z * Disk.cis (-z.arg) = (‖z‖:ℂ) := by
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    change (‖z‖:ℂ)*Disk.cis z.arg * Disk.cis (-z.arg) = _
    rw [mul_assoc,← Disk.cis_add,add_neg_cancel,Disk.cis_zero,mul_one]
  rw [e]
  exact Or.inl (by simpa using norm_pos_iff.mpr h)

theorem covered (z : S3) : ∃ s ψ : ℝ, s^2 = 1 ∧ z ∈ Disk.range s ψ := by
  by_cases h : z.val.2 = 0
  · have e : z.val.1 ≠ 0 := by
      intro u
      have e' := z.property
      simp [LensTorus.Sphere,u,h] at e'
    exact ⟨-1,z.val.1.arg,by norm_num,by
      simpa [Disk.range,Disk.swap,show (-1:ℝ)≠1 by norm_num] using slit e⟩
  exact ⟨1,z.val.2.arg,by norm_num,by simpa [Disk.range,Disk.swap] using slit h⟩

theorem surj (y : Spacetime q) : ∃ s ψ : ℝ, s^2 = 1 ∧ y ∈ project q s ψ '' dom := by
  obtain ⟨V,R,y⟩ := y
  obtain ⟨z,rfl⟩ := orbit_surj q y
  obtain ⟨s,ψ,sg,h⟩ := covered z
  obtain ⟨hp,eq⟩ := Disk.inverse h
  exact ⟨s,ψ,sg,split (V,R,Disk.unpack s ψ z.val),hp,
    congrArg (fun t => (V,R,orbit q t)) eq⟩

theorem interior (ha : Twisted a) (q : (ZMod m)ˣ) (hs : s^2 = 1) (ψ : ℝ) (hx : x ∈ dom) :
    project q s ψ x ∈ projection a q '' band ↔ 0 < Disk.t (plane x) := by
  rw [(ambient ha q).axes]
  change coord (Disk.embed s ψ (sector x)) ^ 2 ≠ 1 ↔ _
  have hp : Disk.t (plane x) < 2 := hx.1
  have h := Disk.maps hs (show Disk.t (plane x) ∈ Disk.segment from ⟨Disk.tt _,hp.le⟩)
  unfold plane at h
  rw [← Disk.point_embed hs _ 0 hx,coord_point h]
  constructor
  · intro e
    by_contra! le
    have z := le.antisymm (Disk.tt _)
    apply e
    simpa [Disk.pt,show Disk.t (sector x).1 = 0 from z] using hs
  · intro ht he
    have j := Disk.maps' hs (show Disk.t (plane x) ∈ Disk.inside from ⟨ht,hp⟩)
    exact (sq_eq_one_iff.mp he).elim j.2.ne j.1.ne'

#print axioms chart
#print axioms surj
#print axioms interior
end PC3461.Atlas
end
