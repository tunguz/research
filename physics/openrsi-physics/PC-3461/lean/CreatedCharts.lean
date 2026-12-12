import CreatedBase

/- Recentering a solid-torus chart on the lens quotient. The affine
identification keeps the transverse Cartesian coordinates smooth
through the vanishing circle. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Created
open Global LensTorus

def lin : Action.T ≃L[ℝ] Pair.T := LinearEquiv.toContinuousLinearEquiv
  { toFun x := (x.1,x.2.re,x.2.im)
    invFun x := (x.1,⟨x.2.1,x.2.2⟩)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := by simp }

def group : Pair.T ≃L[ℝ] Disk.Coord := LinearEquiv.toContinuousLinearEquiv
  { toFun x := ((x.1,x.2.1),x.2.2)
    invFun x := (x.1.1,x.1.2,x.2)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def offset (z : Pair.T) := lin.toHomeomorph.trans (Homeomorph.addRight z)

theorem offset_zero (z : Pair.T) : offset z 0=z := by
  change lin 0 + z=z
  simp
theorem offset_D (z : Pair.T) (u : Action.T) :
    HasFDerivAt (offset z) lin.toContinuousLinearMap u := lin.hasFDerivAt.add_const z
theorem offset_smooth (z : Pair.T) : ContDiff ℝ ∞ (offset z) :=
  lin.contDiff.add contDiff_const
theorem reverse_smooth (z : Pair.T) : ContDiff ℝ ∞ (offset z).symm :=
  lin.symm.contDiff.comp (contDiff_id.sub contDiff_const)

variable {n : ℕ} [NeZero n] {q : (ZMod n)ˣ}

structure Center (p : Horizon q) where
  s : ℝ
  ψ : ℝ
  sign : s^2=1
  base : Pair.T
  chart : Action.Chart (Horizon q)
  zero : 0 ∈ chart.source
  point : chart 0=p
  inside : ∀ x ∈ chart.source, offset base x ∈ Pair.solid
  rep : ∀ x, chart x=Pair.project q s ψ (offset base x)

theorem exists_center (p : Horizon q) : Nonempty (Center p) := by
  obtain ⟨s,ψ,hs,z,hz,e⟩ := Pair.surj p
  obtain ⟨o,ho,eq⟩ := (covering q).isLocalHomeomorph (Disk.embed s ψ (group z))
  let m := (offset z).trans group.toHomeomorph
  let c := m.toOpenPartialHomeomorph.trans ((Disk.chart s ψ).trans o)
  have rep (x : Action.T) : c x=Pair.project q s ψ (offset z x) := by
    change o (Disk.embed s ψ (group (offset z x)))=orbit q (Disk.embed s ψ (group (offset z x)))
    rw [eq]
  have h : m 0=group z := congrArg group (offset_zero z)
  refine ⟨s,ψ,hs,z,c,⟨trivial,?_⟩,by rw [rep,offset_zero,e],fun _ hx => hx.2.1,rep⟩
  change m 0 ∈ ((Disk.chart s ψ).trans o).source
  rw [h]
  exact ⟨hz,ho⟩

def center (p : Horizon q) := Classical.choice (exists_center p)

namespace Center
variable {p : Horizon q} (j : Center p) {x : Action.T}
def above (x : Action.T) := Disk.embed j.s j.ψ (group (offset j.base x))

theorem projects (x : Action.T) : orbit q (j.above x)=j.chart x := (j.rep x).symm

theorem smooth_above (hx : x ∈ j.chart.source) :
    ContDiffAt ℝ ∞ (fun y => (j.above y).val) x := by
  have c : ContDiff ℝ ∞ (fun y => group (offset j.base y)) :=
    group.contDiff.comp (offset_smooth j.base)
  have hx' : group (offset j.base x) ∈ Disk.domain := j.inside x hx
  apply ((Disk.smooth_build j.s j.ψ hx'.1).comp x c.contDiffAt).congr_of_eventuallyEq
  filter_upwards [j.chart.open_source.eventually_mem hx] with y hy
  exact Disk.embed_val j.s j.ψ (j.inside y hy).1.le

end Center

#print axioms exists_center
#print axioms Center.smooth_above
end PC3461.Created
end
