import RimDisk

/- Smooth inverse tubular coordinates at the two singular orbits. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Bridge.Rim
open LensTorus PC3461.Action PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] [ContinuousVAdd Torus H]
    {a : Data H} {p : H} {b : Action.Frame} {P Q : Rod}

theorem tube (u : Axis (a.action.chart p) b P Q) :
    ∃ g : T → T, g 0=0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ y in 𝓝 0, a.coord p y =
        flow (direction Q) (g y).1 +ᵥ a.coord p (disk b (g y).2) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (direction Q)
  let E := L.prodMap (disk b)
  let F := joint (a.coord p) ∘ E
  have e : F 0=0 := by
    rw [show F 0=joint (a.coord p) (E 0) from rfl,map_zero]
    change (a.coord p).symm (LensLattice.reduce 0 +ᵥ a.coord p 0) = _
    rw [map_zero,zero_vadd,(a.coord p).left_inv (a.action.chart p).at_zero]
  have m : ContDiffAt ℝ ∞ (joint (a.coord p)) (E 0) := by
    rw [map_zero]
    exact a.smooth_action p (a.action.chart p).at_zero
  have f : ContDiffAt ℝ ∞ F 0 := m.comp _ E.contDiff.contDiffAt
  let D := fderiv ℝ F 0
  have d : D = (fderiv ℝ (joint (a.coord p)) 0).comp E := by
    have j := (m.differentiableAt (by simp)).hasFDerivAt.comp 0 E.hasFDerivAt
    rw [map_zero] at j
    exact j.fderiv
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro w hw
    rw [d] at hw
    change fderiv ℝ (joint (a.action.chart p).chart) 0 (L w.1,disk b w.2) = 0 at hw
    rw [(a.action.chart p).dejoint] at hw
    obtain ⟨i,j⟩ := u.transverse_disk.kernel w.1 w.2 hw
    exact Prod.ext i j
  have surj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
  let J := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have df : HasFDerivAt F J.toContinuousLinearMap 0 := (f.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨g,g₀,c,i⟩ : ∃ g : T → T, g (F 0)=0 ∧ ContDiffAt ℝ ∞ g (F 0) ∧
      ∀ᶠ y in 𝓝 (F 0), F (g y)=y :=
    ⟨_,f.localInverse_apply_image df (by simp),f.to_localInverse df (by simp),
      (f.hasStrictFDerivAt' df (by simp)).eventually_right_inverse⟩
  rw [e] at g₀ c i
  refine ⟨g,g₀,c,?_⟩
  have j : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [g₀] using c.continuousAt.tendsto
  have cont : ContinuousAt (patch (a.action.chart p) L (disk b)) 0 := by
    have x : ContinuousAt (a.coord p) (disk b (0:ℂ)) := by
      rw [map_zero]; exact (a.coord p).continuousAt (a.action.chart p).at_zero
    exact (reduce_cont.comp (L.continuous.comp continuous_fst)).continuousAt.vadd
      (x.comp (f:=fun w : T => disk b w.2) (by fun_prop))
  have hit : patch (a.action.chart p) L (disk b) 0 ∈ (a.coord p).target := by
    simpa [patch,(a.action.chart p).center] using (a.action.chart p).here
  filter_upwards [i,j.eventually (cont.eventually ((a.coord p).open_target.eventually_mem hit))]
    with y hy iy
  exact (congrArg (a.coord p) hy.symm).trans ((a.coord p).right_inv iy)

#print axioms tube
end PC3461.Bridge.Rim
end
