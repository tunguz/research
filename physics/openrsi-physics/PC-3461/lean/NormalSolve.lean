import NormalSpray

/- Local smooth solvability of the geodesic equation for all
sufficiently small initial tangents. Local uniqueness on a product
ball identifies every time rescaling with the solution for the
rescaled initial tangent. -/
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

theorem smooth_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (z : F 0=0) (d : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0)
    (h : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x) :
    ∃ j : OpenPartialHomeomorph E E, ⇑j=F ∧ 0 ∈ j.source ∧ j.symm 0=0 ∧
      HasFDerivAt j.symm (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ᶠ y in 𝓝 0, y ∈ j.target ∧ ContDiffAt ℝ ∞ j.symm y := by
  let i := ContinuousLinearEquiv.refl ℝ E
  have m : HasStrictFDerivAt F i.toContinuousLinearMap 0 :=
    h.self_of_nhds.hasStrictFDerivAt' d (by simp)
  let j := m.toOpenPartialHomeomorph F
  have e : ⇑j=F := rfl
  have o : 0 ∈ j.source := m.mem_toOpenPartialHomeomorph_source
  have y : j 0=0 := z
  have u : 0 ∈ j.target := y ▸ j.map_source o
  have t : j.symm 0=0 := (congrArg j.symm y.symm).trans (j.left_inv o)
  refine ⟨j,e,o,t,j.hasFDerivAt_symm (f':=i) u (by rw [t]; exact d),?_⟩
  have c := (j.symm.continuousAt u).tendsto
  rw [t] at c
  have k : (fderiv ℝ F 0).IsInvertible := ⟨i,d.fderiv.symm⟩
  have l := (h.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem k)
  filter_upwards [j.open_target.eventually_mem u,c.eventually h,c.eventually l] with x hx cx bx
  obtain ⟨b,eq⟩ := bx
  exact ⟨hx,j.contDiffAt_symm (f₀':=b) hx (by
    rw [e,eq]
    exact (cx.differentiableAt (by simp)).hasFDerivAt) cx⟩

def start := ContinuousLinearMap.inl ℝ T (Path T)

theorem scaled_mem {v : T} {r : ℝ} (h : v ∈ ball 0 r) (s : Clock) :
    (s:ℝ) • v ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2)
    (by simpa [mem_ball] using h)

namespace Spray
variable (a : Spray)

structure Family (b : T → Stage) (r : ℝ) : Prop where
  pos : 0<r
  centered : b 0=0
  D : HasFDerivAt b start 0
  smooth : ∀ v ∈ ball 0 r, ContDiffAt ℝ ∞ b v
  ok : ∀ v ∈ ball 0 r, a.ok (b v)
  solved : ∀ v ∈ ball 0 r, a.equation (b v) = (v,0)
  scale : ∀ v ∈ ball 0 r, ∀ s : Clock, b ((s:ℝ) • v)=Geodesic.scale s (b v)

theorem equation_scale {x : Stage} (h : a.ok x) {v : T}
    (e : a.equation x=(v,0)) (s : Clock) (k : a.ok (scale s x)) :
    a.equation (scale s x) = ((s:ℝ) • v,0) := by
  obtain ⟨i,b⟩ := (a.equation_iff _ _).mp e
  apply (a.equation_iff _ _).mpr
  refine ⟨congrArg ((s:ℝ) • ·) i,?_⟩
  apply ContinuousMap.ext
  intro t
  change (s:ℝ)^2 • x.2 (s*t) = _
  rw [b,a.value h,a.value k,position_scale,speed_scale,a.quadratic]

theorem solve : ∃ (b : T → Stage) (r : ℝ), a.Family b r := by
  have h : ∀ᶠ x in 𝓝 (0:Stage), ContDiffAt ℝ ∞ a.equation x := by
    filter_upwards [a.near] with x hx
    have m : ContDiffAt ℝ ∞ a.reaction x :=
      (post_smoothAt a.dom_open a.regular hx).comp x state.contDiff.contDiffAt
    exact contDiffAt_id.sub (contDiffAt_const.prodMk m)
  obtain ⟨j,e,o,z,d,near⟩ := smooth_inverse a.zero_eq a.equation_D h
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp ((j.open_source.eventually_mem o).and a.near)
  let b := j.symm ∘ start
  have k : HasFDerivAt b start 0 := by
    have w : HasFDerivAt j.symm (ContinuousLinearMap.id ℝ Stage) (start 0) := by rw [map_zero]; exact d
    exact w.comp 0 start.hasFDerivAt
  have bz : b 0=0 := by simp [b,z]
  have w := k.continuousAt.tendsto
  rw [bz] at w
  have y := start.continuous.continuousAt (x:=0) |>.tendsto
  rw [map_zero] at y
  obtain ⟨r,hr,sub'⟩ := Metric.mem_nhds_iff.mp
    ((w.eventually (ball_mem_nhds (0:Stage) hd)).and (y.eventually near))
  have mem (v : T) (hv : v ∈ ball 0 r) : b v ∈ ball 0 δ := (sub' hv).1
  have eq (v : T) (hv : v ∈ ball 0 r) : a.equation (b v) = (v,0) := by
    rw [← e]
    exact j.right_inv (sub' hv).2.1
  refine ⟨b,r,hr,bz,k,fun v hv => (sub' hv).2.2.comp v start.contDiff.contDiffAt,
    fun v hv => (sub (mem v hv)).2,eq,?_⟩
  intro v hv s
  have sm : scale s (b v) ∈ ball 0 δ := by
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (scale_le s _) (by simpa [mem_ball] using mem v hv)
  apply j.injOn (sub (mem _ (scaled_mem hv s))).1 (sub sm).1
  rw [e,eq _ (scaled_mem hv s),a.equation_scale (sub (mem v hv)).2 (eq v hv) s (sub sm).2]

#print axioms smooth_inverse
#print axioms equation_scale
#print axioms solve
end Spray
end PC3461.Geodesic
end
