import NormalFrame

/- The exponential composed with the linear orthonormalization gives
a genuine smooth partial homeomorphism. The pulled-back metric obeys
the Gauss identity relative to the fixed Euclidean dot product. -/
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

structure Change (g : T → MetricForm) (U : Set T) (φ : Action.Chart T) : Prop where
  zero : 0 ∈ φ.source
  center : φ 0=0
  range : MapsTo φ φ.source U
  smooth : ∀ x ∈ φ.source, ContDiffAt ℝ ∞ φ x
  reverse : ∀ y ∈ φ.target, ContDiffAt ℝ ∞ φ.symm y
  gauss : ∀ x ∈ φ.source, ∀ v,
    g (φ x) (fderiv ℝ φ x x) (fderiv ℝ φ x v) = dot x v

variable {g : T → MetricForm} {U : Set T} {φ : Action.Chart T}

theorem LocalMetric.change (d : LocalMetric g U) : ∃ φ, Change g U φ := by
  obtain ⟨b,r,h⟩ := d.spray.solve
  obtain ⟨L,m⟩ := frame (d.sym _ d.zero) (d.positive _ d.zero)
  obtain ⟨j,e,j₀,_,_,k⟩ := smooth_inverse h.centered_exp h.derivative_exp
    ((isOpen_ball.eventually_mem (mem_ball_self h.pos)).mono (fun _ hx => h.smooth_exp hx))
  have z : j 0=0 := by rw [e,h.centered_exp]
  let S := interior {x : T | x ∈ ball 0 r ∧ ContDiffAt ℝ ∞ j.symm (j x)}
  have s₀ : 0 ∈ S := by
    have c := (j.continuousAt j₀).tendsto
    rw [z] at c
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds (0:T) h.pos,c.eventually k] with x hx hy using ⟨hx,hy.2⟩
  let u := j.restrOpen S isOpen_interior
  let φ := L.toHomeomorph.toOpenPartialHomeomorph.trans u
  have f : ⇑φ=exp b ∘ L := by
    change (⇑j ∘ L)=_
    rw [e]
  have inc {x : T} (hx : x ∈ φ.source) : L x ∈ ball 0 r ∧ ContDiffAt ℝ ∞ j.symm (j (L x)) :=
    interior_subset (s:={x : T | x ∈ ball 0 r ∧ ContDiffAt ℝ ∞ j.symm (j x)}) (show L x ∈ S from hx.2.2)
  refine ⟨φ,⟨trivial,show L 0 ∈ u.source by rw [map_zero]; exact ⟨j₀,s₀⟩⟩,
    by rw [f,Function.comp_apply,map_zero,h.centered_exp],?_,?_,?_,?_⟩
  · intro x hx
    rw [f]
    exact h.image (inc hx).1
  · intro x hx
    rw [f]
    exact (h.smooth_exp (inc hx).1).comp x L.toContinuousLinearMap.contDiff.contDiffAt
  · intro y hy
    have c := (inc (φ.map_target hy)).2
    change ContDiffAt ℝ ∞ j.symm (φ (φ.symm y)) at c
    rw [φ.right_inv hy] at c
    exact L.symm.toContinuousLinearMap.contDiff.contDiffAt.comp y c
  intro x hx v
  have i := (inc hx).1
  have b' := (h.smooth_exp i).differentiableAt (by simp)
  rw [f,fderiv_comp _ b' L.differentiableAt,Function.comp_apply,L.hasFDerivAt.fderiv]
  exact (h.gauss i (L v)).trans (m x v)

theorem Change.inverse_D (c : Change g U φ) {x : T} (hx : x ∈ φ.source) (v : T) :
    fderiv ℝ φ.symm (φ x) (fderiv ℝ φ x v)=v := by
  have e : φ.symm ∘ φ =ᶠ[𝓝 x] id := (φ.open_source.eventually_mem hx).mono
    (fun _ h => φ.left_inv h)
  have h := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ ((c.reverse _ (φ.map_source hx)).differentiableAt (by simp))
    ((c.smooth _ hx).differentiableAt (by simp)),fderiv_id] at h
  exact DFunLike.congr_fun h v

theorem Change.injective (c : Change g U φ) {x : T} (hx : x ∈ φ.source) :
    Function.Injective (fderiv ℝ φ x) :=
  Function.LeftInverse.injective (f:=fderiv ℝ φ x) (g:=fderiv ℝ φ.symm (φ x)) (c.inverse_D hx)

#print axioms LocalMetric.change
#print axioms Change.inverse_D
#print axioms Change.injective
end PC3461.Geodesic
end
