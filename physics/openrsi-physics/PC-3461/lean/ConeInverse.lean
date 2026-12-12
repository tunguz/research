import ConeEuclidean

/- Pass from any common C² parametrization of two Euclidean cones to
a local linear map. Only the source immersion needs to be checked. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Cone
open Hopf

abbrev Tangent := ℝ × ℝ × ℝ
abbrev Domain := ℝ × Tangent

structure Coordinate (F : Domain → C) (x : Domain) : Prop where
  smooth : ContDiffAt ℝ 2 F x
  inj : Function.Injective (fderiv ℝ F x)

variable {F H : Domain → C} {x : Domain} {j : ℝ}

theorem Coordinate.inverse (c : Coordinate F x) :
    ∃ I : C → Domain, ContDiffAt ℝ 2 I (F x) ∧
      (∀ᶠ y in 𝓝 x,I (F y) = y) ∧ ∀ᶠ w in 𝓝 (F x), F (I w) = w := by
  have dim : Module.finrank ℝ Domain = Module.finrank ℝ C := by
    simp [Domain,Tangent,C,Module.finrank_prod,Complex.finrank_real_complex]
  let L := fderiv ℝ F x
  have onto : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) dim).mp c.inj
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr c.inj)
    (LinearMap.range_eq_top.mpr onto)
  have h : HasStrictFDerivAt F i.toContinuousLinearMap x :=
    c.smooth.hasStrictFDerivAt (by norm_num)
  let R := h.toOpenPartialHomeomorph F
  have src : x ∈ R.source := h.mem_toOpenPartialHomeomorph_source
  have ai : ContDiffAt ℝ 2 R.symm (F x) := by
    apply R.contDiffAt_symm (f₀' := i) (R.map_source src)
    · rw [R.left_inv src]
      exact h.hasFDerivAt
    · rw [R.left_inv src]
      exact c.smooth
  exact ⟨_,ai,h.eventually_left_inverse,h.eventually_right_inverse⟩

theorem Coordinate.open_nhds (c : Coordinate F x) {p : C → Prop}
    (a : ∀ᶠ y in 𝓝 x,p (F y)) : ∀ᶠ z in 𝓝 (F x),p z := by
  obtain ⟨i,s,l,r⟩ := c.inverse
  have ti : Tendsto i (𝓝 (F x)) (𝓝 x) := by
    simpa only [l.self_of_nhds] using s.continuousAt.tendsto
  filter_upwards [ti.eventually a,r] with z hz e
  rwa [e] at hz

/-- Pointwise Euclidean and signed contact identities on a parametrized
patch force a single linear map there, even with no target inverse given. -/
theorem Coordinate.compare (c : Coordinate F x) (d : ContDiffAt ℝ 2 H x)
    (sg : j^2 = 1) (eq : ∀ᶠ y in 𝓝 x,∀ v, normSq (fderiv ℝ H y v) = normSq (fderiv ℝ F y v) ∧
      contact (H y) (fderiv ℝ H y v) = j*contact (F y) (fderiv ℝ F y v)) :
    ∃ M, Unitary M j ∧ ∀ᶠ y in 𝓝 x,H y = M (F y) := by
  obtain ⟨i,s,l,r⟩ := c.inverse
  have e := l.self_of_nhds
  have ti : Tendsto i (𝓝 (F x)) (𝓝 x) := by
    simpa only [e] using s.continuousAt.tendsto
  have a : ContDiffAt ℝ 2 (H ∘ i) (F x) :=
    (show ContDiffAt ℝ 2 H (i (F x)) by rwa [e]).comp _ s
  have p : ∀ᶠ z in 𝓝 (F x), ∀ u,
      normSq (D (H ∘ i) z u) = normSq u ∧
        contact ((H ∘ i) z) (D (H ∘ i) z u) = j*contact z u := by
    filter_upwards [ti.eventually eq,ti.eventually (c.smooth.eventually (by simp)),
      ti.eventually (d.eventually (by simp)),s.eventually (by simp),r.eventually_nhds]
      with z he cf ch ci ez
    intro u
    have di := (ci.differentiableAt (by norm_num)).hasFDerivAt
    have df := ((cf.differentiableAt (by norm_num)).hasFDerivAt.comp z di).unique
      ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq ez)
    have dh := ((ch.differentiableAt (by norm_num)).hasFDerivAt.comp z di).fderiv
    have h := he (fderiv ℝ i z u)
    rw [show fderiv ℝ F (i z) (fderiv ℝ i z u) = u from DFunLike.congr_fun df u,
      ez.self_of_nhds] at h
    unfold D
    rw [dh]
    exact h
  obtain ⟨m,near⟩ := linearization sg a p
  refine ⟨_,m,?_⟩
  filter_upwards [c.smooth.continuousAt.eventually near,l] with y hy ey
  rwa [Function.comp_apply,ey] at hy

#print axioms Coordinate.inverse
#print axioms Coordinate.open_nhds
#print axioms Coordinate.compare
end PC3461.Cone
end
