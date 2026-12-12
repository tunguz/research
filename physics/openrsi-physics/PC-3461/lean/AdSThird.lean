import AdSTwist

/- Adjacent transpositions of the third derivative of a chart map.
For the last pair, differentiate the second derivative symmetry on
a neighborhood along a straight coordinate ray. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSThird
open AdSGeometry

def T (f : E → E) (x u p i : E) := fderiv ℝ (D₂ f) x u p i

private theorem eval₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → F →L[ℝ] F →L[ℝ] F} {U' : F →L[ℝ] F →L[ℝ] F}
    (h : HasDerivAt U U' 0) (a b : F) :
    HasDerivAt (fun t => U t a b) (U' a b) 0 := by
  have d : HasDerivAt (fun t => U t a) (U' a) 0 := by
    simpa only [map_zero,add_zero] using h.clm_apply (hasDerivAt_const (0:ℝ) a)
  simpa only [map_zero,add_zero] using d.clm_apply (hasDerivAt_const (0:ℝ) b)

private theorem symmetry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → F} {x : F} (h : ContDiffAt ℝ 3 f x) :
    (∀ u p i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u p i = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x p u i) ∧
    (∀ u p i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u p i = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u i p) := by
  have h₁ : ContDiffAt ℝ 2 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  constructor
  · intro u p i
    exact congrArg (fun L : F →L[ℝ] F => L i) (h₁.isSymmSndFDerivAt (by simp) u p)
  intro u p i
  let ρ : ℝ → F := fun t => x + t • u
  have dρ : HasDerivAt ρ u 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have eq : ρ 0 = x := by simp [ρ]
  have d := h₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 dρ eq.symm
  apply (eval₂ d p i).unique
  apply (eval₂ d i p).congr_of_eventuallyEq
  have c : Tendsto ρ (𝓝 0) (𝓝 x) := by
    simpa only [eq] using dρ.continuousAt.tendsto
  filter_upwards [c.eventually (h.eventually (by norm_num))] with t ht
  exact ht.isSymmSndFDerivAt (by norm_num) p i

theorem sym {f : E → E} {x : E} (h : ContDiffAt ℝ 3 f x) :
    (∀ u p i, T f x u p i = T f x p u i) ∧
    (∀ u p i, T f x u p i = T f x u i p) := symmetry h

#print axioms sym
end PC3461.AdSThird
end
