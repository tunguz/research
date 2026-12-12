import Comparison

/- Analytic change of section coordinate with all parameters free. Along
the initial slice the tangent map fixes parameter directions pointwise. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSInverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem triangular (L : ℝ × E →L[ℝ] ℝ × E)
    (fixed : ∀ y : E, L (0,y) = (0,y)) (nz : (L (1,0)).1 ≠ 0) :
    Function.Bijective L := by
  have form (x : ℝ) (y : E) : L (x,y) =
      (x * (L (1,0)).1, x • (L (1,0)).2 + y) := by
    have e : (x,y) = x • ((1,0) : ℝ × E) + (0,y) := by simp
    rw [e, map_add, map_smul, fixed]
    exact Prod.ext (show x * (L (1,0)).1 + 0 = _ from add_zero _) rfl
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    rw [form x y, form x' y', Prod.mk.injEq] at h
    have hx := mul_right_cancel₀ nz h.1
    subst x'
    exact Prod.ext rfl (add_left_cancel h.2)
  · rintro ⟨x,y⟩
    let t := x / (L (1,0)).1
    refine ⟨(t,y - t • (L (1,0)).2),?_⟩
    rw [form, show t * (L (1,0)).1 = x from div_mul_cancel₀ x nz, add_sub_cancel]

theorem invert [CompleteSpace E] {a : E} {T : ℝ × E → ℝ × E}
    (ha : AnalyticAt ℝ T (0,a)) (hz : ∀ᶠ y in 𝓝 a, T (0,y) = (0,y))
    (dx : deriv (fun x => (T (x,a)).1) 0 ≠ 0) :
    ∃ I : ℝ × E → ℝ × E, AnalyticAt ℝ I (0,a) ∧ (∀ᶠ p in 𝓝 (0,a), I (T p) = p) ∧
      ∀ᶠ p in 𝓝 (0,a), T (I p) = p := by
  let L := fderiv ℝ T (0,a)
  have d : HasFDerivAt T L (0,a) := ha.hasStrictFDerivAt.hasFDerivAt
  have fixed (y : E) : L (0,y) = (0,y) := by
    let j := ContinuousLinearMap.inr ℝ ℝ E
    have e : L.comp j = j :=
      (d.comp a j.hasFDerivAt).unique (j.hasFDerivAt.congr_of_eventuallyEq hz)
    exact DFunLike.congr_fun e y
  have nz : (L (1,0)).1 ≠ 0 := by
    have d₀ : HasDerivAt (fun x : ℝ => (x,a)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ a)
    have e : HasDerivAt (fun x => (T (x,a)).1) (L (1,0)).1 0 :=
      d.fst.comp_hasDerivAt (l := fun p => (T p).1)
        (l' := (ContinuousLinearMap.fst ℝ ℝ E).comp L) 0 d₀
    rwa [← e.deriv]
  have bij := triangular L fixed nz
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  have di : HasStrictFDerivAt T i.toContinuousLinearMap (0,a) := ha.hasStrictFDerivAt
  let R := di.toOpenPartialHomeomorph T
  have src : (0,a) ∈ R.source := di.mem_toOpenPartialHomeomorph_source
  have ai : AnalyticAt ℝ R.symm (T (0,a)) :=
    R.analyticAt_symm' (i := i) src ha di.hasFDerivAt.fderiv
  have er : ∀ᶠ p in 𝓝 (T (0,a)), T (R.symm p) = p := di.eventually_right_inverse
  rw [hz.self_of_nhds] at ai er
  exact ⟨R.symm,ai,di.eventually_left_inverse,er⟩

#print axioms invert
end PC3461.AdSInverse
end
