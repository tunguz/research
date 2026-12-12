import Comparison

/- Joint dependence on the interval length and initial values.
Center the nonlinear increment to give identity derivative on the product. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSImplicit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem solve {B : E → E} {a : E} (h : AnalyticAt ℝ B a) :
    ∃ F : ℝ × E → E, AnalyticAt ℝ F (0,a) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0,a), F (p.1,p.2 - p.1 • B p.2) = p.2 := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  let R := ContinuousLinearMap.snd ℝ ℝ E
  let p : ℝ × E := (0,a)
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  let T := fun q : ℝ × E => (q.1, q.2 - q.1 • (B q.2 - B a))
  have dl : AnalyticAt ℝ Prod.fst p := L.analyticAt _
  have dr : AnalyticAt ℝ Prod.snd p := R.analyticAt _
  have db : AnalyticAt ℝ (fun q : ℝ × E => B q.2 - B a) p :=
    (h.comp dr).sub analyticAt_const
  have at' : AnalyticAt ℝ T p := dl.prod (dr.sub (dl.fun_smul db))
  have fd : fderiv ℝ T p = I.toContinuousLinearMap := by
    have eq := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul db.differentiableAt.hasFDerivAt))
    refine eq.fderiv.trans ?_
    ext q <;> simp [p,I]
  have hd : HasStrictFDerivAt T I.toContinuousLinearMap p := fd ▸ at'.hasStrictFDerivAt
  let J : OpenPartialHomeomorph (ℝ × E) (ℝ × E) := hd.toOpenPartialHomeomorph _
  have jp : p ∈ J.source := hd.mem_toOpenPartialHomeomorph_source
  let C := fun q : ℝ × E => (q.1,q.2 + q.1 • B a)
  have ac : AnalyticAt ℝ C p := dl.prod (dr.add (dl.fun_smul analyticAt_const))
  have aj : AnalyticAt ℝ J.symm (C p) := by
    have e : C p = J p := by
      change C p = T p
      simp [C,T,p]
    rw [e]
    exact J.analyticAt_symm' (i := I) jp at' fd
  refine ⟨R ∘ J.symm ∘ C, (R.analyticAt _).comp (aj.comp ac), ?_⟩
  filter_upwards [J.open_source.mem_nhds jp] with q hq
  have eq : C (q.1,q.2 - q.1 • B q.2) = J q := by
    change C _ = T q
    simp [C,T,smul_sub,sub_sub_eq_add_sub]
    abel
  simp only [Function.comp_apply,eq,J.left_inv hq]
  rfl

#print axioms solve
end PC3461.AdSImplicit
end
