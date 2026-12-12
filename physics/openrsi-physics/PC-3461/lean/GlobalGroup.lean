import GlobalResult

/- Identity and symmetry of the isometry condition. Any continuous
representative of the inverse becomes an ordinary local C³ inverse
after a constant change of target deck representative. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n]
  {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {φ : Spacetime q ≃ₜ Spacetime w}

theorem identity (fa : Full a) (ha : Twisted a) (q : (ZMod n)ˣ) :
    Overlap a a (projection a q) (projection a q) (Homeomorph.refl _) := by
  have same : Same 1 a.G a.P a.Q a.G a.P a.Q := by intro x _; simp
  intro x hx _
  refine ⟨band,push a a 1 1,hx,canonical fa fa ha ha rfl (by norm_num) same,?_⟩
  intro y _
  have e : push a a 1 1 y = y := by apply coords <;> simp [gauge]
  rw [e]
  rfl

private theorem smooth_inverse {x : E} {f g : E → E} {t : Plane} {s : Set E}
    (cf : ContinuousAt f x) (h : PatchIso a b s g) (hit : f x ∈ s)
    (eq : (g ∘ f) =ᶠ[𝓝 x] fun y => shift y t) :
    ContDiffAt ℝ 3 f x ∧ ∀ u, D g (f x) (D f x u) = u := by
  let L := D g (f x)
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr (h.bij _ hit).1)
    (LinearMap.range_eq_top.mpr (h.bij _ hit).2)
  have hd : HasStrictFDerivAt g i.toContinuousLinearMap (f x) :=
    (h.d3 _ hit).hasStrictFDerivAt (by norm_num)
  let R := hd.toOpenPartialHomeomorph g
  have src : f x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have ai : ContDiffAt ℝ 3 R.symm (g (f x)) := by
    apply R.contDiffAt_symm (f₀' := i) (R.map_source src)
    · rw [R.left_inv src]
      exact hd.hasFDerivAt
    · rw [R.left_inv src]
      exact h.d3 _ hit
  have e : g (f x) = shift x t := eq.self_of_nhds
  rw [e] at ai
  have cs : ContDiffAt ℝ 3 (fun y => shift y t) x := contDiffAt_id.add contDiffAt_const
  have sm : ContDiffAt ℝ 3 f x := by
    apply (ai.comp x cs).congr_of_eventuallyEq
    filter_upwards [eq,cf.eventually (R.open_source.eventually_mem src)] with y hy hy'
    rw [Function.comp_apply,← hy]
    exact (R.left_inv hy').symm
  refine ⟨sm,?_⟩
  intro u
  have df := (sm.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (h.df hit).hasFDerivAt.comp x df
  have dt := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (turn t)
  exact DFunLike.congr_fun (dg.unique (dt.congr_of_eventuallyEq eq)) u

theorem Overlap.symm (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    Overlap b a (projection b w) (projection a q) φ.symm := by
  apply Preserves.overlap fb fa hb ha
  intro x hx f cf hf rep
  have ex : φ (projection a q (f x)) = projection b w x := by
    rw [rep.self_of_nhds,Homeomorph.apply_symm_apply]
  obtain ⟨s,g,hs,h,eg⟩ := eq _ hf ⟨_,hx,ex.symm⟩
  have same : ∀ᶠ y in 𝓝 x, projection b w ((g ∘ f) y) = projection b w (id y) := by
    filter_upwards [rep,cf.eventually (h.dom.eventually_mem hs)] with y hy hfy
    rw [Function.comp_apply,eg _ hfy,hy,Homeomorph.apply_symm_apply,id]
  obtain ⟨t,_,e⟩ := transition hb ((h.df hs).continuousAt.comp cf) continuousAt_id
    (h.right _ hs) hx same
  obtain ⟨sm,df⟩ := smooth_inverse cf h hs e
  refine ⟨sm,?_⟩
  intro u z
  have et : g (f x) = shift x t := e.self_of_nhds
  rw [h.met _ hs,df,df,et,translation fb hx]

#print axioms identity
#print axioms Overlap.symm
end PC3461.Global
end
