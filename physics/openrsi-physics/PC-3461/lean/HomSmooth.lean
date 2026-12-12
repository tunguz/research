import HomLift

/- Recover ordinary chart regularity from the cone inverse. The lift
is initially only continuous at the point under consideration. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Cone
open Global Hopf AdSGeometry

variable {a b : Space} {x : E} {μ c d : ℝ} {N : Endo} {f : E → E}

theorem smooth3 (a : Space) (hx : x ∈ band) : ContDiffAt ℝ 3 (z a) x := by
  have h (p t : E → ℝ) (cp : ContDiffAt ℝ 3 p x) (ct : ContDiffAt ℝ 3 t x)
      (pos : 0 < p x) : ContDiffAt ℝ 3 (fun w => component (p w) (t w)) x := by
    change ContDiffAt ℝ 3 (fun w => Complex.ofRealCLM (Real.sqrt (p w)) *
      Complex.exp (Complex.ofRealCLM (t w)*Complex.I)) x
    fun_prop (disch := positivity)
  exact ((h d₁ (left a) (by unfold d₁; fun_prop) (by fun_prop) (depths hx).1).prodMk
    (h d₂ (fun w => -right a w) (by unfold d₂; fun_prop) (by fun_prop)
      (depths hx).2)).congr_of_eventuallyEq
    ((band_open.eventually_mem hx).mono (fun _ hz => phase_z a hz))

private theorem inverse3 {F : Domain → C} {p : Domain}
    (co : Coordinate F p) (sm : ContDiffAt ℝ 3 F p) :
    ∃ I : C → Domain, ContDiffAt ℝ 3 I (F p) ∧ ∀ᶠ y in 𝓝 p, I (F y) = y := by
  have dim : Module.finrank ℝ Domain = Module.finrank ℝ C := by
    simp [Domain,Tangent,C,Module.finrank_prod,Complex.finrank_real_complex]
  let L := fderiv ℝ F p
  have onto : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) dim).mp co.inj
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr co.inj)
    (LinearMap.range_eq_top.mpr onto)
  have h : HasStrictFDerivAt F i.toContinuousLinearMap p :=
    sm.hasStrictFDerivAt (by norm_num)
  let R := h.toOpenPartialHomeomorph F
  have src : p ∈ R.source := h.mem_toOpenPartialHomeomorph_source
  have ai : ContDiffAt ℝ 3 R.symm (F p) := by
    apply R.contDiffAt_symm (f₀' := i) (R.map_source src)
    · rw [R.left_inv src]
      exact h.hasFDerivAt
    · rw [R.left_inv src]
      exact sm
  exact ⟨_,ai,h.eventually_left_inverse⟩

theorem recover (hb : Twisted b) (mb : Homogeneous b.K μ b.G b.P b.Q) (hx : x ∈ band) :
    ∃ I : C → Tangent, ContDiffAt ℝ 3 I (z b x) ∧ ∀ᶠ y in 𝓝 x, I (z b y) = tail y := by
  let F := radial (spherical b x)
  let p := ((1:ℝ),tail x)
  have s : ContDiffAt ℝ 3 (spherical b x) (tail x) :=
    (smooth3 b (show leaf x (tail x) ∈ band from hx)).comp _ (by unfold leaf; fun_prop)
  have cs : ContDiffAt ℝ 3 (spherical b x ∘ Prod.snd) p := s.comp p contDiffAt_snd
  have sm : ContDiffAt ℝ 3 F p := contDiffAt_fst.smul cs
  obtain ⟨G,cg,eg⟩ := inverse3 (coordinate hb mb hx) sm
  have e (y : E) : F (1,tail y) = z b y := by
    rw [show F _ = (1:ℝ) • z b (leaf x (tail y)) from rfl,one_smul]
    exact z_eq _ rfl
  change ContDiffAt ℝ 3 G (F (1,tail x)) at cg
  rw [e] at cg
  refine ⟨Prod.snd ∘ G,contDiffAt_snd.comp _ cg,?_⟩
  have ct : ContinuousAt (fun y => ((1:ℝ),tail y)) x := by fun_prop
  filter_upwards [ct.eventually eg] with y hy
  change G (F (1,tail y)) = _ at hy
  rw [e] at hy
  change (G (z b y)).2 = tail y
  rw [hy]

theorem smooth_rep (hb : Twisted b) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (hx : x ∈ band) (cf : ContinuousAt f x) (hf : f x ∈ band)
    (rep : ∀ᶠ y in 𝓝 x, v (f y) = c*v y+d ∧
      AdSGeometry.r (f y) = AdSGeometry.r y/c ∧ z b (f y) = N (z a y)) :
    ContDiffAt ℝ 3 f x := by
  obtain ⟨I,ci,ei⟩ := recover hb mb hf
  rw [rep.self_of_nhds.2.2] at ci
  have cs : ContDiffAt ℝ 3 (I ∘ N ∘ z a) x :=
    ci.comp x (N.contDiff.contDiffAt.comp x (smooth3 a hx))
  have c₁ : ContDiffAt ℝ 3 (fun y => c*v y+d) x := by fun_prop
  have c₂ : ContDiffAt ℝ 3 (fun y => AdSGeometry.r y/c) x := by fun_prop
  apply (c₁.prodMk (c₂.prodMk cs)).congr_of_eventuallyEq
  filter_upwards [cf.eventually ei,rep] with y hy ey
  exact Prod.ext ey.1 (Prod.ext ey.2.1 (show tail (f y) = I (N (z a y)) by rw [← ey.2.2,hy]))

#print axioms recover
#print axioms smooth_rep
end PC3461.Cone
end
