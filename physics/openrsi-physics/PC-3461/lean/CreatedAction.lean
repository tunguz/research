import CreatedCharts

/- Smoothness of the joint effective torus action. A varying rotation
is lifted through the covering lattice in the parameter plane. A
single deck element then puts the lift in the chosen target chart. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace PC3461.Created
open LensTorus Global PC3461.Field Bridge.Rim
variable {n : ℕ} [NeZero n] {q : (ZMod n)ˣ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem Center.read {p : Horizon q} (j : Center p) {F : E → S3}
    (c : ContDiffAt ℝ ∞ (fun y => (F y).val) x) (hx : orbit q (F x) ∈ j.chart.target) :
    ContDiffAt ℝ ∞ (fun y => j.chart.symm (orbit q (F y))) x := by
  let f (y : E) := j.chart.symm (orbit q (F y))
  have h : f x ∈ j.chart.source := j.chart.map_target hx
  have cf : ContinuousAt F x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr c.continuousAt
  have u := (orbit_cont q).continuousAt.comp cf
  have g : ContinuousAt f x := (j.chart.symm.continuousAt hx).comp (f:=orbit q ∘ F) u
  have eq : orbit q (F x) = orbit q (j.above (f x)) := by
    rw [j.projects]
    exact (j.chart.right_inv hx).symm
  obtain ⟨θ,hθ,e⟩ := (orbit_eq q _ _).mp eq
  obtain ⟨o,ho,proj⟩ := (covering q).isLocalHomeomorph (j.above (f x))
  have o₁ : rotateS θ (F x) ∈ o.source := e.symm ▸ ho
  have z : ContinuousAt (fun y => rotateS θ (F y)) x := (continuous_const_vadd θ).continuousAt.comp cf
  have b : ContinuousAt (j.above ∘ f) x :=
    (show ContinuousAt j.above (f x) from Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (j.smooth_above h).continuousAt).comp g
  have rep : ∀ᶠ y in 𝓝 x, rotateS θ (F y)=j.above (f y) := by
    filter_upwards [z.eventually (o.open_source.eventually_mem o₁),
      b.eventually (o.open_source.eventually_mem ho),u.eventually
      (j.chart.open_target.eventually_mem hx)] with y hy ky iy
    apply o.injOn hy ky
    rw [←proj,Function.comp_apply,j.projects]
    exact ((orbit_eq q _ _).mpr ⟨θ,hθ,rfl⟩).symm.trans (j.chart.right_inv iy).symm
  have src : group (offset j.base (f x)) ∈ (Disk.chart j.s j.ψ).source := j.inside _ h
  have t : ContDiffAt ℝ ∞ (Disk.unpack j.s j.ψ) (rotate θ (F x).val) := by
    change ContDiffAt ℝ ∞ (Disk.unpack j.s j.ψ) (rotateS θ (F x)).val
    rw [e]
    exact Disk.smooth_unpack ((Disk.chart j.s j.ψ).map_source src)
  have r : ContDiff ℝ ∞ (rotate θ) := by unfold rotate; fun_prop
  apply ((reverse_smooth j.base).contDiffAt.comp x (group.symm.contDiff.contDiffAt.comp x
    (t.comp x (r.contDiffAt.comp x c)))).congr_of_eventuallyEq
  filter_upwards [rep,g.eventually (j.chart.open_source.eventually_mem h)] with y hy iy
  have k : Disk.unpack j.s j.ψ (rotate θ (F y).val) = group (offset j.base (f y)) := by
    change Disk.unpack j.s j.ψ (rotateS θ (F y)).val = _
    rw [hy]
    exact (Disk.chart j.s j.ψ).left_inv (j.inside _ iy)
  simp only [Function.comp_apply,k,ContinuousLinearEquiv.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

theorem spin {F : E → S3} {L : E → Action.Plane}
    (h : ContDiffAt ℝ ∞ (fun y => (F y).val) x) (g : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => (rotateS (LensLattice.reduce (L y)) (F y)).val) x := by
  have d (v : E → ℝ) (hv : ContDiffAt ℝ ∞ v x) :
      ContDiffAt ℝ ∞ (fun y => (AddCircle.toCircle (v y : UnitAddCircle) : ℂ)) x := by
    simp only [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp]
    change ContDiffAt ℝ ∞ (fun y => Complex.exp (Complex.ofRealCLM (2*Real.pi*v y)*Complex.I)) x
    fun_prop
  exact ((d _ g.fst).mul h.fst).prodMk ((d _ g.snd).mul h.snd)

theorem Center.moves {p r : Horizon q} (j : Center p) (k : Center r)
    (x : Action.Plane × Action.T) (hx : x.2 ∈ j.chart.source)
    (hy : LensLattice.reduce x.1 +ᵥ j.chart x.2 ∈ k.chart.target) :
    ContDiffAt ℝ ∞ (fun z : Action.Plane × Action.T =>
      transition j.chart k.chart (LensLattice.reduce z.1) z.2) x := by
  let L := adjust (Spherical.P q) Spherical.Q
  have e (z : Action.Plane × Action.T) :
      LensLattice.reduce z.1 +ᵥ j.chart z.2 =
        orbit q (rotateS (LensLattice.reduce (L z.1)) (j.above z.2)) := by
    have a : Spherical.wind q (LensLattice.reduce (L z.1))=LensLattice.reduce z.1 :=
      adjust_eq (by rw [Spherical.determinant]; exact_mod_cast NeZero.ne n) _
    rw [← Spherical.acts,a,j.projects]
  let F := fun z : Action.Plane × Action.T => rotateS (LensLattice.reduce (L z.1)) (j.above z.2)
  have eq : (fun z : Action.Plane × Action.T =>
      Field.transition j.chart k.chart (LensLattice.reduce z.1) z.2) =
      fun z => k.chart.symm (orbit q (F z)) := funext fun z =>
    congrArg k.chart.symm (e z)
  have c : ContDiffAt ℝ ∞ (fun z : Action.Plane × Action.T => (j.above z.2).val) x :=
    (j.smooth_above hx).comp x contDiffAt_snd
  have d : ContDiffAt ℝ ∞ (fun z : Action.Plane × Action.T => L z.1) x :=
    (smooth_adjust _ _).contDiffAt.comp x contDiffAt_fst
  have u : ContDiffAt ℝ ∞ (fun z => (F z).val) x :=
    spin (E:=Action.Plane × Action.T) (x:=x) (F:=fun z => j.above z.2) (L:=fun z => L z.1) c d
  have g : orbit q (F x) ∈ k.chart.target := (e x) ▸ hy
  rw [eq]
  exact k.read (F:=F) u g

#print axioms Center.moves
end PC3461.Created
end
