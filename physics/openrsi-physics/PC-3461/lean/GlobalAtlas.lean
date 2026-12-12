import GlobalPolar

/- The explicit regular projection really gives local coordinates.
This also supplies local lifts of continuous maps at regular points,
independently of their differentiability and metric behavior. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry
variable {a b : Space} {n m : ℕ} [NeZero n] [NeZero m] {x : E}

def rodHomeo (ha : Twisted a) : E ≃ₜ E where
  toFun z := (v z,r z,X z,phase a z)
  invFun z := pack a z.1 z.2.1 z.2.2.1 z.2.2.2
  left_inv := pack_phase ha
  right_inv z := by simp only [pack_v,pack_r,pack_X,phase_pack ha]
  continuous_toFun := by
    change Continuous (fun z => (v z,r z,ξ z,phase a z))
    unfold phase
    fun_prop
  continuous_invFun := by
    unfold pack shift rods
    simp only [Lens.basis,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    fun_prop

theorem localChart (ha : Twisted a) (q : (ZMod n)ˣ) :
    IsLocalHomeomorphOn (projection a q) band := by
  intro x hx
  obtain ⟨e1,h1,eq1⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) (phase a x).1
  obtain ⟨e2,h2,eq2⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) (phase a x).2
  obtain ⟨e3,h3,eq3⟩ := (covering q).isLocalHomeomorph (point (X x) (phase a x))
  let D := (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let convert := D.prod (e1.prod e2)
  let polarQ := polar.trans e3
  let hor := D.prod (D.prod (convert.trans polarQ))
  let F := (rodHomeo ha).toOpenPartialHomeomorph.trans hor
  have eq (z : E) : convert (X z,phase a z) = (X z,LensLattice.reduce (phase a z)) := by
    change (X z,e1 _, e2 _) = _
    rw [← eq1,← eq2]
    rfl
  refine ⟨F,?_,?_⟩
  · refine ⟨trivial,trivial,trivial,⟨trivial,h1,h2⟩,?_⟩
    change convert (X x,phase a x) ∈ polarQ.source
    rw [eq]
    exact ⟨hx,h3⟩
  funext z
  change (v z,r z,orbit q (point (X z) (phase a z))) =
    (v z,r z,e3 (polar (convert (X z,phase a z))))
  rw [eq,← eq3]
  rfl

theorem lift {q : (ZMod n)ˣ} {w : (ZMod m)ˣ} (ha : Twisted a) (hb : Twisted b)
    (hx : x ∈ band) (φ : Spacetime q → Spacetime w)
    (cont : ContinuousAt φ (projection a q x))
    (reg : φ (projection a q x) ∈ projection b w '' band) :
    ∃ f : E → E, ContinuousAt f x ∧
      ∀ᶠ y in 𝓝 x, f y ∈ band ∧ projection b w (f y) = φ (projection a q y) := by
  obtain ⟨z,hz,e⟩ := reg
  obtain ⟨chart,hit,eq⟩ := localChart hb w z hz
  let g := φ ∘ projection a q
  have gx : g x = chart z := by rw [← eq]; exact e.symm
  have gt : g x ∈ chart.target := gx ▸ chart.map_source hit
  have cg : ContinuousAt g x := cont.comp ((localChart ha q).continuousAt hx)
  have cf : ContinuousAt (chart.symm ∘ g) x :=
    (chart.symm.continuousAt gt).comp cg
  have fz : (chart.symm ∘ g) x = z := by rw [Function.comp_apply,gx,chart.left_inv hit]
  refine ⟨_,cf,?_⟩
  filter_upwards [cg.eventually (chart.open_target.eventually_mem gt),
    cf.eventually (band_open.eventually_mem (fz.symm ▸ hz))] with y hy hfy
  exact ⟨hfy,by rw [eq]; exact chart.right_inv hy⟩

#print axioms rodHomeo
#print axioms localChart
#print axioms lift
end PC3461.Global
end
