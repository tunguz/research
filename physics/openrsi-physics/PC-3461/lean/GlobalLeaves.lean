import GlobalLinear

/- Continuation from regular patches to complete regular leaves.
No global choice of angular lifts is needed. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {a b : Space} {s : Set E} {f : E → E} {x y : E} {j u : ℝ}
    {Y Z : Type*} {π : E → Y} {ρ : E → Z} {φ : Y → Z} {Δ : AddSubgroup Plane}

theorem Angular.near (h : Angular a b s f j u) (ha : Twisted a)
    (vary : Varying a) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, y-x ∈ V → f y = f x + push a b j u (y-x) := by
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp h.iso.dom _ hx
  filter_upwards [Metric.ball_mem_nhds x he] with y hy
  intro hv
  let C := push a b j u
  let g := fun t => f (ray x (y-x) t) - C (ray x (y-x) t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt g 0 (Icc 0 1) t := by
    have hit : ray x (y-x) t ∈ s := by
      apply sub
      rw [show ray x (y-x) t = (1-t) • x + t • y by unfold ray; module]
      exact (convex_ball x ε) (Metric.mem_ball_self he) hy
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have dr : HasDerivAt (ray x (y-x)) (y-x) t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact ((((h.iso.df hit).hasFDerivAt.comp_hasDerivAt t dr).fun_sub
      (C.hasFDerivAt.comp_hasDerivAt t dr)).congr_deriv
      (sub_eq_zero.mpr (h.vertical ha vary hit hv))).hasDerivWithinAt
  have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => le_of_eq (norm_zero)) (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)
  have hit : ray x (y-x) 1 = y := by simp [ray]
  have eq : f x - C x = f y - C y := by simpa [g,hit,sub_eq_zero] using e
  change f y = f x + C (y-x)
  rw [map_sub]
  linear_combination (norm := module) -eq

def Uniform (a b : Space) (π : E → Y) (ρ : E → Z) (φ : Y → Z) (j u : ℝ) : Prop :=
  ∀ x ∈ band, ∃ s f, x ∈ s ∧ Angular a b s f j u ∧ ∀ z ∈ s, ρ (f z) = φ (π z)

theorem Lifts.uniform (q : Projects Δ ρ) (ha : Twisted a) (hb : Twisted b)
    (vary : Varying a) (lifts : Lifts a b π ρ φ) :
    ∃ j u, Uniform a b π ρ φ j u := by
  choose s f mem iso rep using fun x : band => lifts x x.property
  choose j u act using fun w => (iso w).angular ha hb vary
  let d : band → ℝ × ℝ := fun w => (j w,u w)
  have con : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    filter_upwards [(continuous_subtype_val.continuousAt (x := w)).eventually
      ((iso w).dom.eventually_mem (mem w))] with z hz
    exact (act z).overlap q (act w) (rep z) (rep w) (mem z) hz
  let := isPreconnected_iff_preconnectedSpace.mp band_connected.isPreconnected
  let o : band := ⟨0,origin⟩
  refine ⟨j o,u o,fun x hx => ?_⟩
  let w : band := ⟨x,hx⟩
  refine ⟨s w,f w,mem w,?_,rep w⟩
  have eq : (j w,u w) = (j o,u o) := con.apply_eq_of_preconnectedSpace w o
  rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2]
  exact act w

def slice (x : E) := {y ∈ band | y-x ∈ V}

theorem slice_conn (x : E) : IsPreconnected (slice x) := by
  have cv : Convex ℝ band := (convex_Ioo (-1:ℝ) 1).linear_preimage ξ.toLinearMap
  apply Convex.isPreconnected
  intro y hy z hz c d hc hd hcd
  refine ⟨cv hy.1 hz.1 hc hd hcd,?_⟩
  have sub := V.add_mem (V.smul_mem c hy.2) (V.smul_mem d hz.2)
  rwa [show c • y + d • z - x = c • (y-x) + d • (z-x) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hcd,one_smul]]

theorem Projects.move (q : Projects Δ ρ) (hx : x ∈ band) (hy : y ∈ band)
    {w : E} (hx' : x+w ∈ band) (hy' : y+w ∈ band) :
    ρ (x+w) = ρ (y+w) ↔ ρ x = ρ y := by
  rw [q _ _ hx' hy',q _ _ hx hy]
  simp only [shift,add_right_comm x w,add_left_inj]

theorem Uniform.coords (h : Uniform a b π ρ φ j u) (vary : Varying a)
    (hx : x ∈ band) :
    ∃ y ∈ band, X y = u*X x ∧ ρ y = φ (π x) ∧ j^2 = 1 ∧ u^2 = 1 := by
  obtain ⟨s,f,hx',ang,rep⟩ := h x hx
  exact ⟨f x,ang.iso.right _ hx',(ang.agree.2.2 vary _ hx').1,
    rep _ hx',ang.base,ang.agree.1⟩

/-- The formula on a complete regular leaf is affine in the volume
and both angular coordinates. The base point y may be any lift. -/
theorem Uniform.formula (q : Projects Δ ρ) (ha : Twisted a) (vary : Varying a)
    (h : Uniform a b π ρ φ j u) (hx : x ∈ band) (hy : y ∈ band) (rep : ρ y = φ (π x)) :
    ∀ z ∈ slice x, φ (π z) = ρ (y + push a b j u (z-x)) := by
  obtain ⟨v',hv',ey,ev,_,sg⟩ := h.coords vary hx
  obtain ⟨w,_,rfl⟩ := (q v' y hv' hy).mp (ev.trans rep.symm)
  let C := push a b j u
  let g := fun z => shift v' w + C (z-x)
  have reg (z) (hz : z ∈ slice x) : g z ∈ band := by
    have e : X (g z) = u*X z := by
      change ξ (shift v' w + push a b j u (z-x)) = u*ξ z
      rw [map_add,shift_x,push_x,map_sub,show ξ v' = u*ξ x from ey]
      ring
    change X (g z) ∈ J
    rw [e]
    exact sign_maps sg hz.1
  let Good : slice x → Prop := fun z => φ (π z) = ρ (g z)
  have con : IsLocallyConstant Good := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨s,f,hs,ang,localRep⟩ := h z z.property.1
    have inc := (continuous_subtype_val.continuousAt (x := z))
    filter_upwards [inc.eventually (ang.iso.dom.eventually_mem hs),
      inc.eventually (ang.near ha vary hs)] with t ht near
    have tv : t.val-z.val ∈ V := by
      simpa using V.sub_mem t.property.2 z.property.2
    have ef : f t = f z + C (t.val-z.val) := near tv
    have eg : g t = g z + C (t.val-z.val) := by unfold g; rw [add_assoc,← map_add]; congr 2; module
    apply propext
    change φ (π t) = ρ (g t) ↔ φ (π z) = ρ (g z)
    rw [← localRep _ ht,← localRep _ hs,ef,eg]
    exact q.move (ang.iso.right z hs) (reg _ z.property)
      (ef ▸ (show f t ∈ band from ang.iso.right t ht)) (eg ▸ reg t t.property)
  let := isPreconnected_iff_preconnectedSpace.mp (slice_conn x)
  intro z hz
  let o : slice x := ⟨x,hx,by simp⟩
  change Good ⟨z,hz⟩
  rw [con.apply_eq_of_preconnectedSpace _ o]
  simpa [Good,g,o] using rep.symm

#print axioms Angular.near
#print axioms Lifts.uniform
#print axioms Uniform.formula
end PC3461.Global
end
