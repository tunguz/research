import ThroatLocal

/- In the varying case the orbit coordinate detects the singular
points by continuity. The differential then determines a single
signed linear map on the complete regular part of the chosen leaf. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {x : E} {X Y j u : ℝ} {φ : Map q w}

theorem regular (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (loc : Local a b φ) {y : Spacetime q} (hy : y ∈ φ.source)
    (reg : y ∈ projection a q '' band) : φ y ∈ projection b w '' band := by
  rw [(ambient hb w).axes]
  suffices h : radius w (φ y) = radius q y by
    rw [h]
    exact ((ambient ha q).axes _).mp reg
  by_contra hn
  have ne : ∀ᶠ z in 𝓝 y, radius w (φ z) ≠ radius q z :=
    (((radius_cont w).continuousAt.comp (φ.continuousAt hy)).prodMk_nhds
      (radius_cont q).continuousAt).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
        (show (radius w (φ y),radius q y) ∈ {p : ℝ × ℝ | p.1 ≠ p.2} from hn))
  have h := φ.image_mem_nhds hy (inter_mem (inter_mem (φ.open_source.mem_nhds hy)
    ((ambient ha q).isOpen.mem_nhds reg)) ne)
  obtain ⟨_,⟨_,⟨⟨src,⟨x,hx,rfl⟩⟩,e⟩,rfl⟩,ht⟩ :=
    mem_closure_iff_nhds.mp ((ambient hb w).dense (φ y)) _ h
  obtain ⟨s,f,hs,iso,rep⟩ := loc x hx src ht
  obtain ⟨_,u,sg,_,act⟩ := Global.rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  apply e
  rw [← rep x hs,(ambient hb w).radius _ (iso.right x hs),(ambient ha q).radius _ hx,
    (act vary x hs).1,mul_pow,sg,one_mul]

theorem inside (src : Complete φ (v x) (r x)) {z : E} (hz : z ∈ slice x) :
    projection a q z ∈ φ.source := by
  have e := memV.mp hz.2
  rw [map_sub,sub_eq_zero,map_sub,sub_eq_zero] at e
  rw [projection,e.1,e.2]
  exact src _

def OnSlice (a b : Space) (φ : Map q w) (x : E) (j u : ℝ) :=
  ∀ z ∈ slice x, ∃ s f, z ∈ s ∧ Angular a b s f j u ∧
    ∀ y ∈ s, projection b w (f y) = φ (projection a q y)

theorem uniform (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (loc : Local a b φ) (src : Complete φ (v x) (r x)) (hx : x ∈ band) :
    ∃ j u, OnSlice a b φ x j u := by
  have lift (z : slice x) := loc z z.property.1 (inside src z.property)
    (regular ha hb vary loc (inside src z.property) ⟨_,z.property.1,rfl⟩)
  choose s f mem iso rep using lift
  choose j u act using fun z => (iso z).angular ha hb vary
  let d : slice x → ℝ × ℝ := fun w => (j w,u w)
  have con : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    filter_upwards [(continuous_subtype_val.continuousAt (x := p)).eventually
      ((iso p).dom.eventually_mem (mem p))] with z hz
    exact (act z).overlap (projects hb w) (act p) (rep z) (rep p) (mem z) hz
  have : PreconnectedSpace (slice x) := isPreconnected_iff_preconnectedSpace.mp (slice_conn x)
  let o : slice x := ⟨x,hx,by simp⟩
  refine ⟨j o,u o,fun y hy => ?_⟩
  let z : slice x := ⟨y,hy⟩
  refine ⟨s z,f z,mem z,?_,rep z⟩
  have eq : (j z,u z) = (j o,u o) := con.apply_eq_of_preconnectedSpace z o
  rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2]
  exact act z

theorem formula (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (loc : Local a b φ) (src : Complete φ (v x) (r x)) (hx : x ∈ band) :
    ∃ (j u : ℝ) (y : E), y ∈ band ∧ j^2=1 ∧ u^2=1 ∧ a.K=b.K ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧
      AdSGeometry.X y = u*AdSGeometry.X x ∧
      ∀ z ∈ slice x, φ (projection a q z) = projection b w (y + push a b j u (z-x)) := by
  obtain ⟨j,u,h⟩ := uniform ha hb vary loc src hx
  obtain ⟨s,f,hs,a₀,rep⟩ := h x ⟨hx,by simp⟩
  let y := f x
  have ey : AdSGeometry.X y = u*AdSGeometry.X x := (a₀.agree.2.2 vary _ hs).1
  have kk := (Global.rigid a₀.iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law).1
  refine ⟨j,u,y,a₀.iso.right _ hs,a₀.base,a₀.agree.1,kk,a₀.agree.2.1,ey,?_⟩
  let C := push a b j u
  let g := fun z => y + C (z-x)
  have reg (z) (hz : z ∈ slice x) : g z ∈ band := (move_slice a b j a₀.agree.1 ey hz).1
  let Good : slice x → Prop := fun z => φ (projection a q z) = projection b w (g z)
  have con : IsLocallyConstant Good := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨s',f',hs',ang,localRep⟩ := h z z.property
    have inc := continuous_subtype_val.continuousAt (x := z)
    filter_upwards [inc.eventually (ang.iso.dom.eventually_mem hs'),
      inc.eventually (ang.near ha vary hs')] with t ht near
    have tv : t.val-z.val ∈ V := by simpa using V.sub_mem t.property.2 z.property.2
    have ef : f' t = f' z + C (t.val-z.val) := near tv
    have eg : g t = g z + C (t.val-z.val) := by unfold g; rw [add_assoc,← map_add]; congr 2; module
    apply propext
    change φ (projection a q t) = projection b w (g t) ↔
      φ (projection a q z) = projection b w (g z)
    rw [← localRep _ ht,← localRep _ hs',ef,eg]
    exact (projects hb w).move (ang.iso.right z hs') (reg _ z.property)
      (ef ▸ (show f' t ∈ band from ang.iso.right t ht)) (eg ▸ reg t t.property)
  have : PreconnectedSpace (slice x) := isPreconnected_iff_preconnectedSpace.mp (slice_conn x)
  intro z hz
  let o : slice x := ⟨x,hx,by simp⟩
  change Good ⟨z,hz⟩
  rw [con.apply_eq_of_preconnectedSpace _ o]
  simpa [Good,g,o,y] using (rep _ hs).symm

#print axioms regular
#print axioms uniform
#print axioms formula
end PC3461.Throat
end
