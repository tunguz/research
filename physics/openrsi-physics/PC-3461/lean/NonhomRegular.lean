import NonhomLinear

/- Compare the given isometry to its affine representative over the
whole band. The representatives on overlapping patches may differ
by deck translations, which cancel from the comparison. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Nonhom
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space} {u c : ℝ} {t x : E}

def translate (a b : Space) (c u : ℝ) (t x : E) := linear a b c u x + t

theorem mem (sg : u^2 = 1) (ht : ξ t = 0) (hx : x ∈ band) :
    translate a b c u t x ∈ band := by
  change ξ (linear a b c u x + t) ∈ J
  rw [map_add,linear_X,ht,add_zero]
  exact sign_maps sg hx

def Represents (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (φ : Spacetime q ≃ₜ Spacetime w) (c u : ℝ) (t : E) : Prop :=
  ∀ x ∈ band, φ (projection a q x) = projection b w (translate a b c u t x)

theorem regular (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (h : Overlap a b (projection a q) (projection b w) φ) :
    a.K = b.K ∧ ∃ (c u : ℝ) (t : E), c ≠ 0 ∧ u^2 = 1 ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧ r t = 0 ∧ ξ t = 0 ∧ Represents a b q w φ c u t := by
  obtain ⟨c,d,nz,base,df⟩ := Base.rigid ha hb h
  have lifts := (h.regular (ambient ha q) (ambient hb w) ha vary).2
  obtain ⟨j,u,uniform⟩ := lifts.uniform (projects hb w) ha hb vary
  obtain ⟨s,f,ho,ang,rep⟩ := uniform 0 origin
  have ej := sign ang nz ho (df s f ang.iso rep 0 ho)
  subst j
  have kk := (Global.rigid ang.iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law).1
  have rt : r (f 0) = 0 := by
    have e := (base (projection a q 0)).2
    rw [← rep _ ho] at e
    change r (f 0) = r 0 / c at e
    rwa [map_zero,zero_div] at e
  have xt : ξ (f 0) = 0 := by
    have e := (ang.agree.2.2 vary 0 ho).1
    change ξ (f 0) = u * ξ 0 at e
    rwa [map_zero,mul_zero] at e
  refine ⟨kk,c,u,f 0,nz,ang.agree.1,ang.agree.2.1,rt,xt,?_⟩
  let g := translate a b c u (f 0)
  have reg (y) (hy : y ∈ band) : g y ∈ band := mem ang.agree.1 xt hy
  let Good : band → Prop := fun y => φ (projection a q y) = projection b w (g y)
  have lc : IsLocallyConstant Good := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨U,F,hy,act,repr⟩ := uniform y y.property
    have inc := continuous_subtype_val.continuousAt (x := y)
    filter_upwards [inc.eventually (act.iso.dom.eventually_mem hy)] with z hz
    have ef := patch ha vary act (df U F act.iso repr) hy hz
    have eg : g z = g y + linear a b c u (z.val-y.val) := by
      unfold g translate
      rw [map_sub]
      module
    apply propext
    change φ (projection a q z) = projection b w (g z) ↔ φ (projection a q y) = projection b w (g y)
    rw [← repr _ hz,← repr _ hy,ef,eg]
    exact (projects hb w).move (act.iso.right y hy) (reg y y.property)
      (ef ▸ (show F z ∈ band from act.iso.right z hz)) (eg ▸ reg z z.property)
  let := isPreconnected_iff_preconnectedSpace.mp band_connected.isPreconnected
  intro x hx
  change Good ⟨x,hx⟩
  rw [lc.apply_eq_of_preconnectedSpace _ ⟨0,origin⟩]
  simpa [Good,g,translate] using (rep 0 ho).symm

theorem labels (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (ht : ξ t = 0)
    (rep : Represents a b q w φ c u t) :
    m = n ∧ HEq w (if swap u then q⁻¹ else q) := by
  let F := Angle a b u sg
  have e (p : Plane) : p ∈ group a q ↔ F p ∈ group b w := by
    have reg : shift 0 p ∈ band := by
      change X (shift 0 p) ∈ J
      rw [shift_X]
      exact origin
    have turn : translate a b c u t (shift 0 p) = shift (translate a b c u t 0) (F p) := by
      unfold translate F
      rw [linear_turn sg]
      unfold shift
      module
    rw [← (projects ha q).period origin,← φ.injective.eq_iff,rep _ origin,rep _ reg,turn]
    exact (projects hb w).period (mem sg ht origin) _
  have lat : (group a q).map F.toLinearMap.toAddMonoidHom = group b w := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (e z).mp hz
    obtain ⟨z,rfl⟩ := F.surjective p
    exact fun hz => ⟨z,(e z).mpr hz,rfl⟩
  have mat := (Lens.twisting_iff (ha.matching hb kk sg same) hb.regular
    (Disk.twisting ha) (Disk.twisting hb) q (if swap u then q⁻¹ else q)).mpr rfl
  exact period_labels _ _ (Disk.twisting hb).det.ne' (mat.symm.trans lat)

#print axioms regular
#print axioms labels
end PC3461.Nonhom
end
