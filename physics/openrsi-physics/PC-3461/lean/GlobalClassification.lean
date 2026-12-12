import GlobalExchange

/- Complete classification for the nonhomogeneous spacetime quotients
with the chart formulation of isometry. The converse is a homeomorphism
even at singular fibers, explicitly induced by a linear sphere symmetry. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry
variable {a b : Space} {u : ℝ} {n m : ℕ} [NeZero n] [NeZero m]

theorem rods_change (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (z : ℝ × ℝ) :
    Angle a b u sg (rods a z) = rods b (flipPlane (swap u) z) := by
  obtain ⟨hl,hr⟩ := LensRods.twisting (ha.matching hb kk sg same) hb.regular
    (Disk.twisting ha) (Disk.twisting hb)
  cases e : swap u
  · simp [rods,Lens.basis,flipPlane,e] at hl hr ⊢
    rw [hl,hr]
  simp [rods,Lens.basis,flipPlane,e,LensLattice.flip] at hl hr ⊢
  rw [hl,hr]
  module

theorem push_pack (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (V R x : ℝ) (z : ℝ × ℝ) :
    push a b 1 u (pack a V R x z) = pack b V R (u*x) (flipPlane (swap u) z) := by
  have base : push a b 1 u (V,R,x,0,0) = (V,R,u*x,0,0) := by
    change (V,R,u*x,1*(0+gauge a b u*0),1*(u*0)) = _
    simp
  rw [pack,pack,push_shift a b sg,base,rods_change ha hb kk sg same]

theorem reverse_full {q w : (ZMod n)ˣ} (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (label : w = if swap u then q⁻¹ else q) (x : E) (hx : X x ∈ I) :
    projection b w (push a b 1 u x) = exchangeSpace label (projection a q x) := by
  conv_lhs => rhs; rhs; rw [← pack_phase ha x]
  rw [push_pack ha hb kk sg same,projection_pack hb]
  exact congrArg (fun z => (v x,r x,orbit w z)) (exchange_point sg hx (phase a x)).symm

theorem sufficient {q w : (ZMod n)ˣ} (fa : Full a) (fb : Full b)
    (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (label : w = if swap u then q⁻¹ else q) :
    Overlap a b (projection a q) (projection b w) (exchangeSpace label) :=
  fun _ hx _ => ⟨band,push a b 1 u,hx,canonical fa fb ha hb kk sg same,
    fun y hy => reverse_full ha hb kk sg same label y (Ioo_subset_Icc_self hy)⟩

/-- Equivalence for spacetime homeomorphisms that are C³ metric
isometries in regular orbit charts whenever both points are regular.
In the reverse direction the same map extends by the displayed sphere
symmetry at the axes. This formulation does not assume that the
isometry preserves the axes, the action or the horizon leaves. -/
theorem classification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) (vary : Varying a) :
    (∃ φ : Spacetime q ≃ₜ Spacetime w, Overlap a b (projection a q) (projection b w) φ) ↔
    m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  constructor
  · rintro ⟨φ,h⟩
    exact necessary ha hb vary h
  rintro ⟨rfl,kk,u,sg,same,lab⟩
  exact ⟨_,sufficient fa fb ha hb kk sg same (eq_of_heq lab)⟩

#print axioms rods_change
#print axioms reverse_full
#print axioms sufficient
#print axioms classification
end PC3461.Global
end
