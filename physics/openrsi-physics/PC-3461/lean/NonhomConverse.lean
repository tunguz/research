import NonhomMap

/- Sufficiency for individual homeomorphisms, with an arbitrary
constant rotation in the target torus. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Nonhom
open Global AdSGeometry LensTorus

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space} {u c d : ℝ} {θ : Torus}

theorem converse (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (nc : c ≠ 0) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (form : ∀ V R z, φ (V,R,orbit q z) =
        (c*V+d,R/c,orbit w (rotateS θ (exchange (swap u) z)))) :
    Overlap a b (projection a q) (projection b w) φ := by
  obtain ⟨p,rfl⟩ := LensLattice.surjective θ
  let t := pack b d 0 0 p
  have rt : r t = 0 := pack_r _ _ _ _ _
  have xt : ξ t = 0 := pack_X _ _ _ _ _
  intro x hx _
  refine ⟨band,translate a b c u t,hx,chartIso fa fb ha hb kk sg same nc rt xt,?_⟩
  intro y hy
  have e := value ha hb kk sg same rt xt w c (v y) (r y) (phase a y)
    (Ioo_subset_Icc_self (show X y ∈ J from hy))
  rw [pack_phase ha,show v t = d from pack_v _ _ _ _ _,show phase b t = p from phase_pack hb _ _ _ _] at e
  rw [e,projection,form]

theorem iff_normal (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) (vary : Varying a) :
    Overlap a b (projection a q) (projection b w) φ ↔
    m = n ∧ a.K = b.K ∧ ∃ (c d u : ℝ) (θ : Torus), c ≠ 0 ∧ u^2 = 1 ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧ HEq w (if swap u then q⁻¹ else q) ∧
      ∀ V R z, φ (V,R,orbit q z) =
        (c*V+d,R/c,orbit w (rotateS θ (exchange (swap u) z))) := by
  refine ⟨normal ha hb vary,?_⟩
  rintro ⟨_,kk,_,_,_,_,nc,sg,same,_,form⟩
  exact converse fa fb ha hb kk nc sg same form

#print axioms converse
#print axioms iff_normal
end PC3461.Nonhom
end
