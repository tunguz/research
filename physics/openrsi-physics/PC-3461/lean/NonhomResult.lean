import NonhomRegular

/- In rod coordinates the affine angular term becomes a single
rotation of the sphere, possibly composed with simultaneous conjugation
and exchange of coordinates. Continuity fixes both collapsed circles. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Nonhom
open Global AdSGeometry LensTorus

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space} {u c : ℝ} {t x : E}

theorem phase_translate (a b : Space) (c u : ℝ) (t x : E) :
    phase b (translate a b c u t x) = phase b t + phase b (push a b 1 u x) := by
  unfold translate phase
  rw [apply_linear]
  simp only [map_add,map_smul,show θ T = 0 from rfl,show η T = 0 from rfl,
    show θ M = 0 from rfl,show η M = 0 from rfl,smul_zero,add_zero]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem value (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (rt : r t = 0) (xt : ξ t = 0)
    (w : (ZMod n)ˣ) (c V R : ℝ) (z : ℝ × ℝ) {y : ℝ} (hy : y ∈ I) :
    projection b w (translate a b c u t (pack a V R y z)) =
      (c*V+v t,R/c,orbit w (rotateS (LensLattice.reduce (phase b t))
        (exchange (swap u) (point y z)))) := by
  unfold projection
  have dx : X (translate a b c u t (pack a V R y z)) = u*y := by
    change ξ (linear a b c u (pack a V R y z)+t) = _
    rw [map_add,linear_X,xt,add_zero]
    exact congrArg (u*·) (pack_X a V R y z)
  rw [phase_translate,push_pack ha hb kk sg same,phase_pack hb,dx,exchange_point sg hy,
    rotate_point,point,map_add]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp [translate,apply_linear]
    ring
  simp [translate,apply_linear,rt]
  ring

theorem whole (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (rt : r t = 0) (xt : ξ t = 0)
    (rep : Represents a b q w φ c u t) (V R : ℝ) (z : S3) :
    φ (V,R,orbit q z) = (c*V+v t,R/c,orbit w (rotateS (LensLattice.reduce (phase b t))
      (exchange (swap u) z))) := by
  obtain ⟨p,hp⟩ := point_surj z
  let F (x : ℝ) := φ (V,R,orbit q (point x p))
  let G (x : ℝ) := projection b w (translate a b c u t (pack a V R x p))
  let H (x : ℝ) := (c*V+v t,R/c,orbit w (rotateS (LensLattice.reduce (phase b t))
    (exchange (swap u) (point x p))))
  have eq : EqOn F H J := by
    intro x hx
    have hx' : pack a V R x p ∈ band := by
      change X (pack a V R x p) ∈ J
      rwa [pack_X]
    have fg : F x = G x := by
      have e := rep _ hx'
      rw [projection_pack ha] at e
      exact e
    exact fg.trans (value ha hb kk sg same rt xt w c V R p (Ioo_subset_Icc_self hx))
  have cf : ContinuousOn F I := φ.continuous.comp_continuousOn
    (continuousOn_const.prodMk (continuousOn_const.prodMk
      ((orbit_cont q).comp_continuousOn (point_cont p))))
  have ch : ContinuousOn H I := continuousOn_const.prodMk (continuousOn_const.prodMk
    ((orbit_cont w).comp_continuousOn
      ((continuous_const_vadd (LensLattice.reduce (phase b t))).comp_continuousOn
        ((exchange_cont _).comp_continuousOn (point_cont p)))))
  have e := eq.of_subset_closure cf ch Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)).symm.subset (coord_mem z)
  simpa only [F,H,hp] using e

/-- Every individual isometry on a varying profile, including its
action on both axes. The angular change has no free sign reversal
on one coordinate. The two circles can be exchanged only together
with conjugating both coordinates. -/
theorem normal (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (h : Overlap a b (projection a q) (projection b w) φ) :
    m = n ∧ a.K = b.K ∧ ∃ (c d u : ℝ) (θ : Torus), c ≠ 0 ∧ u^2 = 1 ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧ HEq w (if swap u then q⁻¹ else q) ∧
      ∀ V R z, φ (V,R,orbit q z) =
        (c*V+d,R/c,orbit w (rotateS θ (exchange (swap u) z))) := by
  obtain ⟨kk,c,u,t,nz,sg,same,rt,xt,rep⟩ := regular ha hb vary h
  obtain ⟨ord,lab⟩ := labels ha hb kk sg same xt rep
  exact ⟨ord,kk,c,v t,u,LensLattice.reduce (phase b t),nz,sg,same,lab,
    whole ha hb kk sg same rt xt rep⟩

#print axioms value
#print axioms whole
#print axioms normal
end PC3461.Nonhom
end
