import GlobalQuotient

/- Descent to integer periods. The orbit maps live in arbitrary
ambient types, so they may include additional singular fibers. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry
variable {Y Z : Type*} {π : E → Y} {ρ : E → Z} {Γ Δ : AddSubgroup Plane}
    {a b : Space} {x : E} {φ : Y → Z}

/-- An injective isometry described by regular lifts along a single
complete angular fiber takes the source period group onto the target
period group. Its lift need not be globally single valued. -/
theorem periods (src : Projects Γ π) (tgt : Projects Δ ρ)
    (ha : Twisted a) (hb : Twisted b) (vary : Varying a) (inj : Function.Injective φ)
    (lifts : LocalLifts a b ρ (φ ∘ π) x) :
    ∃ s f j u, x ∈ s ∧ ∃ h : Angular a b s f j u,
      Γ.map (Angle a b u h.agree.1).toLinearMap.toAddMonoidHom = Δ ∧
      ∀ w, φ (π (shift x w)) = ρ (shift (f x) (signed a b j u h.agree.1 w)) := by
  obtain ⟨s,f,j,u,hx,h,act⟩ := lifts.action tgt ha hb vary
  let F := Angle a b u h.agree.1
  have base : φ (π x) = ρ (f x) := by simpa using act 0
  have eq (w : Plane) : w ∈ Γ ↔ F w ∈ Δ := by
    rw [← src.period (h.iso.left _ hx),← inj.eq_iff,base,
      show φ (π (shift x w)) = _ from act w, tgt.period (h.iso.right x hx)]
    change j • F w ∈ Δ ↔ _
    rcases sq_eq_one_iff.mp h.base with he|he <;> simp [he]
  refine ⟨s,f,j,u,hx,h,?_,act⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (eq w).mp hw
  · obtain ⟨w,rfl⟩ := F.surjective z
    exact fun hw => ⟨w,(eq w).mpr hw,rfl⟩

variable {m n : ℕ} [NeZero m] [NeZero n] {p q r d : Plane}

private theorem inj (h : LensRods.area p q ≠ 0) : Function.Injective (Lens.basis p q) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ eq
  have f := congrFun eq 0
  have g := congrFun eq 1
  simp [Lens.basis] at f g
  apply Prod.ext
  · change x = z
    apply mul_right_cancel₀ h
    unfold LensRods.area
    linear_combination q 1*f - q 0*g
  · change y = w
    apply mul_right_cancel₀ h
    unfold LensRods.area
    linear_combination -(p 1)*f + p 0*g

theorem period_labels (v : (ZMod m)ˣ) (w : (ZMod n)ˣ) (det : LensRods.area p q ≠ 0)
    (e : Lens.periodGroup v p q = Lens.periodGroup w p q) :
    m = n ∧ HEq w v := by
  have lattice := (AddSubgroup.map_injective (inj det)) e
  have hm := (LensLattice.admissible v).2.1
  have hn := (LensLattice.admissible w).2.1
  rw [lattice] at hm
  have eq := hm.symm.trans hn
  subst n
  exact ⟨rfl,heq_of_eq ((LensLattice.identity_iff v w).mp lattice)⟩

/-- Necessity for the nonhomogeneous lens labels, starting with an
injective global map and C³ isometric chart lifts around one regular
orbit. Even the two group orders need not be assumed equal. -/
theorem labels {v : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    (src : Projects (Lens.periodGroup v p q) π) (tgt : Projects (Lens.periodGroup w r d) ρ)
    (axes : LensRods.Twisting a.data p q) (axes' : LensRods.Twisting b.data r d)
    (ha : Twisted a) (hb : Twisted b) (vary : Varying a) (fi : Function.Injective φ)
    (lifts : LocalLifts a b ρ (φ ∘ π) x) :
    m = n ∧ a.K = b.K ∧
      ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then v⁻¹ else v) := by
  obtain ⟨s,f,j,u,_,h,lat,_⟩ := periods src tgt ha hb vary fi lifts
  have matchEq := (Lens.twisting_iff h.matchGram hb.regular axes axes' v
    (if swap u then v⁻¹ else v)).mpr rfl
  obtain ⟨ord,lab⟩ := period_labels _ _ axes'.det.ne' (matchEq.symm.trans lat)
  have kk := (rigid h.iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law).1
  exact ⟨ord,kk,u,h.agree.1,h.agree.2.1,lab⟩

#print axioms periods
#print axioms period_labels
#print axioms labels
end PC3461.Global
end
