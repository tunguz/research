import GlobalDevelop

/- The canonical covering map descends to a bijection on the regular
locus. Its formula in the orbit charts is the explicit linear map. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {a b : Space} {x y : E} {u : ℝ}
    {Y Z : Type*} {π : E → Y} {ρ : E → Z} {Γ Δ : AddSubgroup Plane}

theorem push_shift (a b : Space) (sg : u^2 = 1) (x : E) (w : Plane) :
    push a b 1 u (shift x w) = shift (push a b 1 u x) (Angle a b u sg w) := by
  change push a b 1 u (x + (2*Real.pi) • embed w) =
    push a b 1 u x + (2*Real.pi) • embed (Angle a b u sg w)
  rw [map_add,map_smul,push_embed a b 1 sg,one_smul]

theorem descent (src : Projects Γ π) (tgt : Projects Δ ρ) (sg : u^2 = 1)
    (lat : Γ.map (Angle a b u sg).toLinearMap.toAddMonoidHom = Δ)
    (hx : x ∈ band) (hy : y ∈ band) :
    π x = π y ↔ ρ (push a b 1 u x) = ρ (push a b 1 u y) := by
  rw [src _ _ hx hy,tgt _ _ (push_mem a b 1 sg hx) (push_mem a b 1 sg hy)]
  subst Δ
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,push_shift a b sg x w⟩
  rintro ⟨_,⟨w,hw,rfl⟩,e⟩
  exact ⟨w,hw,(push_bij a b (by norm_num : (1:ℝ)^2 = 1) sg).1
    (e.trans (push_shift a b sg x w).symm)⟩

theorem lift_regular (src : Projects Γ π) (tgt : Projects Δ ρ) (sg : u^2 = 1)
    (lat : Γ.map (Angle a b u sg).toLinearMap.toAddMonoidHom = Δ) :
    ∃ φ : Y → Z, BijOn φ (π '' band) (ρ '' band) ∧
      ∀ x ∈ band, φ (π x) = ρ (push a b 1 u x) := by
  classical
  let f := push a b 1 u
  have d : ∀ x ∈ band, ∀ y ∈ band, π x = π y ↔ ρ (f x) = ρ (f y) :=
    fun _ hx _ hy => descent src tgt sg lat hx hy
  let φ := fun y => if h : y ∈ π '' band then ρ (f h.choose) else ρ 0
  have rep (x) (hx : x ∈ band) : φ (π x) = ρ (f x) := by
    have e : π x ∈ π '' band := ⟨x,hx,rfl⟩
    rw [show φ (π x) = _ from dite_eq_left e]
    exact (d _ e.choose_spec.1 _ hx).mp e.choose_spec.2
  refine ⟨φ,⟨?_,?_,?_⟩,rep⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,push_mem a b 1 sg hx,(rep x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [rep x hx,rep y hy] at eq
    exact (d x hx y hy).mpr eq
  rintro _ ⟨y,hy,rfl⟩
  have mem := push_mem b a 1 sg hy
  refine ⟨_,⟨_,mem,rfl⟩,?_⟩
  rw [rep _ mem]
  unfold f
  rw [push_left b a (by norm_num : (1:ℝ)^2 = 1) sg]

variable {n : ℕ} [NeZero n] {p q r d : Plane}

/-- Both identifications of nonzero-twist labels are realized by an
actual regular spacetime isometry, including all angular periods. -/
theorem converse {v w : (ZMod n)ˣ}
    (src : Projects (Lens.periodGroup v p q) π) (tgt : Projects (Lens.periodGroup w r d) ρ)
    (axes : LensRods.Twisting a.data p q) (axes' : LensRods.Twisting b.data r d)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K)
    (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (label : w = if swap u then v⁻¹ else v) :
    PatchIso a b band (push a b 1 u) ∧
      ∃ φ : Y → Z, BijOn φ (π '' band) (ρ '' band) ∧
        ∀ x ∈ band, φ (π x) = ρ (push a b 1 u x) := by
  have matchEq := ha.matching hb kk sg same
  have lat := (Lens.twisting_iff matchEq hb.regular axes axes' v w).mpr label
  exact ⟨canonical fa fb ha hb kk sg same,lift_regular src tgt sg lat⟩

#print axioms descent
#print axioms lift_regular
#print axioms converse
end PC3461.Global
end
