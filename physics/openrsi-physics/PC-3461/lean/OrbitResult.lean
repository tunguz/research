import OrbitSphere

/- The quotient topology follows from compactness of the angular
cylinder. This argument does not assume that the abstract section
is a lens space, or that the two ends have already been glued. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

private theorem identify {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {F : X → Y} {G : X → Z} (cf : Continuous F) (cg : Continuous G)
    (sf : Function.Surjective F) (sg : Function.Surjective G)
    (eq : ∀ x y, F x = F y ↔ G x = G y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (F x) = G x := by
  choose f hf using (show Function.Surjective F from sf)
  choose g hg using (show Function.Surjective G from sg)
  have left (x) : G (f (F x)) = G x := (eq _ _).mp (hf _)
  have right (x) : F (g (G x)) = F x := (eq _ _).mpr (hg _)
  have a : Continuous (G ∘ f) := by
    apply (Topology.IsQuotientMap.of_surjective_continuous sf cf).continuous_iff.mpr
    exact cg.congr (fun x => (left x).symm)
  have b : Continuous (F ∘ g) := by
    apply (Topology.IsQuotientMap.of_surjective_continuous sg cg).continuous_iff.mpr
    exact cf.congr (fun x => (right x).symm)
  exact ⟨{ toFun := G ∘ f
           invFun := F ∘ g
           left_inv := fun y => (right (f y)).trans (hf y)
           right_inv := fun z => (left (g z)).trans (hg z)
           continuous_toFun := a
           continuous_invFun := b },left⟩

variable {H : Type*} [TopologicalSpace H] [T2Space H] [AddAction Torus H] [ContinuousVAdd Torus H]
  {P Q : Rod} {n : ℕ} [NeZero n] {q : (ZMod n)ˣ}

def Glued (h : Slice P Q H) (q : (ZMod n)ˣ) (e : H ≃ₜ Horizon q) : Prop :=
  (∀ x : Segment, e (h.path x) = orbit q (initial x.val)) ∧
  ∀ t : Torus, ∀ y z, e y = orbit q z →
    e (turns P Q t +ᵥ y) = orbit q (rotateS t z)

theorem equivariant (h : Slice P Q H) (e : (turns P Q).ker = deck q) :
    ∃ F : H ≃ₜ Horizon q, Glued h q F := by
  obtain ⟨F,ef⟩ := identify h.continuous ((orbit_cont q).comp cover_cont)
    h.surj ((orbit_surj q).comp cover_surj) (fibers h e)
  refine ⟨F,?_,?_⟩
  · intro x
    have ex := ef (x,0)
    change F (turns P Q 0 +ᵥ h.path x) = orbit q (rotateS 0 (initial x.val)) at ex
    rw [map_zero,zero_vadd,show rotateS 0 (initial x.val) = initial x.val
      from Subtype.ext (rotate_zero _)] at ex
    exact ex
  intro t y z ey
  obtain ⟨⟨x,s⟩,rfl⟩ := cover_surj z
  have ht := F.injective (ey.trans (ef (x,s)).symm)
  rw [ht,move]
  change F (turns P Q t +ᵥ turns P Q s +ᵥ h.path x) = _
  rw [← add_vadd,← map_add]
  exact ef (x,t+s)

/-- In particular the two-complex-coordinate description is forced by
the principal orbit and the two primitive isotropy circles. -/
theorem classify (h : Slice P Q H) :
    ∃ n : ℕ, ∃ _ : NeZero n, (det P Q).natAbs = n ∧
      ∃! q : (ZMod n)ˣ, (turns P Q).ker = deck q ∧ periods P Q = LensLattice.lattice q ∧
        ∃ F : H ≃ₜ Horizon q, Glued h q F := by
  have nz : NeZero (det P Q).natAbs := ⟨Int.natAbs_ne_zero.mpr h.independent⟩
  obtain ⟨q,⟨e,lat⟩,uniq⟩ := label h.prim₁ h.prim₂ rfl
  exact ⟨_,nz,rfl,q,⟨e,lat,equivariant h e⟩,fun w hw => uniq w ⟨hw.1,hw.2.1⟩⟩

#print axioms equivariant
#print axioms classify
end PC3461.Orbit
end
