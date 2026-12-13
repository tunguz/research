import DoroPilot.D4DiagramFrame

/-!
# Actions on the pinned roots by field and toral automorphisms

The field action applies one field automorphism to every parameter.
A toral automorphism scales parameters separately in each root group.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

/-- A field automorphism in the pinned matrix realization. -/
def FieldAction (f : MulAut (Projective F)) : Prop :=
  ∃ σ : F ≃+* F, ∀ n o t, f (projectivePin n o t) = projectivePin n o (σ t)

/-- A nonidentity field automorphism moves the same parameter on the two
opposite central simple root groups. -/
theorem field_pin_of_action (f : MulAut (Projective F)) (hf : FieldAction f) (hne : f ≠ 1) :
    ∃ t u : F, t ≠ u ∧ ∀ o, f (projectivePin .central o t) = projectivePin .central o u := by
  obtain ⟨σ, hσ⟩ := hf
  by_cases trivial : ∀ t, σ t = t
  · apply (hne _).elim
    apply projectiveAut_ext
    intro n o t
    rw [hσ, trivial, MulAut.one_apply]
  · obtain ⟨t, ht⟩ := not_forall.mp trivial
    exact ⟨t, σ t, Ne.symm ht, fun o => hσ _ o t⟩

/-- The action of a split torus element on the signed simple roots. -/
def ToralAction (t : MulAut (Projective F)) : Prop :=
  ∀ n o, ∃ a : Fˣ, ∀ u, t (projectivePin n o u) = projectivePin n o (a.val * u)

/-- Parameter scalings commute since they are scalars in each root group. -/
theorem toral_commute {a b : MulAut (Projective F)} (ha : ToralAction a)
    (hb : ToralAction b) : Commute a b := by
  apply projectiveAut_ext
  intro n o u
  obtain ⟨x, hx⟩ := ha n o
  obtain ⟨y, hy⟩ := hb n o
  rw [MulAut.mul_apply, MulAut.mul_apply, hy, hx, hx, hy, mul_left_comm]

/-- A field and diagram twist conjugates toral actions to toral actions. -/
theorem toral_twist (f t : MulAut (Projective F)) (hf : FieldAction f) (ht : ToralAction t) :
    ToralAction ((graphReflection F * f) * t * (graphReflection F * f)⁻¹) := by
  obtain ⟨σ, hσ⟩ := hf
  intro n o
  have swap : n.swap.swap = n := by cases n <;> rfl
  obtain ⟨a, ha⟩ := ht n.swap o
  refine ⟨Units.map σ.toMonoidHom a, ?_⟩
  intro u
  obtain ⟨v, rfl⟩ := σ.surjective u
  let b := graphReflection F * f
  have hb (w : F) : b (projectivePin n.swap o w) = projectivePin n o (σ w) := by
    rw [show b = graphReflection F * f from rfl, MulAut.mul_apply, hσ, graphReflection_pin, swap]
  change b (t (b.symm (projectivePin n o (σ v)))) = projectivePin n o (σ a.val * σ v)
  rw [← hb, MulEquiv.symm_apply_apply, ha, hb, map_mul]

theorem toral_commute_twist (f t : MulAut (Projective F)) (hf : FieldAction f)
    (ht : ToralAction t) : Commute t ((graphReflection F * f) * t * (graphReflection F * f)⁻¹) :=
  toral_commute ht (toral_twist f t hf ht)

theorem field_commute_reflection (f : MulAut (Projective F)) (hf : FieldAction f) :
    Commute f (graphReflection F) := by
  obtain ⟨σ, hσ⟩ := hf
  apply projectiveAut_ext
  intro n o t
  rw [MulAut.mul_apply, MulAut.mul_apply, graphReflection_pin, hσ, hσ, graphReflection_pin]


theorem field_commute_rotation (f : MulAut (Projective F)) (hf : FieldAction f) :
    Commute f (graphRotation F) := by
  obtain ⟨σ, hσ⟩ := hf
  apply projectiveAut_ext
  intro n o t
  rw [MulAut.mul_apply, MulAut.mul_apply, graphRotation_pin, hσ, hσ, graphRotation_pin]

/-- Field automorphisms commute on nonzero parameters because the group of
units of a finite field is cyclic. -/
theorem field_commute [Finite F] (f g : MulAut (Projective F)) (hf : FieldAction f)
    (hg : FieldAction g) : Commute f g := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  let a := Units.mapEquiv σ.toMulEquiv
  let b := Units.mapEquiv τ.toMulEquiv
  have hab : a * b = b * a := by
    apply (IsCyclic.mulAutMulEquiv Fˣ).injective
    rw [map_mul, map_mul, mul_comm]
  apply projectiveAut_ext
  intro n o t
  rw [MulAut.mul_apply, MulAut.mul_apply, hτ, hσ, hσ, hτ]
  apply congrArg (projectivePin n o)
  by_cases ht : t = 0
  · simp [ht]
  · exact congrArg Units.val (DFunLike.congr_fun hab (Units.mk0 t ht))

end Doro.D4
