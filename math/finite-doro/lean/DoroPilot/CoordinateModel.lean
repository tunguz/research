import DoroPilot.TrialityGeneration

/-!
# The coordinate-permutation case on a component orbit

With the action of the swap and three-cycle specified by the classification,
the associated loop of the triple is obtained directly from the group operation.
-/

namespace Doro.OrbitQuotient

variable {𝔾 : Type*} [Group 𝔾] {F : S3Frame 𝔾} {K : Subgroup 𝔾}

private theorem act_twice (hK : IsTriality F K)
    (s : Subgroup.closure {F.ρ,F.σ}) (x : Space K) :
    act hK (s*s) x = act hK s (act hK s x) := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) x
  simp only [act_proj]
  apply congrArg (proj K)
  apply Subtype.ext
  rw [actBefore_coe, actBefore_coe, actBefore_coe, rc_rc]
  rfl

/-- A frame-equivariant isomorphism of the central quotient with the coordinate triple
determines its translation loop, with multiplication in the original order on T. -/
theorem coordinate_model (hK : IsTriality F K) {T : Type*} [Group T]
    (e : Space K ≃* CoordinateTriple.Triple T)
    (hr : ∀ x, e (act hK (rho F) x) = CoordinateTriple.rotate T (e x))
    (hs : ∀ x, e (act hK (sigma F) x) = CoordinateTriple.swap T (e x)) :
    Nonempty (Model hK T) := by
  obtain ⟨φ, _, h1, _, hrange, hm⟩ :=
    CoordinateTriple.model_of_equivariant_equiv e _ _ hr hs
  refine ⟨⟨φ, h1, ?_, hrange.trans (range_translation_eq hK).symm⟩⟩
  intro t u
  simpa only [product, act_twice] using hm t u

/-- Exact data sufficient from the finite moving-orbit classification. For the triple
only its *group* and the two graph permutations are supplied. For graph D₄ the input is
the identification of its translation loop with projective norm-one split octonions. -/
def MovingOrbitClassification : Prop :=
  ∀ (𝔾 : Type) [Group 𝔾] [Finite 𝔾] (F : S3Frame 𝔾) (K : Subgroup 𝔾)
    [Group.IsPerfect K] (hK : IsTriality F K), IsFrameSimple hK →
    (∃ (s : Subgroup.closure {F.ρ,F.σ}) (x : Space K), act hK s x ≠ x) →
      (∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
        ¬ IsMulCommutative T ∧ ∃ e : Space K ≃* CoordinateTriple.Triple T,
          (∀ x, e (act hK (rho F) x) = CoordinateTriple.rotate T (e x)) ∧
          (∀ x, e (act hK (sigma F) x) = CoordinateTriple.swap T (e x))) ∨
      (∃ (k : Type) (_ : Field k) (_ : Finite k), Nonempty (Model hK (Zorn.Paige k)))

theorem movingTrialityModels_of_classification (classification : MovingOrbitClassification) :
    MovingTrialityModels := by
  intro 𝔾 _ _ F K _ hK simple moving
  rcases classification 𝔾 F K hK simple moving with ⟨T,_,_,_,hn,e,hr,hs⟩ | graph
  · exact Or.inl ⟨T,inferInstance,inferInstance,inferInstance,hn,coordinate_model hK e hr hs⟩
  · exact Or.inr graph

end Doro.OrbitQuotient
