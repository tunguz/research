import DoroPilot.CoordinateModel

/-!
# The finite simple-triality input to the finite Doro theorem

The hypotheses below refer solely to a group and two of its automorphisms, as in
Grishkov–Zavarnitsine, *Sylow's theorem for Moufang loops*, §3, Lemma 4.
The graph case retains the identification of the translation loop with the Paige
model, the part of the conclusion used for the finite Doro theorem.
-/

namespace Doro

/-- The defining relations of a group with triality. The two automorphisms are
the rotation and the reflection, acting on group elements from the right. -/
structure AutomorphismTriality {B : Type*} [Group B] (r s : MulAut B) : Prop where
  cube : ∀ x, r (r (r x)) = x
  square : ∀ x, s (s x) = x
  dihedral : ∀ x, s (r (s (r x))) = x
  norm : ∀ x, let m := x⁻¹ * s x; m * r m * r (r m) = 1

/-- The moving nonabelian part of the finite S-simple classification, with just the
graph-case information used here. In the second branch the image of the Paige loop
is exactly the set of triality translations. -/
def FiniteSimpleTrialityClassification : Prop :=
  ∀ (B : Type) [Group B] [Finite B] (r s : MulAut B),
    ¬ IsMulCommutative B → AutomorphismTriality r s → (∃ x, r x ≠ x ∨ s x ≠ x) →
    (∀ N : Subgroup B, N.Normal →
      (∀ x ∈ N, r x ∈ N) → (∀ x ∈ N, s x ∈ N) → N = ⊥ ∨ N = ⊤) →
    (∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      ¬ IsMulCommutative T ∧ ∃ e : B ≃* CoordinateTriple.Triple T,
        (∀ x, e (r x) = CoordinateTriple.rotate T (e x)) ∧
        (∀ x, e (s x) = CoordinateTriple.swap T (e x))) ∨
    (∃ (k : Type) (_ : Field k) (_ : Finite k) (f : Zorn.Paige k → B),
      Function.Injective f ∧ f 1 = 1 ∧ Set.range f = Set.range (fun x : B => x⁻¹ * s x) ∧
      ∀ x y, f (x * y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹)

namespace OrbitQuotient

variable {𝔾 : Type*} [Group 𝔾] {F : S3Frame 𝔾} {K : Subgroup 𝔾}

private theorem act_id (hK : IsTriality F K) (x : Space K) : act hK 1 x = x := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) x
  rw [act_proj]
  apply congrArg (proj K)
  apply Subtype.ext
  rw [actBefore_coe]
  simp [rc]

private theorem act_composite (hK : IsTriality F K) (s t : Subgroup.closure {F.ρ,F.σ})
    (x : Space K) : act hK (s*t) x = act hK t (act hK s x) := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) x
  simp only [act_proj]
  apply congrArg (proj K)
  apply Subtype.ext
  rw [actBefore_coe, actBefore_coe, actBefore_coe, rc_rc]
  rfl

/-- Invariance under the rotation and reflection implies invariance under their
entire action on the central quotient. -/
theorem invariant_of_generators (hK : IsTriality F K) (P : Space K → Prop)
    (hr : ∀ x, P x → P (act hK (rho F) x)) (hs : ∀ x, P x → P (act hK (sigma F) x))
    (t : Subgroup.closure {F.ρ,F.σ}) (x : Space K) (hx : P x) : P (act hK t x) := by
  have ht := (mem_closure_iff_mem_S3elts F).mp t.property
  simp only [S3elts, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with h | h | h | h | h | h
  · rw [show t = 1 from Subtype.ext h, act_id]
    exact hx
  · rw [show t = rho F from Subtype.ext h]
    exact hr x hx
  · rw [show t = rho F * rho F from Subtype.ext h, act_composite]
    exact hr _ (hr x hx)
  · rw [show t = sigma F from Subtype.ext h]
    exact hs x hx
  · rw [show t = rho F * sigma F from Subtype.ext h, act_composite]
    exact hs _ (hr x hx)
  · rw [show t = rho F * rho F * sigma F from Subtype.ext h, act_composite, act_composite]
    exact hs _ (hr _ (hr x hx))

/-- Every S-stable central quotient here is a group with triality in the
standalone automorphism formulation, including the defining norm identity. -/
theorem automorphismTriality (hK : IsTriality F K) :
    AutomorphismTriality (act hK (rho F)) (act hK (sigma F)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [← act_composite, ← act_composite,
      show rho F * (rho F * rho F) = 1 from Subtype.ext F.ρρρ', act_id]
  · intro x
    rw [← act_composite, show sigma F * sigma F = 1 from Subtype.ext F.σ_sq, act_id]
  · intro x
    rw [← act_composite, ← act_composite, ← act_composite]
    have h : rho F * (sigma F * (rho F * sigma F)) = 1 := by
      apply Subtype.ext
      exact (mul_assoc _ _ _).symm.trans F.ρσ_sq
    rw [h,act_id]
  · intro x
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) x
    dsimp only
    rw [← translation_eq, ← act_composite]
    let m : K := ⟨tr F.σ k, K.mul_mem (K.inv_mem k.2) (hK.conj_σ k k.2)⟩
    change proj K m * act hK (rho F) (proj K m) * act hK (rho F * rho F) (proj K m) = 1
    rw [act_proj, act_proj, ← map_mul, ← map_mul, ← (proj K).map_one]
    apply congrArg (proj K)
    apply Subtype.ext
    change (m : 𝔾) * ((actBefore hK (rho F) m : K) : 𝔾) *
      ((actBefore hK (rho F * rho F) m : K) : 𝔾) = 1
    rw [actBefore_coe, actBefore_coe]
    exact hK.tri k k.2

/-- Apply the literature statement to the intrinsic group `K/Z(K)`. -/
theorem movingOrbitClassification_of_simpleTriality
    (classification : FiniteSimpleTrialityClassification) : MovingOrbitClassification := by
  intro 𝔾 _ _ F K _ hK simple moving
  obtain ⟨t,b,hb⟩ := moving
  have : Nontrivial (Space K) := ⟨⟨_,_,hb⟩⟩
  have nonabelian : ¬ IsMulCommutative (Space K) := by
    intro hab
    exact Group.IsPerfect.not_isSolvable (Space K) inferInstance
  have moved : ∃ x, act hK (rho F) x ≠ x ∨ act hK (sigma F) x ≠ x := by
    by_contra! h
    exact hb (invariant_of_generators hK (· = b)
      (fun x hx => (h x).1.trans hx) (fun x hx => (h x).2.trans hx) t b rfl)
  have hsimple (N : Subgroup (Space K)) (hN : N.Normal)
      (hr : ∀ x ∈ N, act hK (rho F) x ∈ N) (hs : ∀ x ∈ N, act hK (sigma F) x ∈ N) :
      N = ⊥ ∨ N = ⊤ :=
    simple N hN (invariant_of_generators hK (· ∈ N) hr hs)
  rcases classification (Space K) _ _ nonabelian (automorphismTriality hK) moved hsimple with
    triple | ⟨k,_,_,f,_,h1,hrange,hm⟩
  · exact Or.inl triple
  · right
    refine ⟨k,inferInstance,inferInstance,⟨⟨f,h1,?_,hrange.trans (range_translation_eq hK).symm⟩⟩⟩
    intro x y
    simpa only [product, act_composite] using hm x y

end OrbitQuotient
end Doro
