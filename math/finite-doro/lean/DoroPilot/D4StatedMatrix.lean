import DoroPilot.D4StatedDerived

/-!
# The matrix model used by the AxiomMath classical catalogue

These definitions spell out the four expanded definitions in
`CFSG/Open/StatedDefs.lean` and `CFSG/Open/MatrixModelCore.lean` at rank four.
The equivalence is independent of the classification or any simplicity result.
-/

namespace Doro.D4

open Matrix
open scoped commutatorElement

variable {F : Type*} [Field F]

abbrev SplitIndex := Fin 4 ⊕ Fin 4

def statedQuadPlus (v : SplitIndex → F) : F :=
  ∑ i : Fin 4, v (Sum.inl i) * v (Sum.inr i)

def statedOrthogonal (F : Type*) [Field F] : Subgroup (GL SplitIndex F) :=
  Subgroup.closure {A : GL SplitIndex F | ∀ v : SplitIndex → F,
    statedQuadPlus (Matrix.mulVec (A : Matrix SplitIndex SplitIndex F) v) = statedQuadPlus v}

def statedOmega (F : Type*) [Field F] : Subgroup (GL SplitIndex F) :=
  ⁅statedOrthogonal F, statedOrthogonal F⁆

def statedScalars (F : Type*) [Field F] : Subgroup (GL SplitIndex F) :=
  (Matrix.GeneralLinearGroup.scalar SplitIndex).range

instance (F : Type*) [Field F] : (statedScalars F).Normal := by
  rw [statedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  infer_instance

/-- The projective derived group of the split orthogonal group in matrix coordinates. -/
abbrev StatedProjective (F : Type*) [Field F] :=
  statedOmega F ⧸ (statedScalars F).subgroupOf (statedOmega F)

private def coordsSplit (F : Type*) [Field F] : Vector F ≃ₗ[F] (SplitIndex → F) :=
  LinearEquiv.funCongrLeft F F finSumFinEquiv

private theorem form_coordsSplit (x : Vector F) :
    statedQuadPlus (coordsSplit F x) = form x := by
  simp only [statedQuadPlus, Fin.sum_univ_four]
  rfl

private noncomputable def statedLinear (F : Type*) [Field F] :
    GL SplitIndex F ≃* (Vector F ≃ₗ[F] Vector F) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (coordsSplit F).symm)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

noncomputable def statedAction (F : Type*) [Field F] :
    GL SplitIndex F →* Equiv.Perm (Vector F) where
  toFun A := (statedLinear F A).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' A B := by rw [map_mul]; rfl

theorem statedAction_injective (F : Type*) [Field F] :
    Function.Injective (statedAction F) := by
  intro A B h
  apply (statedLinear F).injective
  exact LinearEquiv.ext (fun v => DFunLike.congr_fun h v)

private theorem action_apply (A : GL SplitIndex F) (v : Vector F) :
    coordsSplit F (statedAction F A v) =
      (A : Matrix SplitIndex SplitIndex F) *ᵥ (coordsSplit F v) :=
  (coordsSplit F).apply_symm_apply ((A : Matrix SplitIndex SplitIndex F) *ᵥ (coordsSplit F v))

theorem statedOrthogonal_map (F : Type*) [Field F] :
    (statedOrthogonal F).map (statedAction F) = orthogonalPerm F := by
  apply le_antisymm
  · rw [statedOrthogonal, MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨⟨(statedLinear F A).toLinearMap,fun _ => rfl⟩,fun x => ?_⟩
    rw [← form_coordsSplit, action_apply]
    exact (hA _).trans (form_coordsSplit _)
  · rintro p ⟨⟨L,hL⟩,hp⟩
    let e := LinearEquiv.ofBijective L (by rw [funext hL]; exact p.bijective)
    obtain ⟨A,hA⟩ := (statedLinear F).surjective e
    have eq : statedAction F A = p :=
      (congrArg LinearEquiv.toEquiv hA).trans (Equiv.ext hL)
    refine ⟨A, Subgroup.subset_closure ?_, eq⟩
    intro x
    obtain ⟨v,rfl⟩ := (coordsSplit F).surjective x
    rw [← action_apply, eq, form_coordsSplit, form_coordsSplit, hp]

theorem statedOmega_map (F : Type*) [Field F] :
    (statedOmega F).map (statedAction F) = elementary F := by
  rw [statedOmega, Subgroup.map_commutator, statedOrthogonal_map, orthogonalPerm_derived_eq]

noncomputable def statedOmegaEquiv (F : Type*) [Field F] : statedOmega F ≃* elementary F :=
  ((statedOmega F).equivMapOfInjective (statedAction F) (statedAction_injective F)).trans
    (MulEquiv.subgroupCongr (statedOmega_map F))

theorem statedOmegaEquiv_apply (x : statedOmega F) :
    (statedOmegaEquiv F x).val = statedAction F x.val := rfl

private theorem statedAction_scalar (u : Fˣ) (v : Vector F) :
    statedAction F (Matrix.GeneralLinearGroup.scalar SplitIndex u) v = u.val • v := by
  apply (coordsSplit F).injective
  rw [action_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, map_smul]
  exact funext (Matrix.mulVec_diagonal _ _)

theorem statedScalars_map (F : Type*) [Field F] :
    ((statedScalars F).subgroupOf (statedOmega F)).map (statedOmegaEquiv F).toMonoidHom =
      scalarSubgroup F := by
  apply le_antisymm
  · rw [← center_eq_scalarSubgroup, ← Subgroup.map_center_eq (statedOmegaEquiv F)]
    apply Subgroup.map_mono
    intro x hx
    have h : x.val ∈ Subgroup.center (GL SplitIndex F) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact hx
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp h y.val)
  · intro y hy
    obtain ⟨x,rfl⟩ := (statedOmegaEquiv F).surjective y
    refine ⟨x,?_,rfl⟩
    change x.val ∈ (Matrix.GeneralLinearGroup.scalar SplitIndex).range
    rcases hy with h | h
    · refine ⟨1,statedAction_injective F (Equiv.ext fun v => ?_)⟩
      rw [statedAction_scalar, Units.val_one, one_smul]
      exact (h v).symm
    · refine ⟨-1,statedAction_injective F (Equiv.ext fun v => ?_)⟩
      rw [statedAction_scalar,Units.val_neg,Units.val_one,neg_one_smul]
      exact (h v).symm

/-- Identify the exact projective matrix quotient used for type D₄ with the
pinned projective group. No choice of a triality action enters this map. -/
noncomputable def statedProjectiveEquiv (F : Type*) [Field F] :
    StatedProjective F ≃* Projective F :=
  QuotientGroup.congr _ _ (statedOmegaEquiv F) (statedScalars_map F)

end Doro.D4
