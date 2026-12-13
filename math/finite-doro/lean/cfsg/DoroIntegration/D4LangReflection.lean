-- The basis calculation adapts CFSG/Blueprint/Chevalley.lean and
-- CFSG/LieType/Chevalley/TwistMap.lean from AxiomMath, Apache-2.0.
import CFSG.LieType.AlgebraicGroups.FrobeniusDiagramRealized

/-! The pinned transposition of the two arms numbered zero and one.
The upstream D₄ twist is a 3-cycle. Here we need the order-two twist. -/

namespace Doro.Imported.D4Lang
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

noncomputable section

def reflection : Equiv.Perm (Fin Tag.D4.rank) :=
  Equiv.swap (⟨0, by decide⟩ : Fin Tag.D4.rank) ⟨1, by decide⟩

theorem reflection_cartan :
    ∀ i j, Tag.D4.cartan (reflection i) (reflection j) = Tag.D4.cartan i j := by
  change ∀ i j : Fin 4, Tag.D4.cartan (reflection i) (reflection j) = Tag.D4.cartan i j
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reflection_sq (i : Fin Tag.D4.rank) : reflection (reflection i) = i :=
  Equiv.swap_apply_self _ _ i

def reflectionMap (K : Type*) [Field K] : ModGL Tag.D4 K :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (Finsupp.domLCongr (labelPerm reflection reflection_cartan))

theorem reflectionMap_hVec (K : Type*) [Field K] (i : Fin Tag.D4.rank) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) (hVec Tag.D4 K i) =
      hVec Tag.D4 K (reflection i) := by
  simp [reflectionMap, hVec, labelPerm]

theorem reflectionMap_rootVec (K : Type*) [Field K] (α : Fin Tag.D4.rank → ℤ)
    (hα : IsRoot Tag.D4 α) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) (rootVec Tag.D4 K α) =
      rootVec Tag.D4 K (permLattice reflection α) := by
  simp [reflectionMap, rootVec, hα, hα.permLattice reflection_cartan, labelPerm]

variable (K : Type) [Field K]

theorem reflectionMap_apply_rootVec (β : Fin Tag.D4.rank → ℤ) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) (rootVec Tag.D4 K β) =
      rootVec Tag.D4 K (permLattice reflection β) := by
  by_cases hβ : IsRoot Tag.D4 β
  · exact reflectionMap_rootVec K β hβ
  · have hβ' : ¬IsRoot Tag.D4 (permLattice reflection β) :=
      (isRoot_permLattice_iff reflection_cartan).not.2 hβ
    simp [rootVec, hβ, hβ']

private theorem end_ext_basis {τ : Tag} {f g : Module.End K (RootModule τ K)}
    (hh : ∀ j, f (hVec τ K j) = g (hVec τ K j))
    (hr : ∀ α, IsRoot τ α → f (rootVec τ K α) = g (rootVec τ K α)) : f = g := by
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rcases b with j | ⟨α, hα⟩
  · exact hh j
  · rw [← rootVec_eq_single hα]
    exact hr α hα

theorem reflectionMap_mul_xCoeff (i : Fin Tag.D4.rank) (k : ℕ) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) * xCoeff Tag.D4 K i k =
      xCoeff Tag.D4 K (reflection i) k * (reflectionMap K : Module.End K (RootModule Tag.D4 K)) := by
  refine end_ext_basis K (fun j => ?_) (fun α hα => ?_)
  · simp only [mul_apply_eq_comp, reflectionMap_hVec, xCoeff_hVec, reflection_cartan]
    split_ifs <;> simp [reflectionMap_hVec, reflectionMap_apply_rootVec, permLattice_single]
  · simp only [mul_apply_eq_comp, reflectionMap_apply_rootVec]
    by_cases h₁ : α = Pi.single i 1
    · subst h₁
      rw [permLattice_single, xCoeff_rootVec_single, xCoeff_rootVec_single]
      split_ifs <;> simp [reflectionMap_apply_rootVec, permLattice_single]
    by_cases h₂ : α = -Pi.single i 1
    · subst h₂
      rw [permLattice_neg_single, xCoeff_rootVec_neg_single, xCoeff_rootVec_neg_single]
      split_ifs <;> simp [reflectionMap_apply_rootVec, reflectionMap_hVec, permLattice_single,
        permLattice_neg_single]
    have hα' := hα.permLattice reflection_cartan
    have h₁' : permLattice reflection α ≠ Pi.single (reflection i) 1 := by
      rw [← permLattice_single]
      exact (permLattice_injective _).ne h₁
    have h₂' : permLattice reflection α ≠ -Pi.single (reflection i) 1 := by
      rw [← permLattice_neg_single]
      exact (permLattice_injective _).ne h₂
    rw [xCoeff_rootVec_of_ne i k hα h₁ h₂, xCoeff_rootVec_of_ne (reflection i) k hα' h₁' h₂',
      map_smul, reflectionMap_apply_rootVec, permLattice_add_smul_single,
      stringDown_permLattice reflection_cartan]

theorem reflectionMap_mul_yCoeff (i : Fin Tag.D4.rank) (k : ℕ) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) * yCoeff Tag.D4 K i k =
      yCoeff Tag.D4 K (reflection i) k * (reflectionMap K : Module.End K (RootModule Tag.D4 K)) := by
  refine end_ext_basis K (fun j => ?_) (fun α hα => ?_)
  · simp only [mul_apply_eq_comp, reflectionMap_hVec, yCoeff_hVec, reflection_cartan]
    split_ifs <;> simp [reflectionMap_hVec, reflectionMap_apply_rootVec, permLattice_neg_single]
  · simp only [mul_apply_eq_comp, reflectionMap_apply_rootVec]
    by_cases h₂ : α = -Pi.single i 1
    · subst h₂
      rw [permLattice_neg_single, yCoeff_rootVec_neg_single, yCoeff_rootVec_neg_single]
      split_ifs <;> simp [reflectionMap_apply_rootVec, permLattice_neg_single]
    by_cases h₁ : α = Pi.single i 1
    · subst h₁
      rw [permLattice_single, yCoeff_rootVec_single, yCoeff_rootVec_single]
      split_ifs <;> simp [reflectionMap_apply_rootVec, reflectionMap_hVec, permLattice_single,
        permLattice_neg_single]
    have hα' := hα.permLattice reflection_cartan
    have h₁' : permLattice reflection α ≠ Pi.single (reflection i) 1 := by
      rw [← permLattice_single]
      exact (permLattice_injective _).ne h₁
    have h₂' : permLattice reflection α ≠ -Pi.single (reflection i) 1 := by
      rw [← permLattice_neg_single]
      exact (permLattice_injective _).ne h₂
    rw [yCoeff_rootVec_of_ne i k hα h₁ h₂, yCoeff_rootVec_of_ne (reflection i) k hα' h₁' h₂',
      map_smul, reflectionMap_apply_rootVec, permLattice_sub_smul_single,
      stringUp_permLattice reflection_cartan]

theorem reflectionMap_mul_xOp (i : Fin Tag.D4.rank) (c : K) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) * xOp Tag.D4 K i c =
      xOp Tag.D4 K (reflection i) c * (reflectionMap K : Module.End K (RootModule Tag.D4 K)) := by
  rw [xOp_eq_sum_xCoeff, xOp_eq_sum_xCoeff, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, reflectionMap_mul_xCoeff]

theorem reflectionMap_mul_yOp (i : Fin Tag.D4.rank) (c : K) :
    (reflectionMap K : Module.End K (RootModule Tag.D4 K)) * yOp Tag.D4 K i c =
      yOp Tag.D4 K (reflection i) c * (reflectionMap K : Module.End K (RootModule Tag.D4 K)) := by
  rw [yOp_eq_sum_yCoeff, yOp_eq_sum_yCoeff, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, reflectionMap_mul_yCoeff]


theorem reflectionMap_x (i : Fin Tag.D4.rank) (c : K) :
    reflectionMap K * xUnit .D4 K i c * (reflectionMap K)⁻¹ =
      xUnit .D4 K (reflection i) c :=
  mul_inv_eq_iff_eq_mul.mpr (Units.ext (reflectionMap_mul_xOp K i c))

theorem reflectionMap_y (i : Fin Tag.D4.rank) (c : K) :
    reflectionMap K * yUnit .D4 K i c * (reflectionMap K)⁻¹ =
      yUnit .D4 K (reflection i) c :=
  mul_inv_eq_iff_eq_mul.mpr (Units.ext (reflectionMap_mul_yOp K i c))

theorem reflectionMap_normalizes :
    (adjointGroup .D4 K).map (MulAut.conj (reflectionMap K)).toMonoidHom =
      adjointGroup .D4 K := by
  rw [adjointGroup, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨v, ⟨i, c, h | h⟩, rfl⟩
    · have e : v = xUnit .D4 K i c := Units.ext h
      refine ⟨reflection i, c, Or.inl ?_⟩
      rw [e]
      exact congrArg Units.val (reflectionMap_x K i c)
    · have e : v = yUnit .D4 K i c := Units.ext h
      refine ⟨reflection i, c, Or.inr ?_⟩
      rw [e]
      exact congrArg Units.val (reflectionMap_y K i c)
  · rintro ⟨i, c, h | h⟩
    · refine ⟨xUnit .D4 K (reflection i) c, ⟨reflection i,c,Or.inl rfl⟩, ?_⟩
      exact ((reflectionMap_x K (reflection i) c).trans (by rw [reflection_sq])).trans
        (Units.ext h).symm
    · refine ⟨yUnit .D4 K (reflection i) c, ⟨reflection i,c,Or.inr rfl⟩, ?_⟩
      exact ((reflectionMap_y K (reflection i) c).trans (by rw [reflection_sq])).trans
        (Units.ext h).symm

end

end Doro.Imported.D4Lang
