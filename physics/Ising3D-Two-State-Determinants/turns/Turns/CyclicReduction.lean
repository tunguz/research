import Turns.CyclicAlgebra
import Turns.CyclicRays
import Turns.LeadingTrace
import Turns.GaugePermutation

/-!
# One active straight label in the cyclic family

The ray compression and the change of variables give an identity for the
original twelve-dimensional determinant. In the other direction the three
leading-coefficient hypotheses in `Turns.Leading` imply a decomposition into
straight factors and a scalar nonbacktracking determinant.
-/

namespace Turns.CyclicReduction

open Matrix CyclicAlgebra CyclicRays

section Field

variable {F : Type*} [Field F]

/-- The full factorization, including the constant determinant removed before
taking the trace expansion. -/
theorem det_transformed (t δ : F) (z : Axis → F) (A : Full F)
    (hz : ∀ i, z i ≠ 0) (hδ : δ ≠ 1)
    (h₁ : ∀ i, denom 1 (Z t (z i)) (t ^ 2) ≠ 0)
    (h₂ : ∀ i, denom δ (Z t (z i)) (t ^ 2) ≠ 0)
    (hu : IsUnit (1 - U₀ (2 / (1 - δ)) * A).det) :
    det (1 - diagonal (weight t z) * transfer (straight δ) A) =
      ((∏ i, denom 1 (Z t (z i)) (t ^ 2)) * (∏ i, denom δ (Z t (z i)) (t ^ 2))) *
        (det (1 - weights (fun i => G (Z t (z i)) (t ^ 2))
            (fun i => V δ (Z t (z i)) (t ^ 2)) * transform (U₀ (2 / (1 - δ))) A) *
          det (1 - U₀ (2 / (1 - δ)) * A)) := by
  rw [det_two_states t δ z A hz h₁ h₂, runs_eq δ _ _ hδ h₁ h₂, ← det_factor hu]
  rfl

/-- At δ = 0 the single-axis Schur complement is affine in the two
transverse phase sums. -/
theorem leading_det (j : Axis) (z : Axis → F) (X α γ ξ η : F) :
    det (restrictAxis j (1 - weights (fun i => G (z i) X) (fun i => V 0 (z i) X) *
      M α γ ξ η 0 0)) =
      1 - G (z j) X * (α + (-(ξ * η)) * ∑ h ∈ Finset.univ.erase j, (z h - 2)) := by
  simp only [det_restrictAxis, V_zero]

abbrev Ray := Axis × Bool

/-- Both states use the same ray weight. -/
def liftWeight (w : Ray → F) (r : (Axis ⊕ Axis) × Bool) : F :=
  w (Sum.elim id id r.1, r.2)

/-- Scalar transition matrix with straight weight `b`, common perpendicular
weight `y`, and zero weight for a reversal. -/
def nonbacktracking (b y : F) : Matrix Ray Ray F :=
  of fun i j => if i = j then b else if i.1 = j.1 then 0 else y

private def cross (w : Ray → F) (u : F) : Matrix Ray Ray F :=
  of fun i j => -(w i * (u * K i.1 j.1))

private theorem H_apply (i j : Axis) : (H : Block F) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [H]

/-- Translate the ray-first order used by `Walk.symbol` into the state-first
order in `CyclicRays.transfer`. -/
def stateIndex : Walk.State ≃ (Axis ⊕ Axis) × Bool where
  toFun := fun p => (if p.2 = 0 then .inl p.1.1 else .inr p.1.1, p.1.2)
  invFun := fun p => ((Sum.elim id id p.1, p.2), Sum.elim (fun _ => 0) (fun _ => 1) p.1)
  left_inv := by
    rintro ⟨⟨i,s⟩,l⟩
    fin_cases l <;> rfl
  right_inv := by
    rintro ⟨i | i, s⟩ <;> rfl

private theorem K_apply (i j : Axis) :
    (K : Block F) i j = if i = j then 0 else if j = i + 1 then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [K]

/-- In the normalized cyclic model the straight block minus the reversal
block is `diag(1, δ)`. -/
def cyclicRule (δ c₁ x₁ u v c₂ x₂ : F) : Walk.Blocks F :=
  Walk.rule !![1 + c₁,0;0,δ + c₂] !![c₁,0;0,c₂]
    (Walk.cyclicTurns !![x₁,u;v,x₂] !![x₁,-u;-v,x₂])

/-- The twelve-dimensional transfer used in the determinant reduction
agrees entry by entry with the two-state cyclic rule. -/
theorem transfer_cyclic (δ c₁ x₁ u v c₂ x₂ : F) (r s : Ray) (l m : Fin 2) :
    transfer (straight δ) (M c₁ x₁ u v c₂ x₂) (stateIndex (r,l)) (stateIndex (s,m)) =
      cyclicRule δ c₁ x₁ u v c₂ x₂ r s l m := by
  rcases r with ⟨i,p⟩
  rcases s with ⟨j,q⟩
  by_cases h : i = j
  · subst j
    cases p <;> cases q <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, straight, M, stateIndex, cyclicRule, Walk.rule, Walk.rev]
  · by_cases h' : j = i + 1 <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, straight, M, D, H_apply, K_apply, stateIndex,
        cyclicRule, Walk.rule, Walk.rev, Walk.cyclicTurns, h, h']

/-- Weighted determinant in the indexing of `Walk.symbol`. -/
def signedDet (w : Ray → F) (T : Walk.Blocks F) : F :=
  det (1 - of fun i j : Walk.State => w i.1 * T i.1 j.1 i.2 j.2)

theorem signedDet_cyclic (w : Ray → F) (δ c₁ x₁ u v c₂ x₂ : F) :
    signedDet w (cyclicRule δ c₁ x₁ u v c₂ x₂) =
    det (1 - diagonal (liftWeight w) * transfer (straight δ) (M c₁ x₁ u v c₂ x₂)) := by
  rw [← det_submatrix_equiv_self stateIndex]
  unfold signedDet
  congr 1
  ext ⟨r,l⟩ ⟨s,m⟩
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul,
    transfer_cyclic, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases l <;> rfl

/-- The full factorization starting from the normalized cyclic rule, in the
ray order of the walk model and with phase weights `t zᵢ`, `t / zᵢ`. -/
theorem signedDet_factorization (t δ c₁ x₁ u v c₂ x₂ : F) (z : Axis → F)
    (hz : ∀ i, z i ≠ 0) (hδ : δ ≠ 1)
    (h₁ : ∀ i, denom 1 (Z t (z i)) (t ^ 2) ≠ 0)
    (h₂ : ∀ i, denom δ (Z t (z i)) (t ^ 2) ≠ 0)
    (hu : IsUnit (1 - U₀ (2 / (1 - δ)) * M c₁ x₁ u v c₂ x₂).det) :
    signedDet (fun r => t * (if r.2 then z r.1 else (z r.1)⁻¹)) (cyclicRule δ c₁ x₁ u v c₂ x₂) =
      ((∏ i, denom 1 (Z t (z i)) (t ^ 2)) * (∏ i, denom δ (Z t (z i)) (t ^ 2))) *
        (det (1 - weights (fun i => G (Z t (z i)) (t ^ 2)) (fun i => V δ (Z t (z i)) (t ^ 2)) *
            transform (U₀ (2 / (1 - δ))) (M c₁ x₁ u v c₂ x₂)) *
          det (1 - U₀ (2 / (1 - δ)) * M c₁ x₁ u v c₂ x₂)) := by
  have hw : liftWeight (fun r => t * (if r.2 then z r.1 else (z r.1)⁻¹)) = weight t z := by
    funext p
    rcases p with ⟨i | i, s⟩ <;> rfl
  rw [signedDet_cyclic, hw, det_transformed t δ z _ hz hδ h₁ h₂ hu]

private theorem reindex_endpoint (w : Ray → F) (δ u v y : F) :
    let e := (Equiv.sumProdDistrib Axis Axis Bool).symm
    (1 - diagonal (liftWeight w) * transfer (straight δ) (M 0 0 u v 0 y)).submatrix e e =
      fromBlocks (diagonal fun i => 1 - w i) (cross w u) (cross w v)
        (1 - diagonal w * nonbacktracking δ y) := by
  dsimp only
  ext (⟨i, s⟩ | ⟨i, s⟩) (⟨j, t⟩ | ⟨j, t⟩) <;>
    simp [Equiv.sumProdDistrib, liftWeight, straight, transfer, cross, nonbacktracking,
      M, D, diagonal_mul, Matrix.one_apply, diagonal_apply, H_apply] <;>
    split_ifs <;> simp_all

/-- When `uv=0` and both reversal entries and the first diagonal turn
vanish, block triangularity splits off the six straight factors. This
identity uses the original signed rays and does not require any of the
straight factors to be nonzero. -/
theorem det_endpoint (w : Ray → F) (δ u v y : F) (h : u * v = 0) :
    det (1 - diagonal (liftWeight w) * transfer (straight δ) (M 0 0 u v 0 y)) =
      (∏ i, (1 - w i)) * det (1 - diagonal w * nonbacktracking δ y) := by
  rw [← det_submatrix_equiv_self (Equiv.sumProdDistrib Axis Axis Bool).symm,
    reindex_endpoint]
  have hzero : cross w 0 = 0 := by ext; simp [cross]
  rcases mul_eq_zero.mp h with rfl | rfl
  · rw [hzero, det_fromBlocks_zero₁₂, det_diagonal]
  · rw [hzero, det_fromBlocks_zero₂₁, det_diagonal]

end Field

open Leading

/-- The vanishing of the three principal coefficients gives the scalar
determinant in the indexing of `Walk.symbol`. The grouped trace expansion
and the support bounds are hypotheses in `PrincipalParts`. -/
theorem det_of_leading {F : Type*} [NormedField F] [IsUltrametricDist F]
    (w : Ray → F) {x : Parameters F} {P : ℕ → F} {c₁ x₁ u v c₂ x₂ : F}
    (hu : IsUnit (1 - U₀ (2 / (1 - x.δ)) * M c₁ x₁ u v c₂ x₂).det)
    (ht : transform (U₀ (2 / (1 - x.δ))) (M c₁ x₁ u v c₂ x₂) = x.block)
    (hrev : c₁ ^ 2 + c₂ ^ 2 = 0)
    (h : PrincipalParts x P) (h₃ : ‖(3 : F)‖ < 1) (hx : x.Small)
    (h₁ : P 1 = 0) (h₂ : P 2 = 0) (h₈ : P 8 = 0) :
    signedDet w (cyclicRule x.δ c₁ x₁ u v c₂ x₂) =
      (∏ i, (1 - w i)) * det (1 - diagonal w * nonbacktracking x.δ x₂) := by
  obtain ⟨hc, hx₁, huv, hd⟩ := h.scalar_endpoint hu ht hrev h₃ hx h₁ h₂ h₈
  rw [signedDet_cyclic, hc, hx₁, hd]
  exact det_endpoint w x.δ u v x₂ huv

end Turns.CyclicReduction
