import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The three-axis algebra of the cyclic family

See `research/directional_turns/cyclic.md`, §5. We work over the coefficient
ring itself, so the change of variables only needs a unit determinant.
The two states index the summands of `Fin 3 ⊕ Fin 3`.
-/

namespace Turns.CyclicAlgebra

open Matrix

abbrev Axis := Fin 3
abbrev Block (R : Type*) := Matrix Axis Axis R
abbrev Full (R : Type*) := Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) R

variable {R : Type*} [CommRing R]

/-- Unsigned off-diagonal turn matrix. -/
def H : Block R := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- Positive in the cyclic direction, negative in the opposite direction. -/
def K : Block R := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

theorem H_mul_H : (H : Block R) * H = (2 : R) • (1 : Block R) + H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_three, one_add_one_eq_two]

theorem K_mul_K : (K : Block R) * K = H - (2 : R) • (1 : Block R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, K, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem H_mul_K : (H : Block R) * K = -K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, K, Matrix.mul_apply, Fin.sum_univ_three]

theorem K_mul_H : (K : Block R) * H = -K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, K, Matrix.mul_apply, Fin.sum_univ_three]

/-- Same-state block, with reversal entry `c` and turn entry `x`. -/
def D (c x : R) : Block R := c • (1 : Block R) + x • H

/-- The six-parameter matrix after combining the two signs on each axis. -/
def M (c₁ x₁ u v c₂ x₂ : R) : Full R :=
  fromBlocks (D c₁ x₁) (u • K) (v • K) (D c₂ x₂)

private theorem same_state (c x u v d y : R) :
    D c x * D d y + (u • K) * (v • K) =
      D (c*d + 2*x*y - 2*u*v) (c*y + x*d + x*y + u*v) := by
  simp only [D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, H_mul_H, K_mul_K]
  module

private theorem change_state (c x u v d y : R) :
    D c x * (v • K) + (u • K) * D d y = ((c-x)*v + u*(d-y)) • K := by
  simp only [D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, H_mul_K, K_mul_H]
  module

theorem M_mul_M (a b u v c d e f p q g h : R) :
    M a b u v c d * M e f p q g h =
      M (a*e + 2*b*f - 2*u*q) (a*f + b*e + b*f + u*q)
        ((a-b)*p + u*(g-h)) ((c-d)*q + v*(e-f))
        (c*g + 2*d*h - 2*v*p) (c*h + d*g + d*h + v*p) := by
  unfold M
  rw [fromBlocks_multiply, same_state, change_state,
    add_comm ((v • K) * D e f), change_state,
    add_comm ((v • K) * (p • K)), same_state]

theorem M_add_M (a b u v c d e f p q g h : R) :
    M a b u v c d + M e f p q g h =
      M (a + e) (b + f) (u + p) (v + q) (c + g) (d + h) := by
  simp only [M, D, fromBlocks_add, add_smul, add_add_add_comm (a • (1 : Block R)) (b • H)
    (e • (1 : Block R)), add_add_add_comm (c • (1 : Block R)) (d • H) (g • (1 : Block R))]

theorem M_scalar (a : R) : M a 0 0 0 a 0 = algebraMap R (Full R) a := by
  rw [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
  simp [M, D]

/-- All matrices of the cyclic pattern form a unital subalgebra. -/
def pattern (R : Type*) [CommRing R] : Subalgebra R (Full R) where
  carrier := {A | ∃ a b u v c d, A = M a b u v c d}
  mul_mem' := by
    rintro _ _ ⟨a,b,u,v,c,d,rfl⟩ ⟨e,f,p,q,g,h,rfl⟩
    exact ⟨_,_,_,_,_,_, M_mul_M a b u v c d e f p q g h⟩
  add_mem' := by
    rintro _ _ ⟨a,b,u,v,c,d,rfl⟩ ⟨e,f,p,q,g,h,rfl⟩
    exact ⟨_,_,_,_,_,_, M_add_M a b u v c d e f p q g h⟩
  algebraMap_mem' := fun a => ⟨_,_,_,_,_,_, (M_scalar a).symm⟩

theorem M_mem (a b u v c d : R) : M a b u v c d ∈ pattern R :=
  ⟨_,_,_,_,_,_, rfl⟩

open Polynomial in
/-- Cayley–Hamilton keeps the inverse of a matrix with unit determinant
inside any coefficient subalgebra containing that matrix. -/
theorem inv_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra R (Matrix ι ι R)) {A : Matrix ι ι R}
    (hA : A ∈ S) (hu : IsUnit A.det) : A⁻¹ ∈ S := by
  have h₀ : IsUnit (A.charpoly.coeff 0) := by
    rw [det_eq_sign_charpoly_coeff] at hu
    exact (IsUnit.mul_iff.mp hu).2
  have heval : aeval A A.charpoly.divX ∈ S := by
    generalize A.charpoly.divX = p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hA n)
  have h := congrArg (aeval A) (divX_mul_X_add A.charpoly)
  rw [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.aeval_self_charpoly] at h
  have h' := congrArg (fun B => B * A⁻¹) h
  simp only [add_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hu, Matrix.smul_mul,
    Matrix.one_mul, Matrix.zero_mul] at h'
  have hx : A.charpoly.coeff 0 • A⁻¹ ∈ S := by
    rw [eq_neg_of_add_eq_zero_right h']
    exact S.neg_mem heval
  simpa only [smul_smul, h₀.val_inv_mul, one_smul] using S.smul_mem hx (↑h₀.unit⁻¹ : R)

/-- The constant block `U₀`, with `h₀ = 2/(1-δ)` in the application. -/
def U₀ (h₀ : R) : Full R := fromBlocks (-1) 0 0 (h₀ • (1 : Block R))

theorem U₀_mem (h₀ : R) : U₀ h₀ ∈ pattern R := by
  have hm : U₀ h₀ = M (-1) 0 0 0 h₀ 0 := by simp [U₀, M, D]
  rw [hm]
  exact M_mem ..

/-- Fractional change of variables `A ↦ A (1 - U A)⁻¹`. -/
noncomputable def transform (U A : Full R) : Full R := A * (1 - U * A)⁻¹

theorem transform_mem {U A : Full R} (hU : U ∈ pattern R) (hA : A ∈ pattern R)
    (hu : IsUnit (1 - U * A).det) : transform U A ∈ pattern R :=
  (pattern R).mul_mem hA (inv_mem _ ((pattern R).sub_mem (pattern R).one_mem
    ((pattern R).mul_mem hU hA)) hu)

theorem transform_M (h₀ c₁ x₁ u v c₂ x₂ : R)
    (hu : IsUnit (1 - U₀ h₀ * M c₁ x₁ u v c₂ x₂).det) :
    ∃ α γ ξ η u₃ u₄, transform (U₀ h₀) (M c₁ x₁ u v c₂ x₂) = M α γ ξ η u₃ u₄ :=
  transform_mem (U₀_mem h₀) (M_mem ..) hu

section Change
variable {U A : Full R} (hu : IsUnit (1 - U * A).det)
include hu

theorem transform_mul : transform U A * (1 - U * A) = A :=
  Matrix.nonsing_inv_mul_cancel_right _ _ hu

theorem mul_transform : (1 - A * U) * transform U A = A := by
  unfold transform
  calc
    _ = A * (1 - U * A) * (1 - U * A)⁻¹ := by noncomm_ring
    _ = A := Matrix.mul_nonsing_inv_cancel_right _ _ hu

theorem one_add_mul_transform : 1 + U * transform U A = (1 - U * A)⁻¹ := by
  unfold transform
  have h := Matrix.mul_nonsing_inv _ hu
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h
  exact (sub_eq_iff_eq_add.mp h).symm

theorem transform_inverse : transform U A * (1 + U * transform U A)⁻¹ = A := by
  rw [one_add_mul_transform hu, Matrix.nonsing_inv_nonsing_inv _ hu, transform_mul hu]

/-- Factor off the constant determinant before expanding the logarithm.
Take `U = U₀ h₀` and `B = diag(G,V)` in the one-active-label case. -/
theorem det_factor (B : Full R) :
    (1 - (U + B) * A).det = (1 - B * transform U A).det * (1 - U * A).det := by
  rw [← det_mul, sub_mul (1 : Full R) (B * _), Matrix.one_mul,
    Matrix.mul_assoc B, transform_mul hu, add_mul, sub_add_eq_sub_sub]

end Change

section Small

open IsLocalRing

/-- In a local coefficient ring, small parameters lie in the maximal ideal. -/
def Small [IsLocalRing R] (a b u v c d : R) : Prop :=
  a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧ u ∈ maximalIdeal R ∧
  v ∈ maximalIdeal R ∧ c ∈ maximalIdeal R ∧ d ∈ maximalIdeal R

variable [IsLocalRing R]

theorem small_iff (a b u v c d : R) :
    Small a b u v c d ↔ (residue R).mapMatrix (M a b u v c d) = 0 := by
  simp only [Small, ← residue_eq_zero_iff]
  constructor
  · rintro ⟨ha, hb, hu, hv, hc, hd⟩
    ext (i | i) (j | j) <;> simp [RingHom.mapMatrix_apply, M, D, ha, hb, hu, hv, hc, hd]
  · intro h
    have hz (i j : Axis ⊕ Axis) : residue R (M a b u v c d i j) = 0 :=
      congrArg (fun A : Full (ResidueField R) => A i j) h
    simpa [M, D, H, K] using
      And.intro (hz (.inl 0) (.inl 0)) (And.intro (hz (.inl 0) (.inl 1))
        (And.intro (hz (.inl 0) (.inr 1)) (And.intro (hz (.inr 0) (.inl 1))
          (And.intro (hz (.inr 0) (.inr 0)) (hz (.inr 0) (.inr 1))))))

theorem Small.unit_det {a b u v c d : R} (h : Small a b u v c d) (U : Full R) :
    IsUnit (1 - U * M a b u v c d).det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, map_sub, map_one, map_mul,
    (small_iff ..).mp h, Matrix.mul_zero, sub_zero, det_one]
  exact one_ne_zero

/-- The six transformed parameters are again small. Applying the result
with the negative of the constant matrix also covers the inverse change. -/
theorem Small.transform {a b u v c d : R} (h : Small a b u v c d)
    {U : Full R} (hU : U ∈ pattern R) :
    ∃ α γ ξ η u₃ u₄, transform U (M a b u v c d) = M α γ ξ η u₃ u₄ ∧
      Small α γ ξ η u₃ u₄ := by
  obtain ⟨α, γ, ξ, η, u₃, u₄, ht⟩ := transform_mem hU (M_mem a b u v c d) (h.unit_det U)
  refine ⟨α, γ, ξ, η, u₃, u₄, ht, (small_iff ..).mpr ?_⟩
  rw [← ht, Turns.CyclicAlgebra.transform, map_mul, (small_iff ..).mp h, Matrix.zero_mul]

end Small

section Schur

@[simp] theorem H_diag (j : Axis) : (H : Block R) j j = 0 := by
  fin_cases j <;> rfl

@[simp] theorem K_diag (j : Axis) : (K : Block R) j j = 0 := by
  fin_cases j <;> rfl

/-- Going out on one off-diagonal turn and back on the other costs a minus sign. -/
theorem K_return {j h : Axis} (hne : j ≠ h) : (K : Block R) j h * K h j = -1 := by
  fin_cases j <;> fin_cases h <;> simp_all [K]

@[simp] theorem D_diag (c x : R) (j : Axis) : D c x j j = c := by
  simp [D]

/-- Diagonal weights of the active and slow labels. -/
def weights (G V : Axis → R) : Full R := fromBlocks (diagonal G) 0 0 (diagonal V)

/-- Retain the active label on axis `j` and all three slow labels. -/
def restrictAxis (j : Axis) (A : Full R) : Matrix (Fin 1 ⊕ Axis) (Fin 1 ⊕ Axis) R :=
  A.submatrix (Sum.map (fun _ => j) id) (Sum.map (fun _ => j) id)

private theorem restrictAxis_eq (j : Axis) (G V : Axis → R) (α γ ξ η : R) :
    restrictAxis j (1 - weights G V * M α γ ξ η 0 0) =
      fromBlocks (of fun _ _ => 1 - G j * α)
        (of fun _ h => -(G j * (ξ * K j h)))
        (of fun h _ => -(V h * (η * K h j))) 1 := by
  unfold restrictAxis weights M
  rw [fromBlocks_multiply]
  have hzero : D (0 : R) 0 = 0 := by simp [D]
  ext a b
  cases a <;> cases b <;>
    simp [hzero, diagonal_mul, Matrix.one_apply, mul_left_comm]

/-- The leading single-axis Schur complement. At `δ = 0`, one substitutes
`V h = Z h - 2`. The same-state off-diagonal coefficient `γ` drops out. -/
theorem det_restrictAxis (j : Axis) (G V : Axis → R) (α γ ξ η : R) :
    (restrictAxis j (1 - weights G V * M α γ ξ η 0 0)).det =
      1 - G j * (α + (-(ξ * η)) * ∑ h ∈ Finset.univ.erase j, V h) := by
  rw [restrictAxis_eq, det_fromBlocks_one₂₂, det_fin_one, Matrix.sub_apply,
    Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [of_apply, K_diag, mul_zero, neg_zero, add_zero]
  rw [mul_add, ← mul_assoc, Finset.mul_sum, sub_add_eq_sub_sub]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  have hsign : (K : Block R) j h * K h j = -1 := K_return (Finset.mem_erase.mp hh).1.symm
  calc
    _ = G j * (ξ * η) * V h * (K j h * K h j) := by ring
    _ = _ := by rw [hsign]; ring

end Schur

section Endpoint

theorem row_vanish_iff (a b u v c d : R) :
    (∀ i j, M a b u v c d (.inl i) j = 0) ↔ a = 0 ∧ b = 0 ∧ u = 0 := by
  constructor
  · intro h
    simpa [M, D, H, K] using
      And.intro (h 0 (.inl 0)) (And.intro (h 0 (.inl 1)) (h 0 (.inr 1)))
  · rintro ⟨rfl, rfl, rfl⟩ i (j | j) <;> simp [M, D]

theorem col_vanish_iff (a b u v c d : R) :
    (∀ i j, M a b u v c d i (.inl j) = 0) ↔ a = 0 ∧ b = 0 ∧ v = 0 := by
  constructor
  · intro h
    simpa [M, D, H, K] using
      And.intro (h (.inl 0) 0) (And.intro (h (.inl 0) 1) (h (.inr 0) 1))
  · rintro ⟨rfl, rfl, rfl⟩ (i | i) j <;> simp [M, D]

/-- A zero first block row or column of the transformed matrix gives
the same vanishing for the original matrix. This argument does not
require either off-diagonal entry to be invertible. -/
theorem triangular [NoZeroDivisors R] {U : Full R} {c₁ x₁ u v c₂ x₂ α γ ξ η u₃ u₄ : R}
    (hu : IsUnit (1 - U * M c₁ x₁ u v c₂ x₂).det)
    (ht : transform U (M c₁ x₁ u v c₂ x₂) = M α γ ξ η u₃ u₄)
    (hα : α = 0) (hγ : γ = 0) (hξη : ξ * η = 0) :
    c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 := by
  rcases mul_eq_zero.mp hξη with hξ | hη
  · have hr := (row_vanish_iff α γ ξ η u₃ u₄).mpr ⟨hα, hγ, hξ⟩
    have h : ∀ i j, M c₁ x₁ u v c₂ x₂ (.inl i) j = 0 := by
      intro i j
      rw [← transform_mul hu, ht, Matrix.mul_apply]
      simp [hr]
    obtain ⟨hc, hx, ho⟩ := (row_vanish_iff ..).mp h
    exact ⟨hc, hx, by rw [ho, zero_mul]⟩
  · have hc := (col_vanish_iff α γ ξ η u₃ u₄).mpr ⟨hα, hγ, hη⟩
    have h : ∀ i j, M c₁ x₁ u v c₂ x₂ i (.inl j) = 0 := by
      intro i j
      rw [← mul_transform hu, ht, Matrix.mul_apply]
      simp [hc]
    obtain ⟨ha, hx, ho⟩ := (col_vanish_iff ..).mp h
    exact ⟨ha, hx, by rw [ho, mul_zero]⟩

/-- At a match the order-two condition also kills the second reversal. -/
theorem scalar_endpoint [NoZeroDivisors R] {U : Full R} {c₁ x₁ u v c₂ x₂ α γ ξ η u₃ u₄ : R}
    (hu : IsUnit (1 - U * M c₁ x₁ u v c₂ x₂).det)
    (ht : transform U (M c₁ x₁ u v c₂ x₂) = M α γ ξ η u₃ u₄)
    (hα : α = 0) (hγ : γ = 0) (hξη : ξ * η = 0) (h₂ : c₁ ^ 2 + c₂ ^ 2 = 0) :
    c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 ∧ c₂ = 0 := by
  obtain ⟨hc, hx, huv⟩ := triangular hu ht hα hγ hξη
  exact ⟨hc, hx, huv, by simpa [hc] using h₂⟩

end Endpoint
end Turns.CyclicAlgebra
