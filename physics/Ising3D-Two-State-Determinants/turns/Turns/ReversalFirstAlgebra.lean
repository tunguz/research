import Turns.CyclicReduction
import Turns.ReversalFirstParameters
import Mathlib.Tactic.LinearCombination

/-! # Couplings after extracting opposite rays at the first pole -/

noncomputable section
namespace Turns.ReversalFirst
open Matrix CyclicAlgebra

section Algebra
variable {R : Type*} [CommRing R]

def couple (C B : Walk.Mat R) : Full R :=
  fromBlocks (D (C 0 0) (B 0 0)) (D (C 0 1) (B 0 1))
    (D (C 1 0) (B 1 0)) (D (C 1 1) (B 1 1))

theorem H_apply (i j : Axis) : (H : Block R) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [H]

theorem D_apply (a b : R) (i j : Axis) : D a b i j = if i = j then a else b := by
  simp [D, H_apply, Matrix.one_apply]
  split <;> simp

theorem D_transpose (a b : R) : (D a b)ᵀ = D a b := by
  ext i j
  simp only [transpose_apply, D_apply, eq_comm (a := i)]

@[simp] theorem couple_transpose (C B : Walk.Mat R) :
    (couple C B)ᵀ = couple Cᵀ Bᵀ := by
  simp only [couple, fromBlocks_transpose, transpose_apply, D_transpose]

theorem U₀_transpose (h : R) : (U₀ h)ᵀ = U₀ h := by
  simp [U₀, fromBlocks_transpose]

private theorem D_mul (a b c d : R) :
    D a b * D c d = D (a*c + 2*b*d) (a*d + b*c + b*d) := by
  simp only [D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, H_mul_H]
  module

private theorem D_add (a b c d : R) : D a b + D c d = D (a+c) (b+d) := by
  simp only [D, add_smul]; abel

theorem couple_mul (C B E A : Walk.Mat R) :
    couple C B * couple E A = couple (C*E + 2 • (B*A)) (C*A + B*E + B*A) := by
  rw [couple, couple, fromBlocks_multiply, couple]
  simp only [D_mul, D_add, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    two_smul]
  congr 1 <;> congr 1 <;> ring

theorem couple_add (C B E A : Walk.Mat R) :
    couple C B + couple E A = couple (C+E) (B+A) := by
  simp only [couple, fromBlocks_add, D_add, Matrix.add_apply]

theorem couple_scalar (x : R) :
    couple (x • 1) 0 = algebraMap R (Full R) x := by
  rw [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
  simp [couple, D]

def pattern (R : Type*) [CommRing R] : Subalgebra R (Full R) where
  carrier := {A | ∃ C B, A = couple C B}
  mul_mem' := by
    rintro _ _ ⟨C,B,rfl⟩ ⟨E,A,rfl⟩
    exact ⟨_,_,couple_mul C B E A⟩
  add_mem' := by
    rintro _ _ ⟨C,B,rfl⟩ ⟨E,A,rfl⟩
    exact ⟨_,_,couple_add C B E A⟩
  algebraMap_mem' := fun a => ⟨_,_,(couple_scalar a).symm⟩

theorem transform_couple (C B : Walk.Mat R) (h : R)
    (hu : IsUnit (1 - U₀ h * couple C B).det) :
    ∃ C' B', transform (U₀ h) (couple C B) = couple C' B' := by
  have hU : U₀ h ∈ pattern R := by
    refine ⟨!![-1,0;0,h], 0, ?_⟩
    simp [couple, D, U₀]
  have hM : couple C B ∈ pattern R := ⟨_,_,rfl⟩
  exact (pattern R).mul_mem hM (inv_mem _ ((pattern R).sub_mem (pattern R).one_mem
    ((pattern R).mul_mem hU hM)) hu)

/-- Common left eigenvector for the shared chart. -/
def Shared (A B C : Walk.Mat R) : Prop :=
  ∃ l : R, ![1,l] ᵥ* (A + C) = ![1,l] ∧ ![1,l] ᵥ* B = 0

/-- Read the upper block row of the right resolvent equation. -/
theorem first_row {A B C J L : Walk.Mat R} {δ h : R}
    (hK : A - C = !![1,0;0,δ]) (hh : h * (1 - δ) = 2)
    (he : couple J L * (1 - U₀ h * couple C B) = couple C B)
    (ha : J 0 0 = 0) (hg : L 0 0 = 0) (hx : L 0 1 = 0) : Shared A B C := by
  have hzero : D (0 : R) 0 = 0 := by simp [D]
  have hscalar (a : R) : D a 0 = a • 1 := by simp [D]
  simp only [couple, U₀, mul_sub, Matrix.mul_one, fromBlocks_multiply,
    ha, hg, hx, hzero, hscalar, Matrix.zero_mul, zero_add, add_zero,
    Matrix.smul_mul, Matrix.one_mul] at he
  have e (j : Axis ⊕ Axis) := congrArg (fun M : Full R => M (.inl 0) j) he
  have e₁ := e (.inl 0)
  have e₂ := e (.inl 1)
  have e₃ := e (.inr 0)
  have e₄ := e (.inr 1)
  simp [Matrix.sub_apply, D_apply] at e₁ e₂ e₃ e₄
  refine ⟨J 0 1 * h, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp hK]
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination -2 * e₁
    · linear_combination -2 * e₃ - J 0 1 * hh
  · ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination -e₂
    · linear_combination -e₄

/-- Either order of the two off-diagonal labels gives the shared chart,
after simultaneous transposition if necessary. -/
theorem shared_of_product {A B C J L : Walk.Mat R} {δ h : R} [IsDomain R]
    (hK : A - C = !![1,0;0,δ]) (hh : h * (1 - δ) = 2)
    (hu : IsUnit (1 - U₀ h * couple C B).det)
    (ht : transform (U₀ h) (couple C B) = couple J L)
    (ha : J 0 0 = 0) (hg : L 0 0 = 0) (hp : L 0 1 * L 1 0 = 0) :
    Shared A B C ∨ Shared Aᵀ Bᵀ Cᵀ := by
  rcases mul_eq_zero.mp hp with hx | hy
  · have he := transform_mul hu
    rw [ht] at he
    exact .inl (first_row hK hh he ha hg hx)
  · have he := mul_transform hu
    rw [ht] at he
    have he' := congrArg Matrix.transpose he
    simp only [transpose_mul, couple_transpose, transpose_sub, transpose_one, U₀_transpose] at he'
    have hKt : Aᵀ - Cᵀ = !![1,0;0,δ] := by
      rw [← transpose_sub, hK]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact .inr (first_row hKt hh he' ha hg hy)

end Algebra
end Turns.ReversalFirst
