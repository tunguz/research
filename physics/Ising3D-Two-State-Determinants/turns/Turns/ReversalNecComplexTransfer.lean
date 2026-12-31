import Turns.ReversalPolesInputs
import Turns.WalkSpecialization

/-!
# Specialization with control of the original uniform blocks

Every walk equation is polynomial in the twelve entries of A, B, D.
We specialize a point with all these equations at once, preserving the
zero status of any specified finite family of entry polynomials.
Here a zero is preserved by ordinary specialization and a nonzero by
adjoining its inverse. In particular the matrices of the original
solution need not have algebraic entries.
-/

noncomputable section
namespace Turns.Reversal.Poles.UniformPoint
open Walk MvPolynomial

abbrev Entry := Fin 3 × Fin 2 × Fin 2
abbrev Form := MvPolynomial Entry ℚ

/-- A, B, D give respectively the straight, turning and reversal blocks. -/
def point {R : Type*} (A B D : Mat R) (e : Entry) : R :=
  ![A,B,D] e.1 e.2.1 e.2.2

def block {R : Type*} (x : Entry → R) (j : Fin 3) : Mat R :=
  Matrix.of fun a b => x (j,a,b)

variable {F : Type*} [Field F] [CharZero F]

theorem point_block {R : Type*} (x : Entry → R) :
    point (block x 0) (block x 1) (block x 2) = x := by
  funext ⟨j,a,b⟩
  fin_cases j <;> rfl

def polynomialRule : Blocks Form :=
  rule (block X 0) (block X 2) fun _ _ => block X 1

theorem eval_block (x : Entry → F) (j : Fin 3) :
    (block (X : Entry → Form) j).map (aeval x) = block x j := by
  ext a b
  exact aeval_X x (j,a,b)

theorem eval_rule (x : Entry → F) :
    mapBlocks (aeval x) polynomialRule =
      ruleOf (block x 0) (block x 1) (block x 2) := by
  rw [polynomialRule, map_rule, eval_block, eval_block]
  unfold ruleOf
  refine congrArg (rule (block x 0) (block x 2)) ?_
  funext u v
  exact eval_block x 1

theorem matches_equations (x : Entry → F) (f : ℕ → ℚ) (q : ℚ) :
    Matches f (algebraMap ℚ F q) (ruleOf (block x 0) (block x 1) (block x 2)) ↔
      ∀ n, aeval x (matchEquation f (C q) polynomialRule n) = 0 := by
  rw [← matches_iff_aeval, aeval_C, eval_rule]

/-- Keep all equations and the vanishing pattern of the auxiliary forms.
There is no restriction on how many equations the original match imposes. -/
theorem specialize (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {f : ℕ → ℚ} {q : ℚ} {A B D : Mat F}
    (h : Matches f (algebraMap ℚ F q) (ruleOf A B D))
    {ι : Type*} [Finite ι] (g : ι → Form) :
    ∃ A' B' D' : Mat K, Matches f (algebraMap ℚ K q) (ruleOf A' B' D') ∧
      ∀ i, aeval (point A B D) (g i) = 0 ↔ aeval (point A' B' D') (g i) = 0 := by
  let x := point A B D
  let J := {i : ι // aeval x (g i) ≠ 0}
  obtain ⟨y,hy,hn⟩ := Specialization.exists_specialization_avoiding K
    (fun j : J => g j.val) x (fun j => j.property)
  refine ⟨block y 0, block y 1, block y 2, ?_, ?_⟩
  · apply (matches_equations y f q).mpr
    exact fun n => hy _ ((matches_equations x f q).mp h n)
  · rw [point_block]
    intro i
    exact ⟨hy _, fun h₀ => Classical.byContradiction fun h₁ => hn ⟨i,h₁⟩ h₀⟩

/-- The five basic tests and three further tests detecting noncommutation
and the eigenvalue type of the straight block. -/
def tests {R : Type*} [CommRing R] (A D : Mat R) : Fin 8 → R :=
  ![D.trace, D.det, A.trace, (A-D).trace, (A-D).trace^2 - 4*(A-D).det,
    (A*D - D*A).det, A.trace^2 - 4*A.det, (A*D).trace]

def testForms : Fin 8 → Form := tests (block X 0) (block X 2)

theorem eval_testForms (A B D : Mat F) (i : Fin 8) :
    aeval (point A B D) (testForms i) = tests A D i := by
  fin_cases i <;> simp [testForms, tests, Matrix.trace, Matrix.mul_apply, Matrix.det_fin_two,
    Fin.sum_univ_two, block, point]

theorem specialize_tests (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {f : ℕ → ℚ} {q : ℚ} {A B D : Mat F}
    (h : Matches f (algebraMap ℚ F q) (ruleOf A B D)) :
    ∃ A' B' D' : Mat K, Matches f (algebraMap ℚ K q) (ruleOf A' B' D') ∧
      ∀ i : Fin 8, tests A D i = 0 ↔ tests A' D' i = 0 := by
  obtain ⟨A',B',D',h',hs⟩ := specialize K h testForms
  exact ⟨A',B',D',h',fun i => by simpa only [eval_testForms] using hs i⟩

end Turns.Reversal.Poles.UniformPoint

namespace Turns.Reversal.Poles
open Walk
variable {F : Type*} [Field F] [CharZero F]

/-- A repeated root is genuine in the presence of the commutator test.
Subtracting the half trace leaves a nonzero square-zero matrix. -/
theorem genuine_repetition {A D : Mat F}
    (h : (A-D).trace^2 = 4*(A-D).det) (hc : (A*D-D*A).det ≠ 0) :
    let N := A-D - ((A-D).trace/2) • (1 : Mat F)
    N ≠ 0 ∧ N^2 = 0 := by
  have hn (E : Mat F) (he : E.trace^2 = 4*E.det) :
      (E - (E.trace/2) • (1 : Mat F))^2 = 0 := by
    simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] at he
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination he / 4
    · ring
    · ring
    · linear_combination he / 4
  refine ⟨?_, hn _ h⟩
  intro hzero
  have hE : A-D = ((A-D).trace/2) • (1 : Mat F) := sub_eq_zero.mp hzero
  have ht : (A-D)*D - D*(A-D) = 0 := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  rw [sub_mul, mul_sub, sub_sub_sub_cancel_right] at ht
  apply hc
  rw [ht]
  simp

end Turns.Reversal.Poles
