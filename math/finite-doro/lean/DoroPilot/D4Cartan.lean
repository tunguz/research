import DoroPilot.D4Vectors

/-!
# Cartan matrix of the pinned root transformations

In hyperbolic coordinates the first four vector weights are the standard orthonormal
basis and the last four are their negatives. Each root generator `step i j` has weight
`weight i - weight j`. Its second off-diagonal entry has the same weight.
-/

namespace Doro.D4

/-- Weights of the eight vector coordinates under the diagonal split torus. -/
def vectorWeight (i : Fin 8) (k : Fin 4) : ℤ :=
  if i.val % 4 = k.val then (if i.val < 4 then 1 else -1) else 0

/-- The value of the coordinate character on a diagonal split-torus element. -/
def diagonalEntry {F : Type*} [Field F] (d : Fin 4 → Fˣ) (i : Fin 8) : Fˣ :=
  ∏ k, d k ^ vectorWeight i k

private theorem diagonalEntry_mate {F : Type*} [Field F] (d : Fin 4 → Fˣ) (i : Fin 8) :
    diagonalEntry d (mate i) = (diagonalEntry d i)⁻¹ := by
  fin_cases i <;> simp [diagonalEntry, vectorWeight, mate, Fin.prod_univ_four, Fin.reduceFinMk]

/-- Diagonal conjugation multiplies the root parameter by the quotient of the vector
characters for `i` and `j`; this identifies the root weight from the matrix action. -/
theorem diagonal_step {F : Type*} [Field F] (d : Fin 4 → Fˣ) (i j : Fin 8)
    (t : F) (x : Vector F) (k : Fin 8) :
    (diagonalEntry d k : F) * step i j t x k =
      step i j ((diagonalEntry d i : F) / diagonalEntry d j * t)
        (fun m => (diagonalEntry d m : F) * x m) k := by
  by_cases h : i.val % 4 = j.val % 4
  · simp [step,h]
  · by_cases e : k = i
    · subst k; simp only [step,h,ite_false,ite_true]; field_simp
    · by_cases e' : k = mate j
      · subst k
        simp only [step,h,e,ite_false,ite_true,diagonalEntry_mate,Units.val_inv_eq_inv_val]
        field_simp
      · simp [step,h,e,e']

def rootWeight (i j : Fin 8) : Fin 4 → ℤ := vectorWeight i - vectorWeight j

theorem rootWeight_mates (i j : Fin 8) : rootWeight (mate j) (mate i) = rootWeight i j := by
  decide +revert

/-- The integral root belonging to each pinned positive or negative matrix root group. -/
def pinWeight (n : Node) (opposite : Bool) : Fin 4 → ℤ :=
  rootWeight (pinPair n opposite).1 (pinPair n opposite).2

theorem pinWeight_opposite (n : Node) : pinWeight n true = -pinWeight n false := by
  cases n <;> decide

/-- Both Mathlib versions used by this project label an outer node 0.
Its unique neighbour is 1 in the CFSG pin and 2 in the main project. -/
def cartanIndex : Node ≃ Fin 4 :=
  let labels : Node ≃ Fin 4 := {
    toFun | .a => 0 | .b => 1 | .central => 2 | .c => 3
    invFun := ![.a, .b, .central, .c]
    left_inv n := by cases n <;> rfl
    right_inv i := by fin_cases i <;> rfl }
  if CartanMatrix.D 4 0 1 = -1 then labels.trans (Equiv.swap 1 2) else labels

/-- The Gram matrix of the four pinned roots is the standard Cartan matrix of type D₄. -/
theorem pinWeight_cartan (n m : Node) :
    (∑ k, pinWeight n false k * pinWeight m false k) =
      CartanMatrix.D 4 (cartanIndex n) (cartanIndex m) := by
  cases n <;> cases m <;> decide

/-- Coefficients in the pinned roots are unique over the integers. -/
theorem pinWeight_coefficients_unique {c d : Node → ℤ}
    (h : ∀ k, (∑ n, c n * pinWeight n false k) = ∑ n, d n * pinWeight n false k) : c = d := by
  have allNodes : (Finset.univ : Finset Node) = {.central, .a, .b, .c} := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [allNodes,pinWeight,rootWeight,vectorWeight,pinPair,Fin.reduceFinMk] at h0 h1 h2 h3
  funext n
  cases n <;> omega

private def coefficients (v : Fin 4 → ℤ) : Node → ℤ
  | .central => v 3 - v 2
  | .a => v 3
  | .b => (v 3 - v 2 - v 1 + v 0) / 2
  | .c => (v 3 - v 2 - v 1 - v 0) / 2

/-- Every matrix root is a sum of the four pinned positives with integral coefficients
all of one sign, so the four roots form a simple system for this choice of positives. -/
theorem rootWeight_expansion (i j : Fin 8) (h : i.val % 4 ≠ j.val % 4) :
    ∃ c : Node → ℤ, (∀ k, rootWeight i j k = ∑ n, c n * pinWeight n false k) ∧
      ((∀ n, 0 ≤ c n) ∨ (∀ n, c n ≤ 0)) := by
  refine ⟨coefficients (rootWeight i j), ?_⟩
  decide +revert

end Doro.D4
