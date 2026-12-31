import Turns.BinaryStep
import Turns.WalkSpecialization
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Coordinates on the independent-turn family

The 24 ordered perpendicular pairs are numbered lexicographically, with the four
entries of each matrix in row-major order. Straight and reverse transitions are fixed.
-/

noncomputable section
namespace Turns.Unit

open Walk MvPolynomial

abbrev Poly := MvPolynomial (Fin 96) ℤ

/-- Signed rays in the order `+x,-x,+y,-y,+z,-z`. -/
def encode (u : Ray) : ℕ := 2 * u.1.val + if u.2 then 0 else 1

def decode (i : ℕ) (hi : i < 6) : Ray := (⟨i / 2, by omega⟩, decide (i % 2 = 0))

/-- Initial state of the variable with index `j`. -/
def a (j : Fin 96) : State :=
  (decode (j.val / 16) (by omega), ⟨j.val / 2 % 2, by omega⟩)

/-- Final state of the variable with index `j`. -/
def b (j : Fin 96) : State :=
  (decode (Binary.Packed.dest (j.val / 4)) (by unfold Binary.Packed.dest; split <;> omega),
    ⟨j.val % 2, by omega⟩)

/-- Only evaluated on perpendicular pairs. -/
def index (i k : State) : Fin 96 :=
  let u := encode i.1
  let v := encode k.1
  let p := 4 * u + (if v < u then v else v - 2)
  ⟨(4 * p + 2 * i.2.val + k.2.val) % 96, by omega⟩

theorem perpendicular (j : Fin 96) : (a j).1.1 ≠ (b j).1.1 := by
  decide +revert

theorem index_ab (j : Fin 96) : index (a j) (b j) = j := by
  decide +revert

theorem ab_index (i k : State) (h : i.1 ≠ k.1) (h' : rev i.1 ≠ k.1) :
    a (index i k) = i ∧ b (index i k) = k := by
  decide +revert

variable {R : Type*} [CommRing R]

/-- The independent-turn blocks, with identity straight block and zero reversal. -/
def blocks (x : Fin 96 → R) : Blocks R :=
  rule 1 0 fun u v => Matrix.of fun r s => x (index (u, r) (v, s))

def T : Blocks Poly := blocks X

theorem aeval_T (x : Fin 96 → R) : mapBlocks (aeval x) T = blocks x := by
  funext u v
  ext r s
  simp only [mapBlocks, Matrix.map_apply, T, blocks, rule]
  split_ifs <;> simp [Matrix.one_apply]

theorem blocks_ab (x : Fin 96 → R) (j : Fin 96) :
    blocks x (a j).1 (b j).1 (a j).2 (b j).2 = x j := by
  have h : (a j).1 ≠ (b j).1 := fun e => perpendicular j (congrArg Prod.fst e)
  have h' : rev (a j).1 ≠ (b j).1 := by
    intro e
    have he := congrArg Prod.fst e
    exact perpendicular j he
  rw [blocks, rule, ite_eq_right h, ite_eq_right h', Matrix.of_apply, Prod.mk.eta, Prod.mk.eta, index_ab]

/-- A variable appears at exactly one state transition. -/
theorem pderiv_T (j : Fin 96) (i k : State) :
    pderiv j (T i.1 k.1 i.2 k.2) = if i = a j ∧ k = b j then 1 else 0 := by
  by_cases h : i = a j ∧ k = b j
  · rw [ite_eq_left h, h.1, h.2, T, blocks_ab, pderiv_X_self]
  · rw [ite_eq_right h, T, blocks, rule]
    split
    · simp [Matrix.one_apply, apply_ite]
    split
    · simp
    rw [Matrix.of_apply, Prod.mk.eta, Prod.mk.eta]
    apply pderiv_X_of_ne
    rintro rfl
    obtain ⟨hi, hk⟩ := ab_index i k (by assumption) (by assumption)
    exact h ⟨hi.symm, hk.symm⟩

end Turns.Unit
