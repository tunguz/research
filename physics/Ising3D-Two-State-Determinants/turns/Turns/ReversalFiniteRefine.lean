import Turns.ReversalFiniteTarget

/-! # Refining the largest weight-32 products

First split by outer key modulo 48. Concentrated blocks are split again
by the exponent of the first variable modulo three. Only a partition of
the factors is needed for soundness.
-/
noncomputable section
namespace Turns.Reversal.Conv

def second (a : Input) (i : Fin 3) : Input :=
  a.filter fun x => x.1 % 17 % 3 == i.val

theorem second_value (w : ℕ) (a : Input) :
    ∑ i, evaluate w (second a i) = evaluate w a := by
  induction a with
  | nil => simp [second,evaluate]
  | cons x a ih =>
    have h (i : Fin 3) : evaluate w (second (x :: a) i) =
        (if (⟨x.1%17%3, by omega⟩ : Fin 3) = i then ep w x else 0) +
        evaluate w (second a i) := by
      simp only [second, evaluate, List.filter_cons, beq_iff_eq, Fin.ext_iff]
      split <;> simp
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rfl

def refineEq (e : Equation) : Pieces 3 := ⟨e.w,second e.a, second e.b⟩

theorem refine_zero {E : List Equation}
    (h : ∀ s, check (part (E.map refineEq) s) = true) : total E = 0 := by
  have hz := parts_zero _ h
  simpa only [total, List.map_map, Function.comp_def, refineEq, Pieces.left, Pieces.right,
    Equation.left, Equation.right, second_value] using hz

theorem refined_membership {n : ℕ} [NeZero n] (u : Pieces n) (L : List (Pieces n))
    (J : Ideal Poly) (h : ∀ s, total (part (u::L) s) = 0) (he : ∀ e ∈ L, e.left ∈ J) :
    -(u.left * u.right) ∈ J := by
  have hs := (sum_parts (u::L)).symm.trans (Finset.sum_eq_zero (fun i _ => h i))
  rw [List.map_cons, List.sum_cons] at hs
  rw [neg_eq_of_add_eq_zero_right hs]
  clear hs h
  induction L with
  | nil => exact J.zero_mem
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons]
    exact J.add_mem (J.mul_mem_right _ (he e (by simp))) (ih (fun y h => he y (by simp [h])))

end Turns.Reversal.Conv
