import Turns.AxisFraction

/-!
# Integer polynomial identities imply ideal membership

A first family of exact comparisons relates the integer generators to
the grouped walk equations. A second identity proves the target belongs
to the ideal, cancelling the common nonzero integer denominator.
-/

namespace Turns.Sparse
open MvPolynomial

def relation (expr : Axis.Expr) (g : Poly) (m d : ℤ) : Poly :=
  let f := expand expr
  scale m f.P ++ scale (-(f.D : ℤ) * d) g

theorem cancel {p : Axis.Poly} {I : Ideal Axis.Poly} {d : ℤ}
    (hd : d ≠ 0) (h : (d : Axis.Poly) * p ∈ I) : p ∈ I := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have ha := I.mul_mem_left (C (d : ℚ)⁻¹) h
  rw [← mul_assoc, ← map_intCast (C : ℚ →+* Axis.Poly), ← map_mul, inv_mul_cancel₀ hd',
    map_one, one_mul] at ha
  exact ha

theorem member {expr : Axis.Expr} {g : Poly} {m d : ℤ} {I : Ideal Axis.Poly}
    (a : expr.eval ∈ I) (hd : d ≠ 0) (h : ev (relation expr g m d) = 0) : ev g ∈ I := by
  simp only [relation, ev_append, ev_scale, ev_expand, Int.cast_mul, Int.cast_neg,
    Int.cast_natCast, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  have he : (expand expr).D * (d : ℤ) ≠ 0 := mul_ne_zero (by exact_mod_cast expand_ne expr) hd
  apply cancel he
  rw [Int.cast_mul, Int.cast_natCast, ← h]
  exact I.mul_mem_left _ (I.mul_mem_left _ a)

def combination : List (Poly × Poly) → Poly
  | [] => []
  | (g,w)::r => prod g w ++ combination r

theorem combination_mem {rows : List (Poly × Poly)} {I : Ideal Axis.Poly}
    (hr : ∀ a ∈ rows, ev a.1 ∈ I) : ev (combination rows) ∈ I := by
  induction rows with
  | nil => exact I.zero_mem
  | cons a r ih =>
    rcases a with ⟨g,w⟩
    rw [combination, ev_append, ev_prod]
    exact I.add_mem (I.mul_mem_right _ (hr (g,w) (by simp)))
      (ih (fun b hb => hr b (List.mem_cons_of_mem _ hb)))

def tgt (D : ℕ) : Poly :=
  [((fun | .x => 2 | .H => D/2-2 | _ => 0),1),
   ((fun | .y => 1 | .H => D/2-2 | _ => 0),-2)]

theorem ev_tgt (D : ℕ) : ev (tgt D) = Axis.target .uniform D := by
  simp [ev, tgt, evTerm, Axis.target, Axis.obstruction]
  ring

def difference (rows : List (Poly × Poly)) (D : ℕ) (den : ℤ) :=
  combination rows ++ scale (-den) (tgt D)

theorem certificate (s : ℚ) (N D : ℕ) (den : ℤ) (rows : List (Poly × Poly))
    (hd : den ≠ 0)
    (h : ev (difference rows D den) = 0)
    (mem : ∀ a ∈ rows, ev a.1 ∈ Ideal.span (Axis.generators .uniform s N)) :
    Axis.Certificate .uniform s N D := by
  rw [difference, ev_append, ev_scale, ev_tgt, Int.cast_neg, neg_mul, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact cancel hd (h ▸ combination_mem mem)

end Turns.Sparse
