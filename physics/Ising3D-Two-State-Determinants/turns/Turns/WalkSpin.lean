import Turns.WalkBlock
import Turns.Spin

/-!
# From cyclic spin traces to Laurent moments

The block recursion groups the two inner spin states in `Walk.walks`.
This connects the word-by-word spin reduction to the actual constant term
of the trace of every power of the transfer symbol.
-/

noncomputable section

namespace Turns.Walk

open Spin (chain)

variable {R : Type*} [CommRing R]

theorem walkBlock_one (T : Blocks R) (u v : Ray) (p : Site) :
    walkBlock T 1 u v p = if p = step u then T u v else 0 := by
  rw [walkBlock_succ]
  by_cases h : p = step u
  · simp [walkBlock_zero, h]
  · have hp : -step u + p ≠ 0 := by simpa [neg_add_eq_zero, eq_comm] using h
    simp [walkBlock_zero, hp, h]

theorem moment_walkBlock (T : Blocks R) (k : ℕ) :
    moment T k = ∑ u, (walkBlock T k u u 0).trace := by
  rw [moment_walks, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, walkBlock, Matrix.of_apply]

/-- Equality of all trace continuations implies equality after summing paths
with a prescribed displacement. The matrices `A`, `B` store the prefix. -/
theorem walkBlock_trace_mul_equiv {T T' : Blocks R} (e : Equiv.Perm Ray) (φ : Site ≃+ Site)
    (hstep : ∀ u, step (e u) = φ (step u))
    (u v : Ray) (A B : Mat R)
    (h : ∀ zs, (A * chain T u v zs).trace =
      (B * chain T' (e u) (e v) (zs.map e)).trace)
    (k : ℕ) (p : Site) :
    (A * walkBlock T (k + 1) u v p).trace =
      (B * walkBlock T' (k + 1) (e u) (e v) (φ p)).trace := by
  induction k generalizing u A B p with
  | zero =>
    rw [walkBlock_one, walkBlock_one, hstep]
    simp only [φ.injective.eq_iff]
    by_cases hp : p = step u
    · simpa only [hp, ite_true, List.map_nil, chain] using h []
    · simp [hp]
  | succ k ih =>
    rw [walkBlock_succ, walkBlock_succ T', Matrix.mul_sum, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.trace_sum]
    apply Fintype.sum_equiv e
    intro z
    rw [← mul_assoc, ← mul_assoc, hstep, ← map_neg, ← map_add]
    apply ih
    intro zs
    simpa only [List.map_cons, chain, mul_assoc] using h (z :: zs)

/-- Each starting direction contributes the same trace as its image under `e`. -/
theorem walkBlock_trace_equiv {T T' : Blocks R} (e : Equiv.Perm Ray) (φ : Site ≃+ Site)
    (hstep : ∀ u, step (e u) = φ (step u)) (u : Ray)
    (h : ∀ zs, (chain T u u zs).trace = (chain T' (e u) (e u) (zs.map e)).trace)
    (k : ℕ) :
    (walkBlock T k u u 0).trace = (walkBlock T' k (e u) (e u) 0).trace := by
  cases k with
  | zero => simp [walkBlock_zero]
  | succ k =>
    simpa only [one_mul, map_zero] using walkBlock_trace_mul_equiv
      (T := T) (T' := T') e φ hstep u u 1 1 (by simpa only [one_mul] using h) k 0

/-- Reindex the initial ray as well to recover the full trace. -/
theorem moment_eq_of_trace_equiv {T T' : Blocks R} (e : Equiv.Perm Ray) (φ : Site ≃+ Site)
    (hstep : ∀ u, step (e u) = φ (step u))
    (h : ∀ u zs, (chain T u u zs).trace = (chain T' (e u) (e u) (zs.map e)).trace)
    (k : ℕ) : moment T k = moment T' k := by
  rw [moment_walkBlock, moment_walkBlock]
  exact Fintype.sum_equiv e _ _ (fun u => walkBlock_trace_equiv e φ hstep u (h u) k)

theorem moment_eq_of_trace_eq {T T' : Blocks R}
    (h : ∀ u zs, (chain T u u zs).trace = (chain T' u u zs).trace)
    (k : ℕ) : moment T k = moment T' k := by
  apply moment_eq_of_trace_equiv (Equiv.refl _) (AddEquiv.refl _) (fun _ => rfl)
  simpa using h

end Turns.Walk

namespace Turns.Spin

open Walk (moment step)

/-- The `c = 0` transfer rule is exactly the block family used for the reduction. -/
theorem rule_eq_block (a b x y w : ℂ) :
    Walk.rule (a • (1 : Mat)) 0 (turn b x y w) = block a b x y w := by
  funext u v
  rcases u with ⟨i, s⟩
  rcases v with ⟨j, t⟩
  cases s <;> cases t <;> by_cases h : i = j <;>
    simp [Walk.rule, Walk.rev, block, h]

/-- The reduction of the Laurent constant term holds at every degree. -/
theorem moment_reduction (a b x y w d : ℂ)
    (hd : d ^ 2 = ((b + w) ^ 2 + (x - y) ^ 2) / 4) (k : ℕ) :
    moment (block a b x y w) k =
      moment (reduced a ((b - w) / 2) ((x + y) / 2) d) k :=
  Walk.moment_eq_of_trace_eq (trace_reduction a b x y w d hd) k

theorem exists_moment_reduction (a b x y w : ℂ) :
    ∃ d : ℂ, d ^ 2 = ((b + w) ^ 2 + (x - y) ^ 2) / 4 ∧
      ∀ k, moment (Walk.rule (a • (1 : Mat)) 0 (turn b x y w)) k =
        moment (reduced a ((b - w) / 2) ((x + y) / 2) d) k := by
  obtain ⟨d, hd, _⟩ := exists_reduction a b x y w
  rw [rule_eq_block]
  exact ⟨d, hd, moment_reduction a b x y w d hd⟩

theorem moment_neg_d (a m n d : ℂ) (k : ℕ) :
    moment (reduced a m n (-d)) k = moment (reduced a m n d) k :=
  Walk.moment_eq_of_trace_eq (trace_reduced_neg_d a m n d) k

theorem moment_neg_n (a m n d : ℂ) (k : ℕ) :
    moment (reduced a m (-n) d) k = moment (reduced a m n d) k := by
  apply Walk.moment_eq_of_trace_equiv (Function.Involutive.toPerm rev rev_rev) (AddEquiv.neg _)
  · intro u
    change step (rev u) = -step u
    funext i
    rcases u with ⟨j, s⟩
    cases s <;> by_cases h : i = j <;> simp [step, rev, h]
  · intro u zs
    exact congrArg Matrix.trace (chain_reduced_rev a m n d u u zs).symm

/-- Thus only the two squares of the normalized parameters enter each moment. -/
theorem moment_eq_of_squares (a m : ℂ) {n n' d d' : ℂ}
    (hn : n ^ 2 = n' ^ 2) (hd : d ^ 2 = d' ^ 2) (k : ℕ) :
    moment (reduced a m n d) k = moment (reduced a m n' d') k := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with rfl | rfl <;>
    simp only [moment_neg_n, moment_neg_d]

end Turns.Spin
