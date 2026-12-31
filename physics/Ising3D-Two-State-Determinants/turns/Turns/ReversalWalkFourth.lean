import Turns.ReversalWalkRoot
import Turns.ReversalWalkBasis

/-!
# The fourth rooted coefficient

At length four the rooted walk has fifteen returns. The integer expression
here is the coefficient after removing the six choices of the first ray,
so it specializes without any division, also in characteristic three.
-/

noncomputable section
namespace Turns.Reversal
open Walk Matrix

variable {R : Type*} [CommRing R]

/-- Transition words with prescribed displacement, including multiplicities. -/
def visits : ℕ → Ray → Ray → Site → List RayWord
  | 0, u, v, d => if u = v ∧ d = 0 then [[]] else []
  | n + 1, u, v, d =>
    let branch := fun w => (visits n w v (-step u + d)).map (List.cons (kind u w))
    ((branch (0,true) ++ branch (0,false)) ++ (branch (1,true) ++ branch (1,false))) ++
      (branch (2,true) ++ branch (2,false))

theorem expand_visits {M : Type*} [AddCommMonoid M] (f : RayWord → M)
    (n : ℕ) (u v : Ray) (d : Site) :
    expand f n u v d = ((visits n u v d).map f).sum := by
  induction n generalizing f u d with
  | zero => simp only [expand, visits]; split <;> simp
  | succ n ih =>
    rw [expand, visits]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, ih,
      List.map_append, List.sum_append, List.map_map]
    rfl

theorem visits_four : visits 4 start start 0 =
    [[0,2,0,2], [2,2,2,2], [2,0,2,0], [2,1,2,1], [2,1,2,1], [2,1,2,1], [2,1,2,1],
     [1,1,1,1], [1,2,1,2], [1,1,1,1], [1,2,1,2],
     [1,1,1,1], [1,2,1,2], [1,1,1,1], [1,2,1,2]] := by
  decide +kernel

theorem block_visits (A B C : Mat R) (n : ℕ) :
    (walkBlock (rule A C (fun _ _ => B)) n start start 0).trace =
      ((visits n start start 0).map fun z => (z.map (letter A B C)).prod.trace).sum := by
  rw [expand_block, expand_visits, Matrix.trace_list_sum, List.map_map]
  rfl

private theorem trace_pair_square (U V : Mat R) :
    (U * (V * (U * V))).trace = (U * V).trace ^ 2 - 2 * U.det * V.det := by
  rw [← mul_assoc U V, cayley, trace_sub, trace_smul, trace_smul, det_mul,
    trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

theorem trace_square (U : Mat R) :
    (U * U).trace = U.trace ^ 2 - 2 * U.det := by
  rw [cayley, trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

theorem block_four (A B C : Mat R) :
    (walkBlock (rule A C (fun _ _ => B)) 4 start start 0).trace =
      4 * (B.trace^4 - 4 * B.trace^2 * B.det + 2 * B.det^2) +
      2 * ((A*C).trace^2 - 2 * A.det * C.det) +
      8 * ((B*C).trace^2 - 2 * B.det * C.det) + (C*C).trace^2 - 2*C.det^2 := by
  rw [block_visits, visits_four]
  have h₀ : letter A B C 0 = A := rfl
  have h₁ : letter A B C 1 = B := rfl
  have h₂ : letter A B C 2 = C := rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, mul_one, h₀, h₁, h₂, trace_pair_square, trace_square B,
    trace_mul_comm C A, trace_mul_comm C B]
  ring

/-- Fourth rooted moment in the nine invariant coordinates after imposing
the order-two relation. -/
def fourth (v : Fin 9 → R) : R :=
  4 * (v 1 ^ 4 - 4 * v 1 ^ 2 * v 4 + 2 * v 4 ^ 2) +
  2 * (v 7 ^ 2 - 2 * v 3 * v 5) + 8 * (v 8 ^ 2 - 2 * v 4 * v 5) - 2 * v 5 ^ 2

theorem rooted_four (A B C : Mat R) (h : (C ^ 2).trace = 0) :
    (walkBlock (rule A C (fun _ _ => B)) 4 start start 0).trace = fourth (coords A B C) := by
  rw [pow_two] at h
  rw [block_four, h, zero_pow (by decide : 2 ≠ 0), add_zero]
  rfl

theorem moment_four (A B C : Mat R) (h : (C ^ 2).trace = 0) :
    moment (rule A C (fun _ _ => B)) 4 = 6 * fourth (coords A B C) := by
  rw [rooted, rooted_four A B C h]

end Turns.Reversal
