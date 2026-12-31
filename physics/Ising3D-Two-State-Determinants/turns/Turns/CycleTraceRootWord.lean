import Turns.CycleTraceRoot
import Turns.CycleTraceKernel

/-!
# Separating the three factors in a marked trace

An equivariant coefficient map may be applied before summing rooted
words. The product on a rooted word is the cyclic matrix product times
three one-axis factors. Only one of the six powers in those axis factors
uses a marked entry.
-/

namespace Turns.CycleTraceRoot

open CyclicAlgebra Matrix Finset

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem trace_pointed_projected (g dg : State → R) (M : Full R) (n : ℕ) (CT : R →+ S)
    (hCT : ∀ j (w : Word n), CT (pointed g dg M (rotate j ∘ w)) = CT (pointed g dg M w)) :
    CT ((Matrix.diagonal dg * M * (Matrix.diagonal g * M)^n).trace) =
      3 * ∑ w : Root n, CT (pointed g dg M w.val) := by
  rw [trace_pointed, map_sum, sum_rotate n (fun w => CT (pointed g dg M w)) hCT]

theorem pointed_rotate (g dg : State → R) (M : Full R) (σ : Axis → R →+* R)
    (hg : ∀ j i, g (rotate j i) = σ j (g i))
    (hdg : ∀ j i, dg (rotate j i) = σ j (dg i))
    (hM : ∀ j i k, M (rotate j i) (rotate j k) = σ j (M i k)) (j : Axis) (w : Word n) :
    pointed g dg M (rotate j ∘ w) = σ j (pointed g dg M w) := by
  simp only [pointed, map_prod, Function.comp_apply, hg, hdg, hM, map_mul, apply_ite (σ j)]

theorem trace_pointed_equivariant (g dg : State → R) (M : Full R) (n : ℕ) (CT : R →+ S)
    (σ : Axis → R →+* R) (hσ : ∀ j x, CT (σ j x) = CT x)
    (hg : ∀ j i, g (rotate j i) = σ j (g i))
    (hdg : ∀ j i, dg (rotate j i) = σ j (dg i))
    (hM : ∀ j i k, M (rotate j i) (rotate j k) = σ j (M i k)) :
    CT ((Matrix.diagonal dg * M * (Matrix.diagonal g * M)^n).trace) =
      3 * ∑ w : Root n, CT (pointed g dg M w.val) := by
  apply trace_pointed_projected
  intro j w
  rw [pointed_rotate g dg M σ hg hdg hM, hσ]

theorem rotate_M (a b u v c d : R) (j : Axis) (i k : State) :
    M a b u v c d (rotate j i) (rotate j k) = M a b u v c d i k := by
  have hD (a b : R) (i k : Axis) : D a b (i+j) (k+j) = D a b i k := by
    have hh : (H : Block R) (i+j) (k+j) = H i k := by
      fin_cases i <;> fin_cases k <;> fin_cases j <;> rfl
    simp [D, hh, Matrix.one_apply]
  have hK (i k : Axis) : (K : Block R) (i+j) (k+j) = K i k := by
    fin_cases i <;> fin_cases k <;> fin_cases j <;> rfl
  cases i <;> cases k <;> simp [rotate, M, hD, hK]

def power (g dg : R) (m : ℕ) (flag : Bool) : R :=
  if flag then dg * g^(m-1) else g^m

theorem state_fiber (g dg : State → R) (w : Word n) (s : State) :
    (∏ i : Fin (n+1) with w i = s, if i = 0 then dg (w i) else g (w i)) =
      power (g s) (dg s) #{i | w i = s} (decide (w 0 = s)) := by
  by_cases hs : w 0 = s
  · have hmem : (0 : Fin (n+1)) ∈ univ.filter (fun i => w i = s) := by simp [hs]
    rw [← mul_prod_erase _ _ hmem, power, decide_eq_true hs, ite_eq_left rfl, ite_eq_left rfl,
      hs, ← card_erase_of_mem hmem]
    congr 1
    apply prod_eq_pow_card
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1, (mem_filter.mp (mem_erase.mp hi).2).2]
  · rw [power, decide_eq_false hs, ite_eq_right (by decide : (false : Bool) ≠ true)]
    apply prod_eq_pow_card
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [ite_eq_right (show i ≠ 0 from fun h => hs (h ▸ he)), he]

open Leading.TraceWord (a b fastRoot slowRoot) in
theorem pointed_eq (g dg : State → R) (M : Full R) (w : Word n) :
    pointed g dg M w =
      (∏ j : Axis, power (g (.inl j)) (dg (.inl j)) (a w j) (fastRoot w j) *
        power (g (.inr j)) (dg (.inr j)) (b w j) (slowRoot w j)) *
      ∏ i, M (w i) (w (i+1)) := by
  rw [pointed, prod_mul_distrib, ← prod_fiberwise univ w
    (fun i => if i = 0 then dg (w i) else g (w i)), Fintype.prod_sum_type,
    ← prod_mul_distrib]
  simp only [state_fiber, a, b, fastRoot, slowRoot]

end Turns.CycleTraceRoot
