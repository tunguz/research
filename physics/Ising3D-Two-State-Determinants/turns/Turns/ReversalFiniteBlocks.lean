import Turns.ReversalFiniteCheck
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Checking a combination in independent blocks

The two inputs of each product are partitioned into n pieces. We check
the sum of all products whose two piece indices add to s, separately for
each s modulo n. No assumption on the partition is needed.
-/

noncomputable section
namespace Turns.Reversal.Conv

structure Pieces (n : ℕ) where
  w : ℕ
  a : Fin n → Input
  b : Fin n → Input

variable {n : ℕ} [NeZero n]

def Pieces.group (x : Pieces n) (s : Fin n) : List Equation :=
  List.ofFn fun i => ⟨x.w,x.a i,x.b (s-i)⟩

def Pieces.left (x : Pieces n) := ∑ i, evaluate x.w (x.a i)
def Pieces.right (x : Pieces n) := ∑ i, evaluate (32-x.w) (x.b i)
def part (L : List (Pieces n)) (s : Fin n) := L.flatMap fun e => e.group s
def total (E : List Equation) := (E.map fun e => e.left * e.right).sum

theorem Pieces.sum_group (x : Pieces n) :
    ∑ s : Fin n, total (x.group s) = x.left * x.right := by
  simp only [total, group, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    Equation.left, Equation.right, left, right]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (evaluate x.w (x.a i) * ·)
    (Equiv.sum_comp (Equiv.subRight i) (fun j => evaluate (32-x.w) (x.b j)))

theorem sum_parts (L : List (Pieces n)) :
    ∑ s : Fin n, total (part L s) = (L.map fun e => e.left * e.right).sum := by
  induction L with
  | nil => simp [total, part]
  | cons e l ih =>
    have he (s : Fin n) : total (part (e :: l) s) = total (e.group s) + total (part l s) := by
      simp [part, total]
    simp_rw [he]
    rw [Finset.sum_add_distrib, Pieces.sum_group, ih]
    rfl

theorem parts_zero (L : List (Pieces n)) (h : ∀ s, check (part L s) = true) :
    (L.map fun e => e.left * e.right).sum = 0 := by
  rw [← sum_parts]
  exact Finset.sum_eq_zero (fun i _ => checked (h i))

theorem membership (u : Pieces n) (L : List (Pieces n)) (J : Ideal Poly)
    (h : ∀ s, check (part (u::L) s) = true) (he : ∀ e ∈ L, e.left ∈ J) :
    -(u.left * u.right) ∈ J := by
  have hs := parts_zero (u::L) h
  rw [List.map_cons, List.sum_cons] at hs
  rw [neg_eq_of_add_eq_zero_right hs]
  clear hs h
  induction L with
  | nil => exact J.zero_mem
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons]
    exact J.add_mem (J.mul_mem_right _ (he e (by simp))) (ih (fun y h => he y (by simp [h])))

end Turns.Reversal.Conv
