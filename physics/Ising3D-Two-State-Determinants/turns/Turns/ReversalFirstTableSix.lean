import Turns.ReversalFirstTableFour

/-!
# Exact order-six shared-eigenvalue row over the integers

Group the returning words by rotations before evaluating their traces.
Multiplicities are retained as integers, without any reduction modulo
the residue characteristic.
-/

noncomputable section
namespace Turns.Reversal.Shared
open Walk Matrix MvPolynomial

private def digitCode : RayWord → ℕ
  | [] => 0
  | i :: t => i.val + 3 * digitCode t

private def cycle : RayWord → RayWord
  | [] => []
  | i :: t => t ++ [i]

private def reprCycle : ℕ → RayWord → RayWord
  | 0, l => l
  | n + 1, l =>
    let y := reprCycle n (cycle l)
    if digitCode l ≤ digitCode y then l else y

/-- The final ray is prescribed. Specializing the last step cuts the
kernel's enumeration from six choices to one at every terminal vertex. -/
private def returns : ℕ → Ray → Site → List RayWord
  | 0, u, d => if -step u + d = 0 then [[kind u start]] else []
  | n + 1, u, d =>
    let branch := fun w => (returns n w (-step u + d)).map (List.cons (kind u w))
    ((branch (0,true) ++ branch (0,false)) ++ (branch (1,true) ++ branch (1,false))) ++
      (branch (2,true) ++ branch (2,false))

private theorem returns_eq (n : ℕ) (u : Ray) (d : Site) :
    visits (n+1) u start d = returns n u d := by
  induction n generalizing u d with
  | zero =>
    by_cases h : -step u + d = 0 <;> simp [visits, returns, h, start]
  | succ n ih =>
    rw [visits, returns]
    simp only [ih]

variable {R : Type*} [CommRing R]

private theorem cycle_trace (a : Fin 3 → Mat R) (l : RayWord) :
    ((cycle l).map a).prod.trace = (l.map a).prod.trace := by
  cases l with
  | nil => rfl
  | cons i t =>
    simp only [cycle, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [trace_mul_comm]

private theorem reprCycle_trace (a : Fin 3 → Mat R) (n : ℕ) (l : RayWord) :
    ((reprCycle n l).map a).prod.trace = (l.map a).prod.trace := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [reprCycle]
    split
    · rfl
    · rw [ih, cycle_trace]


private def insert (w : RayWord) : List (RayWord × ℕ) → List (RayWord × ℕ)
  | [] => [(w,1)]
  | (v,n)::t => if w = v then (w,n+1)::t else (v,n)::insert w t

private def groupWords : List RayWord → List (RayWord × ℕ)
  | [] => []
  | w::t => insert (reprCycle 5 w) (groupWords t)

private def weighted (f : RayWord → R) (l : List (RayWord × ℕ)) : R :=
  (l.map (fun i => (i.2:R) * f i.1)).sum

private theorem weighted_insert (f : RayWord → R) (w : RayWord) (l : List (RayWord × ℕ)) :
    weighted f (insert w l) = f w + weighted f l := by
  induction l with
  | nil => simp [insert, weighted]
  | cons z l ih =>
    obtain ⟨v,n⟩ := z
    by_cases he : w = v
    · subst v
      simp [insert, weighted, add_mul, add_assoc, add_left_comm]
    · simp only [insert, ite_eq_right he]
      unfold weighted at *
      simp only [List.map_cons, List.sum_cons, ih]
      rw [add_left_comm]

private theorem weighted_group (a : Fin 3 → Mat R) (l : List RayWord) :
    weighted (fun z => (z.map a).prod.trace) (groupWords l) =
      (l.map (fun z => (z.map a).prod.trace)).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [groupWords, weighted_insert, reprCycle_trace, ih, List.map_cons, List.sum_cons]

private def reps : List (RayWord × ℕ) :=
  [([2,0,1,2,1,0],24),
   ([2,1,1,1,1,0],24),
   ([1,1,0,1,1,0],12),
   ([2,2,2,1,2,1],24),
   ([2,2,1,1,1,1],24),
   ([2,1,2,1,2,0],24),
   ([1,1,1,1,2,0],24),
   ([2,1,2,1,2,1],16),
   ([2,1,1,1,1,1],48),
   ([2,1,1,2,1,1],48),
   ([1,1,1,1,1,1],32),
   ([2,0,0,2,0,0],3),
   ([2,2,2,0,2,0],6),
   ([2,2,2,2,2,2],1)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem grouped : groupWords (visits 6 start start 0) = reps := by
  rw [show 6 = 5 + 1 from rfl, returns_eq]
  decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem table_six (θ D E r i : TableRing) : cleared θ D E r i 1 := by
  unfold cleared
  rw [show 2*1+4 = 6 by decide, val, ← std_coords, ← rooted_eq, block_visits,
    ← weighted_group, grouped]
  simp only [weighted, reps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, mul_one, letter, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [stdA, stdB, stdC, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    homEval, Ub.raw, Ub.p6, Ub.chunks, Ub.p6words, Ub.p6head, term, edeg]
  ring

end Turns.Reversal.Shared
