import Turns.CycleRowOrbitDefs

/-! # Word expansion of the three twisted traces

The common first-step recursion for the full and the projected walks
is used with a generic displacement in an additive group.
-/

noncomputable section
namespace Turns.CycleRow.Nine
open Walk

variable {R G : Type*} [CommRing R] [AddCommGroup G]

private def edge (T : Blocks R) (i j : State) := T i.1 j.1 i.2 j.2
private def append {n : ℕ} (w : Word n) (j : State) : Word (n+1) :=
  Fin.snoc (α := fun _ => State) w j
private def addFirst {n : ℕ} (i : State) (w : Word n) : Word (n+1) :=
  Fin.cons (α := fun _ => State) i w
private def openWt {n : ℕ} (T : Blocks R) (w : Word n) (j : State) :=
  ∏ k, edge T (w k) (append w j k.succ)
private def disp {n : ℕ} (d : Ray → G) (w : Word n) := ∑ k, d (w k).1

private theorem append_first {n : ℕ} (i : State) (w : Word n) (j : State) :
    append (addFirst i w) j = addFirst i (append w j) :=
  (Fin.cons_snoc_eq_snoc_cons i w j).symm

private theorem openWt_first {n : ℕ} (T : Blocks R) (i : State) (w : Word n) (j : State) :
    openWt T (addFirst i w) j = edge T i (append w j 0) * openWt T w j := by
  rw [openWt, Fin.prod_univ_succ, openWt, append_first]
  simp [addFirst]

private theorem disp_first {n : ℕ} (d : Ray → G) (i : State) (w : Word n) :
    disp d (addFirst i w) = d i.1 + disp d w := by
  rw [disp, Fin.sum_univ_succ, disp]
  simp [addFirst]

variable [DecidableEq G]

private theorem paths (d : Ray → G) (T : Blocks R)
    (P : ℕ → State → State → G → R)
    (base : ∀ i j p, P 0 i j p = if i=j ∧ p=0 then 1 else 0)
    (next : ∀ n i j p, P (n+1) i j p = ∑ k, edge T i k * P n k j (-d i.1 + p))
    (n : ℕ) (i j : State) (p : G) :
    P n i j p = ∑ w : Word n, if append w j 0 = i ∧ disp d w = p then openWt T w j else 0 := by
  induction n generalizing i p with
  | zero =>
    rw [base, Fintype.sum_unique]
    simp [append, Fin.snoc_zero, disp, openWt, eq_comm (a := j), eq_comm (a := p)]
  | succ n ih =>
    rw [next]
    conv_rhs =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => State)), Fintype.sum_prod_type]
    change _ = ∑ x : State, ∑ w : Word n, if append (addFirst x w) j 0 = i ∧
      disp d (addFirst x w) = p then openWt T (addFirst x w) j else 0
    simp only [ih, Finset.mul_sum, openWt_first, disp_first, append_first]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [addFirst, Fin.cons_zero, mul_ite, mul_zero, ite_and, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, eq_neg_add_iff_add_eq]

private theorem openWt_end {n : ℕ} [NeZero n] (T : Blocks R) (a : Fin 3) (w : Word n) :
    openWt T w (shift a (w 0)) = wt T a w := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    refine Finset.prod_congr rfl fun k _ => ?_
    change edge T (w k) _ = edge T (w k) _
    congr 1
    cases k using Fin.lastCases with
    | last => simp [append, Fin.succ_last]
    | cast k =>
      have h : k.castSucc + 1 = k.succ := by
        simp
      simp only [h, Fin.succ_ne_zero, ↓reduceIte]
      have e : k.castSucc.succ = k.succ.castSucc := by rfl
      simp only [append, e, Fin.snoc_castSucc]

private theorem trace_paths (d : Ray → G) (T : Blocks R)
    (P : ℕ → State → State → G → R)
    (base : ∀ i j p, P 0 i j p = if i=j ∧ p=0 then 1 else 0)
    (next : ∀ n i j p, P (n+1) i j p = ∑ k, edge T i k * P n k j (-d i.1 + p))
    (n : ℕ) [NeZero n] (a : Fin 3) :
    (∑ w : Word n with rootedWord w, if disp d w = 0 then wt T a w else 0) =
      ∑ i : Fin 2, P n ((0,true),i) ((a,true),i) 0 := by
  simp only [Finset.sum_filter, paths d T P base next]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h (j : State) : append w j 0 = w 0 := by
    unfold append
    simpa only [Fin.castSucc_zero] using
      Fin.snoc_castSucc (α := fun _ => State) j w (0 : Fin n)
  have he (i : Fin 2) : w 0 = ((0,true),i) ↔ (w 0).1 = (0,true) ∧ (w 0).2 = i := Prod.ext_iff
  simp only [h, he, ite_and, rootedWord]
  by_cases hroot : (w 0).1 = (0,true)
  · have hshift : shift a (w 0) = ((a,true),(w 0).2) := by simp [shift,hroot]
    rw [← openWt_end, hshift]
    simp [hroot]
  · simp [hroot]

theorem zero_sum (T : Blocks R) (n : ℕ) [NeZero n] :
    (∑ w : Word n with rootedWord w, wtCT T 0 w) =
      (walkBlock T n (0,true) (0,true) 0).trace := by
  have f := trace_paths step T (walks T) (by intros; rw [walks])
    (by intros; rw [walks]; rfl) n 0
  simpa [wtCT, disp, Matrix.trace, walkBlock] using! f

theorem line_sum (T : Blocks R) (n : ℕ) [NeZero n] (a : Fin 3) (ha : a ≠ 0) :
    (∑ w : Word n with rootedWord w, wtCT T a w) =
      ∑ i : Fin 2, line T n ((0,true),i) ((a,true),i) 0 := by
  have f := trace_paths (fun u => if u.2 then (1 : ℤ) else -1) T (line T)
    (by intros; rw [line]) (by intros; rw [line]; rfl) n a
  simpa [wtCT, disp, ha] using f

end Turns.CycleRow.Nine
