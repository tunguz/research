import Turns.CycleRowInput
import Turns.CycleRowPacked

/-!
# Evaluation of cyclic rows after substituting for c and d

The input tables collect powers of d outside the batches. Check this
invariant once, together with the weight of each coefficient. During
evaluation each term uses a single shift for the variables a, b, x, y.
-/

noncomputable section
namespace Turns.CycleRow
open Residue CycleFinite MvPolynomial
open Fast (Slot Rep plus times)

namespace SubInput

private def checks (j v : ℕ) : Bool :=
  let e := decode j (key v)
  weight e == j && e.d == 0

private def checkBatch (j k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (checks j)
    (fun _ g v => checks j v && g (v / 16777216)) k

private def checkData (j : ℕ) : Data → Bool :=
  Data.rec (checkBatch j) (fun _ _ l r => l && r)

private def checkEntry (j : ℕ) (l : ℕ × Data) : Bool :=
  (2*l.1 ≤ j) && checkData (j-2*l.1) l.2

set_option maxHeartbeats 0 in
private theorem all_checked : ∀ n : Fin 25, (input n).all (checkEntry (deg n)) = true := by
  decide +kernel

private def powSlot (u : Slot) (k : ℕ) : Slot := (u.1 ^ k, u.2 ^ k)

private theorem pow_ok {B w j : ℕ} {u : Slot} {p : Poly} (h : Rep B w j u p) (k : ℕ) :
    Rep B w (j*k) (powSlot u k) (p^k) := by
  induction k with
  | zero => simpa [powSlot, Fast.one] using Fast.rep_one B w
  | succ k ih =>
    simpa only [powSlot, times, pow_succ, Nat.mul_succ] using ih.times h

private def fixed (e : Exp) : Exp := ⟨e.a,e.b,e.x,e.y,0,0⟩

-- The supplied weight affects only the exponent of a, omitted by idx.
-- This lets a coefficient table be evaluated independently of the outer d power.
private def subAtom (B w : ℕ) (cc : Slot) (v : ℕ) : Slot :=
  let e := decode 0 (key v)
  ((mult v * cc.1 ^ e.c) <<< (w * idx B (fixed e)), mult v * cc.2 ^ e.c)

private def subBatch (B w : ℕ) (cc : Slot) (k : ℕ) : ℕ → Slot :=
  Nat.rec (motive := fun _ => ℕ → Slot) (subAtom B w cc)
    (fun _ g v => plus (subAtom B w cc v) (g (v / 16777216))) k

private def subData (B w : ℕ) (cc : Slot) : Data → Slot :=
  Data.rec (subBatch B w cc) (fun _ _ u v => plus u v)

def table (B w : ℕ) (cc dd : Slot) : List (ℕ × Data) → Slot :=
  List.rec 0 (fun l _ r => plus (times (subData B w cc l.2) (powSlot dd l.1)) r)

variable {B w : ℕ} {cc dd : Slot} {σ : Poly →+* Poly}
  (ha : σ (X .a) = X .a) (hb : σ (X .b) = X .b)
  (hx : σ (X .x) = X .x) (hy : σ (X .y) = X .y)
  (hc : Rep B w 1 cc (σ (X .c))) (hd : Rep B w 2 dd (σ (X .d)))

include ha hb hx hy hc

private theorem atom_ok (j v : ℕ) (h : checks j v = true) :
    Rep B w j (subAtom B w cc v) (σ (atomPoly j v)) := by
  let e := decode j (key v)
  change (weight e == j && e.d == 0) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hj : weight (fixed e) + 1*e.c = j := by
    rw [← h.1]
    simp [weight, fixed, h.2]
  have ht : σ (atomPoly j v) = ((mult v : Poly) * term (fixed e)) * σ (X .c) ^ e.c := by
    change σ ((mult v : Poly) * term e) = _
    simp only [term, fixed, h.2, pow_zero, mul_one, map_mul, map_natCast, map_pow,
      ha, hb, hx, hy, mul_assoc]
  have hu : Rep B w (weight (fixed e)) (mult v <<< (w * idx B (fixed e)), mult v)
      ((mult v : Poly) * term (fixed e)) := Valid.atom B w (mult v) (fixed e)
  have hp := hu.times (pow_ok hc e.c)
  rw [hj] at hp
  rw [ht]
  change Rep B w j ((mult v * cc.1 ^ e.c) <<< (w * idx B (fixed e)), mult v * cc.2 ^ e.c) _
  rw [Nat.shiftLeft_eq, mul_right_comm, ← Nat.shiftLeft_eq]
  exact hp

private theorem batch_ok (j k v : ℕ) (h : checkBatch j k v = true) :
    Rep B w j (subBatch B w cc k v) (σ (batchPoly j k v)) := by
  induction k generalizing v with
  | zero =>
    rw [batchPoly]
    exact atom_ok ha hb hx hy hc j v h
  | succ k ih =>
    change (checks j v && checkBatch j k (v / 16777216)) = true at h
    rw [Bool.and_eq_true] at h
    rw [batchPoly, map_add]
    exact (atom_ok ha hb hx hy hc j v h.1).plus (ih _ h.2)

private theorem data_ok (j : ℕ) (d : Data) (h : checkData j d = true) :
    Rep B w j (subData B w cc d) (σ (d.poly j)) := by
  induction d with
  | batch k v =>
    rw [Data.poly]
    exact batch_ok ha hb hx hy hc j k v h
  | sum l r hl hr =>
    change (checkData j l && checkData j r) = true at h
    rw [Bool.and_eq_true] at h
    rw [Data.poly, map_add]
    exact (hl h.1).plus (hr h.2)

include hd in
private theorem table_ok (j : ℕ) (t : List (ℕ × Data)) (h : t.all (checkEntry j) = true) :
    Rep B w j (table B w cc dd t) (σ (expandRow j D t).poly) := by
  induction t with
  | nil =>
    change Rep B w j 0 (σ (Formula.poly (.zero j)))
    rw [Formula.poly, map_zero]
    exact Rep.zero _ _ _
  | cons l t ih =>
    rw [List.all_cons, Bool.and_eq_true, checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
    have he := (data_ok ha hb hx hy hc _ l.2 h.1.2).times (pow_ok hd l.1)
    rw [Nat.sub_add_cancel h.1.1] at he
    have hD : D.poly = X .d := by simp [D, Formula.poly, term]
    change Rep _ _ _ _ (σ (Formula.poly (.plus (.times
      (.data (j-2*l.1) l.2) (.powerOf D l.1)) (expandRow j D t))))
    rw [Formula.poly, Formula.poly, Formula.poly, Formula.poly, hD, map_add, map_mul, map_pow]
    exact he.plus (ih h.2)

end SubInput

/-- Evaluate the row at arbitrary packed images of c and d of weights one and two. -/
def subPackRow (B w n : ℕ) (cc dd : Slot) : Slot :=
  SubInput.table B w cc dd (input n)

theorem subPackRow_valid (B w n : ℕ) (cc dd : Slot) (σ : Poly →+* Poly)
    (ha : σ (X .a) = X .a) (hb : σ (X .b) = X .b)
    (hx : σ (X .x) = X .x) (hy : σ (X .y) = X .y)
    (hc : Rep B w 1 cc (σ (X .c))) (hd : Rep B w 2 dd (σ (X .d))) (hn : n ≤ 24) :
    Rep B w (deg n) (subPackRow B w n cc dd) (σ (rows n)) :=
  SubInput.table_ok ha hb hx hy hc hd _ _ (SubInput.all_checked ⟨n, Nat.lt_succ_of_le hn⟩)

end Turns.CycleRow
