import Turns.CycleFiniteFormula
import Turns.CycleRowPack

/-!
# Variable-base evaluation of the proposed reduced walk rows

Use the same coefficients as the membership certificates. The source words
use radix 25. Every atom is decoded before re-encoding at the requested
radix. Its degree and the outer powers of d are checked separately.
-/

noncomputable section
namespace Turns.CycleRow
open Residue CycleFinite

private def atomB (B j v : ℕ) : Pack :=
  ⟨j, idx B (decode j (key v)), mult v, mult v, true⟩

private def batchB (B w j k : ℕ) : ℕ → Pack :=
  Nat.rec (motive := fun _ => ℕ → Pack) (atomB B j)
    (fun _ g v => merge w (atomB B j v) (g (v / 16777216))) k

private def dataB (B w j : ℕ) : Data → Pack :=
  Data.rec (batchB B w j) (fun _ _ u v => merge w u v)

private def checkedAtom (j v : ℕ) : Bool := weight (decode j (key v)) == j

private def checkedBatch (j k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (checkedAtom j)
    (fun _ g v => checkedAtom j v && g (v / 16777216)) k

private def checked (j : ℕ) : Data → Bool :=
  Data.rec (checkedBatch j) (fun _ _ l r => l && r)

private def checkedEntry (j : ℕ) (l : ℕ × Data) : Bool :=
  (2*l.1 ≤ j) && checked (j-2*l.1) l.2

set_option maxHeartbeats 0 in
private theorem all_checked : ∀ n : Fin 25, (input n).all (checkedEntry (deg n)) = true := by
  decide +kernel

private theorem valid_atomB (B w j v : ℕ) (h : checkedAtom j v = true) :
    Valid B w j ((atomB B j v).value w) (atomB B j v).mass (atomPoly j v) := by
  have hp := Valid.atom B w (mult v) (decode j (key v))
  rw [checkedAtom, beq_iff_eq] at h
  rw [h] at hp
  exact hp

private theorem valid_merge {B w j : ℕ} {u v : Pack} {p q : Poly}
    (hu : Valid B w j (u.value w) u.mass p) (hv : Valid B w j (v.value w) v.mass q) :
    Valid B w j ((merge w u v).value w) (merge w u v).mass (p+q) := by
  rw [value_merge]
  exact hu.add hv

private theorem valid_batchB (B w j k v : ℕ) (h : checkedBatch j k v = true) :
    Valid B w j ((batchB B w j k v).value w) (batchB B w j k v).mass (batchPoly j k v) := by
  induction k generalizing v with
  | zero =>
    rw [batchPoly]
    exact valid_atomB B w j v h
  | succ k ih =>
    change (checkedAtom j v && checkedBatch j k (v / 16777216)) = true at h
    rw [Bool.and_eq_true] at h
    rw [batchPoly]
    exact valid_merge (valid_atomB B w j v h.1) (ih _ h.2)

private theorem valid_dataB (B w j : ℕ) (d : Data) (h : checked j d = true) :
    Valid B w j ((dataB B w j d).value w) (dataB B w j d).mass (d.poly j) := by
  induction d with
  | batch k v =>
    rw [Data.poly]
    exact valid_batchB B w j k v h
  | sum l r hl hr =>
    change (checked j l && checked j r) = true at h
    rw [Bool.and_eq_true] at h
    rw [Data.poly]
    exact valid_merge (hl h.1) (hr h.2)

private def dIndex (B k : ℕ) := idx B ⟨0,0,0,0,0,k⟩

private theorem valid_d (B w k : ℕ) :
    Valid B w (2*k) (1 <<< (w * dIndex B k)) 1 (D.poly ^ k) := by
  simpa [dIndex, D, Formula.poly, term, weight] using Valid.atom B w 1 ⟨0,0,0,0,0,k⟩

private def tableB (B w j : ℕ) : List (ℕ × Data) → ℕ × ℕ :=
  List.rec (0,0) (fun l _ r =>
    let z := dataB B w (j-2*l.1) l.2
    ((z.value w <<< (w * dIndex B l.1)) + r.1, z.mass + r.2))

private theorem valid_tableB (B w j : ℕ) (t : List (ℕ × Data))
    (h : t.all (checkedEntry j) = true) :
    Valid B w j (tableB B w j t).1 (tableB B w j t).2 (expandRow j D t).poly := by
  induction t with
  | nil =>
    change Valid B w j 0 0 (Formula.poly (.zero j))
    rw [Formula.poly]
    exact Valid.zero B w j
  | cons l t ih =>
    rw [List.all_cons, Bool.and_eq_true, checkedEntry, Bool.and_eq_true, decide_eq_true_eq] at h
    have he := (valid_dataB B w _ l.2 h.1.2).mul (valid_d B w l.1)
    rw [Nat.sub_add_cancel h.1.1, Nat.mul_one, Nat.shiftLeft_eq, one_mul,
      ← Nat.shiftLeft_eq] at he
    change Valid _ _ _ _ _ (Formula.poly (.plus (.times
      (.data (j-2*l.1) l.2) (.powerOf D l.1)) (expandRow j D t)))
    rw [Formula.poly, Formula.poly, Formula.poly, Formula.poly]
    exact he.add (ih h.2)

/-- Evaluation and coefficient mass for the same rows as the ideal certificates. -/
def packRow (B w n : ℕ) : ℕ × ℕ := tableB B w (deg n) (input n)

theorem packRow_valid (B w n : ℕ) (hn : n ≤ 24) :
    Valid B w (deg n) (packRow B w n).1 (packRow B w n).2 (rows n) :=
  valid_tableB B w (deg n) (input n) (all_checked ⟨n,Nat.lt_succ_of_le hn⟩)

open MvPolynomial in
theorem row_six_equal : rows 6 = Residue.row rows 6 := by
  have hi : input 6 = [(0, .batch 3 153486364236958971709096037), (1, .batch 0 1)] := rfl
  rw [rows, hi, Residue.row, ite_eq_left rfl, remainder₆]
  change batchPoly 2 3 153486364236958971709096037 * D.poly ^ 0 +
    (batchPoly 0 0 1 * D.poly ^ 1 + (0 : Poly)) = _
  norm_num [batchPoly, atomPoly, key, mult, decode, term, D, Formula.poly]
  have h₂ : (2 : Poly) = -1 := by
    simpa only [map_ofNat, map_neg, map_one] using congrArg (C : ZMod 3 →+* Poly) (show (2 : ZMod 3) = -1 by decide)
  rw [h₂]
  ring

end Turns.CycleRow
