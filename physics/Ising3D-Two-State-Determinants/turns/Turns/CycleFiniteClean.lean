import Turns.CycleFiniteData
import Turns.CycleFinitePacked

/-!
# The row coefficients are free of the homogenizing variable

The table stores a rooted polynomial as a list of pairs `(k,A)` standing
for `A d^k`. The key of each term of `A` must have zero final exponent.
This permits the order-six substitution to act only on the outer power.
-/

namespace Turns.CycleFinite
open Residue MvPolynomial

def batch_clean (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun v => Nat.blt (key v) 390625)
    (fun _ ih v => Nat.blt (key v) 390625 && ih (v / 16777216)) k

noncomputable def Data.clean : Data → Bool :=
  Data.rec batch_clean (fun _ _ l r => l && r)

private theorem clean_atom (q : ℤ) (v j : ℕ) (hv : Nat.blt (key v) 390625 = true) :
    eval₂Hom C (substitute q) (atomPoly j v) = atomPoly j v := by
  have hs : key v < 390625 := Nat.blt_eq.mp hv
  have hd : (decode j (key v)).d = 0 := Nat.div_eq_of_lt hs
  simp only [atomPoly, term, hd, pow_zero, mul_one, map_mul, map_pow,
    map_natCast, eval₂Hom_X', substitute]

private theorem clean_batch (q : ℤ) (k v j : ℕ) (h : batch_clean k v = true) :
    eval₂Hom C (substitute q) (batchPoly j k v) = batchPoly j k v := by
  induction k generalizing v with
  | zero =>
    rw [batchPoly]
    exact clean_atom q v j h
  | succ k ih =>
    change (Nat.blt (key v) 390625 && batch_clean k (v / 16777216)) = true at h
    rw [Bool.and_eq_true] at h
    rw [batchPoly, map_add, clean_atom q v j h.1, ih _ h.2]

theorem Data.subst_of_clean (q : ℤ) (t : Data) (ht : t.clean = true) (j : ℕ) :
    eval₂Hom C (substitute q) (t.poly j) = t.poly j := by
  induction t with
  | batch k v =>
    rw [Data.poly]
    exact clean_batch q k v j ht
  | sum p r hp hr =>
    change (p.clean && r.clean) = true at ht
    rw [Bool.and_eq_true] at ht
    rw [Data.poly, map_add, hp ht.1, hr ht.2]

set_option maxHeartbeats 0 in
private theorem inputs_clean : ∀ n : Fin 25, (input n).all (fun l => l.2.clean) = true := by
  decide +kernel

theorem subst_input (q : ℤ) (n : ℕ) (hn : n ≤ 24) (l : ℕ × Data) (hl : l ∈ input n)
    (j : ℕ) : eval₂Hom C (substitute q) (l.2.poly j) = l.2.poly j :=
  l.2.subst_of_clean q (List.all_eq_true.mp (inputs_clean ⟨n,Nat.lt_succ_of_le hn⟩) l hl) j

end Turns.CycleFinite
