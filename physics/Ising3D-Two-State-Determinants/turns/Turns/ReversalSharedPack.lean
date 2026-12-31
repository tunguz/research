import Turns.ReversalSharedHom
import Turns.ReversalSharedRadix

/-!
# Packing the shared-chart moment polynomials

To assemble a signed integer without allocating the largest power of
the base once per monomial we scatter terms into a binary tree. The
shift by each successive power of two is applied once per occupied
branch. The identity is independent of tree depth. The depth only
controls the amount of work left at each leaf.
-/

noncomputable section
namespace Turns.Reversal.Shared.Packing
open Ux (Mon)

private def shift (e : ℕ) : ℤ → ℤ
  | .ofNat n => .ofNat (n <<< (192*e))
  | .negSucc n => -Int.ofNat ((n+1) <<< (192*e))

private theorem shift_eq (e : ℕ) (a : ℤ) : shift e a = a * base^e := by
  cases a <;> simp only [shift, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.shiftLeft_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, base, pow_mul]
  ring

private inductive Tree where
  | empty
  | tip (z : ℤ)
  | branch (l r : Tree)

private def Tree.left : Tree → Tree
  | .branch l _ => l
  | _ => .empty

private def Tree.right : Tree → Tree
  | .branch _ r => r
  | _ => .empty

private def Tree.value : Tree → ℤ
  | .tip z => z
  | _ => 0

private def insert : ℕ → ℕ → ℤ → Tree → Tree := Nat.rec
  (fun e z t => .tip (shift e z + t.value))
  (fun d ih e z t =>
    let mid := Nat.pow 2 d
    bif Nat.blt e mid then .branch (ih e z t.left) t.right
    else .branch t.left (ih (Nat.sub e mid) z t.right))

private def assemble : ℕ → Tree → ℤ := Nat.rec Tree.value
  (fun d ih t => match t with
    | .branch l r => ih l + shift (Nat.pow 2 d) (ih r)
    | _ => 0)

private lemma empty_assemble (d : ℕ) : assemble d .empty = 0 := by
  cases d <;> rfl

private lemma assemble_step (d : ℕ) (t : Tree) :
    assemble (d+1) t = assemble d t.left + shift (2^d) (assemble d t.right) := by
  cases t with
  | empty =>
    change 0 = assemble d .empty + shift (2^d) (assemble d .empty)
    rw [empty_assemble,shift_eq,zero_mul,zero_add]
  | tip z =>
    change 0 = assemble d .empty + shift (2^d) (assemble d .empty)
    rw [empty_assemble,shift_eq,zero_mul,zero_add]
  | branch => rfl

private lemma assemble_insert (d e : ℕ) (z : ℤ) (t : Tree) :
    assemble d (insert d e z t) = z * base^e + assemble d t := by
  induction d generalizing e t with
  | zero => exact congrArg (· + t.value) (shift_eq e z)
  | succ d ih =>
    change assemble (d+1)
      (bif Nat.blt e (2^d) then .branch (insert d e z t.left) t.right else
        .branch t.left (insert d (e-2^d) z t.right)) = _
    rw [assemble_step, assemble_step d t]
    cases h : Nat.blt e (2^d)
    · have he : 2^d ≤ e := Nat.le_of_not_lt (by rw [← Nat.blt_eq,h]; decide)
      simp only [Bool.cond_false, Tree.left, Tree.right, ih, shift_eq, add_mul,
        mul_assoc, ← pow_add, Nat.sub_add_cancel he]
      ring
    · simp only [Bool.cond_true, Tree.left, Tree.right, ih, add_assoc]

private def exponent (k : ℕ) (m : Mon) : ℕ := code m.e m.r (edeg k m) m.i

private def scatter (k : ℕ) : List Mon → Tree :=
  List.rec Tree.empty (fun m _ t => insert 20 (exponent k m) m.c t)

/-- Signed evaluation at the packing point. -/
def packed (k : ℕ) : ℤ := assemble 20 (scatter k (Ub.raw k))

variable {R : Type*} [CommRing R]

private def atPoint (x r b j : R) (k : ℕ) (m : Mon) :=
  (m.c:R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i

private lemma good_term (x r b j : R) (k : ℕ) (hk : k ≤ 16) (m : Mon) (hm : m ∈ Ub.raw k) :
    Good x r b j 36 (2^110) (m.c * base^(exponent k m)) (atPoint x r b j k m) := by
  obtain ⟨_,hc,he,hr,_,hb,hi⟩ := row_bounds k hk m hm
  have h' : |m.c| ≤ (2:ℤ)^110 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hc
  simpa only [atPoint, exponent, mul_assoc] using
    (Good.mono (x := x) (r := r) (b := b) (j := j) (d := 36) m.e m.r (edeg k m) m.i
      m.c (by omega) (by omega) (by omega) (by omega) h')

private lemma good_list (x r b j : R) (k : ℕ) (hk : k ≤ 16) (p : List Mon)
    (hp : ∀ m ∈ p, m ∈ Ub.raw k) :
    Good x r b j 36 (p.length * 2^110) (assemble 20 (scatter k p))
      (p.map (atPoint x r b j k)).sum := by
  induction p with
  | nil =>
    change Good x r b j 36 ((0:ℤ) * 2^110) 0 0
    exact .zero _ _ (by norm_num)
  | cons m p ih =>
    have h := (good_term x r b j k hk m (hp m (List.mem_cons_self ..))).add
      (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)))
    change Good x r b j 36 (((m::p).length:ℤ) * 2^110)
      (assemble 20 (insert 20 (exponent k m) m.c (scatter k p))) _
    rw [assemble_insert,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
       Nat.cast_one, add_mul, one_mul, add_comm _ ((2:ℤ)^110)]
    exact h

theorem good_row (x r b j : R) (k : ℕ) (hk : k ≤ 16) :
    Good x r b j 36 (2^188) (packed k)
      (((Ub.raw k).map (fun m => (m.c:R) * x^m.e * r^m.r * b^(edeg k m) * j^m.i)).sum) := by
  refine (good_list x r b j k hk (Ub.raw k) (fun _ h => h)).weaken le_rfl ?_
  have hl := row_length k hk
  exact le_trans (mul_le_mul_of_nonneg_right (show ((Ub.raw k).length:ℤ) ≤ 50000 by omega)
    (show 0 ≤ (2:ℤ)^110 by decide)) (by decide)

end Turns.Reversal.Shared.Packing
