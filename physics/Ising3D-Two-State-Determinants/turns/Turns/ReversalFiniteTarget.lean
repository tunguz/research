import Turns.ReversalFiniteBlocks
import Turns.ReversalPolesRows

/-! # The two right sides for the primary identity

Each row in a bin is one monomial. A degree-32 check uses two factors
of weight 16. In characteristic three the fourth power of H is a
product of two sums of five terms, one obtained by Frobenius.
-/
noncomputable section
namespace Turns.Reversal.Conv
open MvPolynomial

def atom (k i : ℕ) (minus neg : Bool) : Blk :=
  (k, (if minus = neg then 1 else 2) <<< (32*i))

def targetRow (pole neg : Bool) : Input :=
  if pole then
    [atom 0 0 false neg,
     atom 0 1089 false neg,
     atom 289 0 false neg,
     atom 578 0 false neg,
     atom 2 0 true neg,
     atom 0 3267 false neg,
     atom 0 4356 false neg,
     atom 289 3267 false neg,
     atom 578 3267 false neg,
     atom 2 3267 true neg,
     atom 867 0 false neg,
     atom 867 1089 false neg,
     atom 1156 0 false neg,
     atom 1445 0 false neg,
     atom 869 0 true neg,
     atom 1734 0 false neg,
     atom 1734 1089 false neg,
     atom 2023 0 false neg,
     atom 2312 0 false neg,
     atom 1736 0 true neg,
     atom 6 0 true neg,
     atom 6 1089 true neg,
     atom 295 0 true neg,
     atom 584 0 true neg,
     atom 8 0 false neg]
  else [atom 39304 0 false neg]

def byBucket (n : ℕ) (a : Input) (i : Fin n) : Input :=
  a.filter fun x => x.1 % n == i.val

def targetPieces (n : ℕ) [NeZero n] (pole : Bool) : Pieces n :=
  ⟨16, byBucket n (targetRow pole false), byBucket n (targetRow pole true)⟩

theorem byBucket_value (n : ℕ) [NeZero n] (w : ℕ) (a : Input) :
    ∑ i : Fin n, evaluate w (byBucket n a i) = evaluate w a := by
  induction a with
  | nil => simp [evaluate, byBucket]
  | cons x a ih =>
    let j : Fin n := ⟨x.1 % n, Nat.mod_lt _ (NeZero.pos _)⟩
    have aux (i : Fin n) :
        evaluate w (byBucket n (x :: a) i) =
          (if i = j then ep w x else 0) + evaluate w (byBucket n a i) := by
      by_cases h : i = j
      · subst i
        simp [byBucket, j, evaluate]
      · have e : x.1 % n ≠ i.val := fun he => h (Fin.ext he.symm)
        simp [byBucket, h, e]
    simp_rw [aux]
    rw [Finset.sum_add_distrib, ih]
    simp [evaluate]

set_option exponentiation.threshold 600000 in
theorem atom_value (w k i : ℕ) (minus neg : Bool) (hi : i < 18513) :
    ep w (atom k i minus neg) =
      (if minus = neg then (1 : Poly) else -1) * mono w k i := by
  let c : ℕ := if minus = neg then 1 else 2
  have hc : c < 4294967296 := by unfold c; split <;> decide
  have hn : c <<< (32*i) < 1 <<< (32*18513) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by positivity))
    rw [show 4294967296 = (2:ℕ)^32 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : Pack.unpack (c <<< (32*i)) = Polynomial.monomial i c := by
    apply Pack.eq_of_eval_eq (B := 4294967296) (by decide)
    · intro j
      rw [Pack.unpack_coeff]
      split
      · exact Nat.mod_lt _ (by decide)
      · decide
    · intro j
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split
      · exact hc
      · decide
    rw [Pack.unpack_eval hn, Polynomial.eval_monomial, Nat.shiftLeft_eq, pow_mul]
    rfl
  change decode w k (Pack.unpack (c <<< (32*i))) = _
  rw [he, decode_monomial]
  have h₃ : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  have h₂ : (2 : Poly) = -1 := by linear_combination h₃
  unfold c
  split <;> simp [h₂]

set_option maxHeartbeats 2400000 in
theorem targetRow_value (pole neg : Bool) :
    evaluate 16 (targetRow pole neg) =
      (if neg then (-1 : Poly) else 1) * (if pole then Poles.H^4 else X 7 ^ 8) := by
  have hF : Poles.H^4 = Poles.H^3 * Poles.H := pow_succ Poles.H 3
  unfold Poles.H at hF
  rw [sub_pow_char (p := 3), add_pow_char _ _ 3, add_pow_char _ _ 3, add_pow_char _ _ 3] at hF
  cases pole <;> cases neg <;>
    simp (disch := decide) only [targetRow, evaluate, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, atom_value,
      Bool.true_eq_false, Poles.H, hF] <;>
    norm_num [mono, deg, outer, light] <;> ring

theorem targetPieces_value (n : ℕ) [NeZero n] (pole : Bool) :
    -((targetPieces n pole).left * (targetPieces n pole).right) =
      if pole then Poles.H^8 else X 7 ^ 16 := by
  simp only [targetPieces, Pieces.left, Pieces.right, byBucket_value,
    show 32 - 16 = 16 by decide, targetRow_value]
  cases pole <;> simp <;> ring

end Turns.Reversal.Conv
