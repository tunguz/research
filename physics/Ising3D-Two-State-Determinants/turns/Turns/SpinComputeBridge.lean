import Turns.SpinComputeRows
import Turns.SpinComputeEval
import Turns.SpinComputeMoment

/-!
# Decoding signed walk coefficients into the elimination variables

The packed monomial index records the powers of m, n, d, not that
of a. Homogeneity recovers the latter. The check verifies all digits
(including zero coefficients) and the degree of every sparse term.
-/

namespace Turns.SpinCompute
open MvPolynomial

def code (t : Sparse.Term) : ℕ :=
  t.1 .x + 17 * (2 * t.1 .y) + 289 * (2 * t.1 .z)

def encode (t : Sparse.Term) : ℕ × ℤ := (code t, t.2)

def wellFormed (k : ℕ) (t : Sparse.Term) : Bool :=
  t.1 .a + t.1 .x + 2 * t.1 .y + 2 * t.1 .z == k && t.1 .d == 0

theorem eval_term (a m n d : ℂ) {k : ℕ} (hk : k ≤ 16)
    (t : Sparse.Term) (ht : wellFormed k t = true) :
    (t.2 : ℂ) * monomial a m n d k (code t) =
      aeval (atSpin a m n d) (Sparse.evTerm t) := by
  simp only [wellFormed, Bool.and_eq_true, beq_iff_eq] at ht
  have hm : code t % 17 = t.1 .x := by unfold code; omega
  have hn : code t / 17 % 17 = 2 * t.1 .y := by unfold code; omega
  have hd : code t / 289 = 2 * t.1 .z := by unfold code; omega
  have ha : k - degree (code t) = t.1 .a := by
    rw [degree, hm, hn, hd]
    omega
  rw [monomial, ha, hm, hn, hd]
  simp only [Sparse.evTerm, map_mul, map_pow, map_intCast, aeval_X, atSpin,
    ht.2, pow_zero, one_pow, mul_one, pow_mul]
  ring

theorem eval_row (a m n d : ℂ) {k : ℕ} (hk : k ≤ 16)
    (ts : Sparse.Poly) (ht : ts.all (wellFormed k) = true) :
    evalRow a m n d k (ts.map encode) =
      aeval (atSpin a m n d) (Sparse.ev ts) := by
  induction ts with
  | nil => simp [evalRow, Sparse.ev]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [Sparse.ev, map_add, ← ih ht.2, ← eval_term a m n d hk t ht.1]
    simp only [evalRow, List.map_cons, encode, List.sum_cons]

def check (k : ℕ) : Prop :=
  packedRow k = (row k).map encode ∧ (row k).all (wellFormed k) = true

instance (k : ℕ) : Decidable (check k) := by unfold check; infer_instance

theorem verified (a m n d : ℂ) {k : ℕ} (hk : 0 < k) (hb : k ≤ 16) (h : check k) :
    Walk.moment (Spin.reduced a m n d) k / 12 = aeval (atSpin a m n d) (Sparse.ev (row k)) := by
  rw [← Pauli.walk_eq_moment a m n d k hk hb, eval_walk _ _ _ _ hk hb,
    h.1, eval_row a m n d hb (row k) h.2]

end Turns.SpinCompute
