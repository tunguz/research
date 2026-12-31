import Turns.ReversalFiniteMask
import Turns.ReversalFiniteKernel

/-!
# Soundness of the digit checks for ternary convolutions

The input test checks both the homogeneous degree constraint and all
32-bit digits. The output test checks that the integer has a quotient by
three and that this quotient itself has sufficiently narrow digits. Thus
multiplication by three does not carry between adjacent positions.
-/

namespace Turns.Reversal.Conv

open Polynomial

def good (w k n : ℕ) : Bool := (outer k ≤ w) && Pack.check (w - outer k) 2 n

private theorem good_spec {w k n : ℕ} (h : good w k n = true) :
    outer k ≤ w ∧ Pack.check (w - outer k) 2 n = true := by
  simpa only [good, Bool.and_eq_true, decide_eq_true_eq] using h

theorem good_size {w k n : ℕ} (h : good w k n = true) :
    (Pack.unpack n).eval 4294967296 = n :=
  Pack.unpack_eval (Pack.check_size (by decide : 2 < 32) (good_spec h).2)

theorem good_mass {w k n : ℕ} (h : good w k n = true) :
    (Pack.unpack n).eval 1 = n % 4294967295 :=
  Pack.unpack_eval_one (Pack.check_size (by decide : 2 < 32) (good_spec h).2)
    (fun i => Nat.le_of_lt_succ (Pack.check_bound (by decide : 2 < 32) (good_spec h).2 i))

theorem good_deg {w k n : ℕ} (h : good w k n = true) (i : ℕ)
    (hi : (Pack.unpack n).coeff i ≠ 0) : deg k i ≤ w := by
  obtain ⟨hle,hm⟩ := good_spec h
  have hb : light i ≤ w - outer k := (Pack.check_support (by decide : 2 < 32) hm hi).2
  unfold deg
  omega

def clear (n : ℕ) : Bool := n%3 == 0 && Pack.check 64 30 (n/3)

private theorem clear_spec {n : ℕ} (h : clear n = true) :
    n%3 = 0 ∧ Pack.check 64 30 (n/3) = true := by
  simpa only [clear, Bool.and_eq_true, beq_iff_eq] using h

theorem clear_unpack {p : Row} (h : clear (p.eval 4294967296) = true)
    (hb : p.eval 1 < 4294967296) :
    p = 3 * Pack.unpack (p.eval 4294967296 / 3) := by
  obtain ⟨hdiv,hm⟩ := clear_spec h
  apply Pack.eq_of_eval_eq (by decide : 1 < 4294967296)
  · exact fun i => lt_of_le_of_lt (Pack.coeff_le_eval_one p i) hb
  · intro i
    have hcoeff := Pack.check_bound (by decide : 30 < 32) hm i
    rw [show (3 : Row) = C (3 : ℕ) by simp, coeff_C_mul]
    omega
  · rw [eval_mul, eval_ofNat, Pack.unpack_eval (Pack.check_size (by decide : 30 < 32) hm)]
    simpa only [hdiv, zero_add] using (Nat.mod_add_div (p.eval 4294967296) 3).symm

theorem clear_decode {p : Row} (h : clear (p.eval 4294967296) = true)
    (hb : p.eval 1 < 4294967296) (k : ℕ) : decode 32 k p = 0 := by
  rw [clear_unpack h hb, decode_three]

end Turns.Reversal.Conv
