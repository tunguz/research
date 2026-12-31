import Turns.CycleRowPacked
import Turns.CycleRowInput

/-!
# Comparing the walk computation with the cyclic certificate data

One test certifies the difference of the two natural lifts in characteristic
three. The integer bound is imposed on the combined coefficient mass, even
when equal terms arose from many different walks.
-/

namespace Turns.CycleRow.Fast

open CycleFinite (deg rows maskCheck)
open Residue (Poly row)

noncomputable def difference (B w n : ℕ) (u : Slot) : Slot :=
  plus u (neg (packRow B w n))

/-- `B` encodes monomials, while `w` fixes the bit width of each lane.
The mask checks the first `2^k` lanes and the absence of higher digits. -/
noncomputable def test (B w k n : ℕ) (u : Slot) : Bool :=
  let d := difference B w n u
  Nat.blt (deg n) B && Nat.blt 1 w && Nat.blt d.2 (2^w) && maskCheck w k d.1

theorem compare {B w k n : ℕ} (hn : n ≤ 24) (u : Slot) (p : Poly)
    (h : Rep B w (deg n) u p) (hc : test B w k n u = true) : row rows n = p := by
  have hr : Rep B w (deg n) (packRow B w n) (rows n) := packRow_valid B w n hn
  have hd : Rep B w (deg n) (difference B w n u) (p + -rows n) := h.plus hr.neg
  simp only [test, Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨⟨hB,hw⟩,hm⟩,hmask⟩ := hc
  have he := Valid.vanish hd hB hw hm hmask
  rw [← sub_eq_add_neg, sub_eq_zero] at he
  rw [he]
  by_cases hs : n = 6
  · subst n
    exact row_six_equal.symm
  rw [row, ite_eq_right hs]

end Turns.CycleRow.Fast
