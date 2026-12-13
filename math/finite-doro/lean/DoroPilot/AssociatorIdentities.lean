import DoroPilot.ConjugatePairs

/-!
# Permuting an associating triple

Following the first step of Moufang's theorem (Bruck, VII.4), the elements of a single
associating triple in a Moufang loop associate in every order. The key point is that the
left inner mapping of a pair preserves inversion, so its fixed points are inverse-closed.
-/

namespace Doro

variable {L : Type*} [MoufangLoop L]

/-- Inner mappings preserve inverses, since they preserve the middle product and the identity. -/
theorem inn_apply_loopInv {h : mlt L} (hh : h ∈ inn L) (x : L) :
    h.val (loopInv x) = loopInv (h.val x) := by
  have ht := inn_apply_Mperm hh x (loopInv x)
  rw [Mperm_apply, loopInv_mul, Loop.mul_one, Mperm_apply] at ht
  have hone : h.val (loopInv x) * h.val x = 1 := by
    apply Loop.mul_left_cancel (a := h.val x)
    rw [← ht, Loop.mul_one]
  exact (loopInv_eq_of_mul_eq_one_left hone).symm

/-- Replacing the last argument of an associating triple by its inverse preserves association. -/
theorem associate_inv_right {a b c : L} (h : (a * b) * c = a * (b * c)) :
    (a * b) * loopInv c = a * (b * loopInv c) := by
  let f : mlt L := (mltLeft (a * b))⁻¹ * (mltLeft a * mltLeft b)
  have hf : f ∈ inn L := by
    change (Lperm (a * b))⁻¹ (a * (b * 1)) = 1
    rw [Loop.mul_one, Lperm_inv, Lperm_apply, loopInv_mul]
  have hfix : f.val c = c := by
    change (Lperm (a * b))⁻¹ (a * (b * c)) = c
    rw [← h, Lperm_inv, Lperm_apply, loopInv_mul_cancel_left]
  have hi := (inn_apply_loopInv hf c).trans (congrArg loopInv hfix)
  change (Lperm (a * b))⁻¹ (a * (b * loopInv c)) = loopInv c at hi
  have he := congrArg (Lperm (a * b)) hi
  rw [Lperm_inv, Lperm_apply, Lperm_apply, mul_loopInv_cancel_left] at he
  exact he.symm

/-- Cyclically permuting an associating triple preserves association. -/
theorem associate_cyclic {a b c : L} (h : (a * b) * c = a * (b * c)) :
    (b * c) * a = b * (c * a) := by
  have invCycle : (b * c) * loopInv a = b * (c * loopInv a) := by
    have step := MoufangLoop.moufang (loopInv a) (a * b) c
    rwa [loopInv_mul_cancel_left, h, loopInv_mul_cancel_left, eq_comm] at step
  simpa only [loopInv_loopInv] using associate_inv_right invCycle

/-- Replacing all three arguments of an associating triple by their inverses preserves
association. -/
theorem associate_inv_all {a b c : L} (h : (a * b) * c = a * (b * c)) :
    (loopInv a * loopInv b) * loopInv c = loopInv a * (loopInv b * loopInv c) :=
  associate_cyclic (associate_inv_right (associate_cyclic (associate_inv_right
    (associate_cyclic (associate_inv_right h)))))

/-- Reversing an associating triple preserves association. -/
theorem associate_reverse {a b c : L} (h : (a * b) * c = a * (b * c)) :
    (c * b) * a = c * (b * a) := by
  have hi := congrArg loopInv (associate_inv_all h).symm
  simpa only [loopInv_mul_rev, loopInv_loopInv] using hi

/-- Interchanging the first two entries of an associating triple preserves association.
Together with cyclic permutation this gives all six orders. -/
theorem associate_swap_first {a b c : L} (h : (a * b) * c = a * (b * c)) :
    (b * a) * c = b * (a * c) :=
  associate_cyclic (associate_reverse h)

end Doro
