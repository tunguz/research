import Turns.PressureSweep

/-!
# Updating boundary parity when an edge is inserted

The two endpoint labels occupy distinct slots. A different vertex with the
same slot has no active bit, since the label in that slot is an endpoint.
-/

namespace Turns.Pressure.Sweep

theorem match_insert {α : Type} [DecidableEq α] (s t : α → ℕ) (n : ℕ)
    (f : ℕ → ℕ) (e : α) (E : Finset α) (i : ℕ)
    (hs : f (s e % n) = s e) (ht : f (t e % n) = t e)
    (hd : s e % n ≠ t e % n) (he : e ∉ E) :
    Match s t n f i (insert e E) ↔
      Match s t n f (i ^^^ 2^(s e % n) ^^^ 2^(t e % n)) E := by
  have hst : s e ≠ t e := fun h ↦ hd (by rw [h])
  unfold Match
  refine forall_congr' fun v ↦ ?_
  rw [degree, Finset.sum_insert he]
  by_cases hsv : s e = v
  · subst v
    cases hbit : i.testBit (s e % n) <;> simp [degree, hbit, hst.symm, hs, Nat.testBit_xor, hd.symm,
      Nat.add_comm 1, Nat.even_add_one]
  by_cases htv : t e = v
  · subst v
    cases hbit : i.testBit (t e % n) <;> simp [degree, hbit, hst, ht, Nat.testBit_xor, hd,
      Nat.add_comm 1, Nat.even_add_one]
  by_cases hf : f (v % n) = v
  · have h₁ : s e % n ≠ v % n := fun h ↦ hsv (hs.symm.trans ((congrArg f h).trans hf))
    have h₂ : t e % n ≠ v % n := fun h ↦ htv (ht.symm.trans ((congrArg f h).trans hf))
    simp [degree, hsv, htv, Nat.testBit_xor, h₁, h₂]
  · simp [degree, hsv, htv, hf]

end Turns.Pressure.Sweep
