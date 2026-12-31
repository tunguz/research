import Turns.PressureTransferLog

/-! # Compatibility of box logarithmic coefficients with reduction modulo three -/

namespace Turns.Pressure

-- A transparent copy of the private recursion in PressureTransferLog.
-- The instance used below agrees definitionally with boxLogScaled.
private def residueLog (c : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let d := residueLog c n
    fun i ↦ if i = n + 1 then
      ((n + 1 : ℕ) : ℤ) * c (n + 1) -
        ((List.range n).map fun p ↦ d (p + 1) * c (n - p)).sum
    else d i

private theorem map_sum_mod3 (f g : ℕ → ℤ) (h : ∀ i, f i ≡ g i [ZMOD 3])
    (l : List ℕ) : (l.map f).sum ≡ (l.map g).sum [ZMOD 3] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h i).add ih

private theorem residueLog_congr {c d : ℕ → ℕ} (n : ℕ)
    (h : ∀ i ≤ n, (c i : ℤ) ≡ (d i : ℤ) [ZMOD 3]) (j : ℕ) :
    residueLog c n j ≡ residueLog d n j [ZMOD 3] := by
  induction n generalizing j with
  | zero => exact Int.ModEq.refl _
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    simp only [residueLog]
    split
    · apply Int.ModEq.sub
      · exact (Int.ModEq.refl _).mul (h _ le_rfl)
      · apply map_sum_mod3
        intro i
        exact (he _).mul (h _ (by omega))
    · exact he _

theorem boxLogScaled_mod3 {c d : ℕ → ℕ} (h : ∀ i ≤ 11, c i % 3 = d i % 3) :
    boxLogScaled 11 c % 3 = boxLogScaled 11 d % 3 := by
  have hi (i : ℕ) (hi : i ≤ 11) : (c i : ℤ) ≡ (d i : ℤ) [ZMOD 3] := by
    unfold Int.ModEq
    exact_mod_cast h i hi
  exact residueLog_congr 11 hi 11

end Turns.Pressure
