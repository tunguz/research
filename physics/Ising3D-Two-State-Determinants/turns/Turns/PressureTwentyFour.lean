import Turns.PressureSweepBridge
import Turns.PressureSweepProof

/-!
# The pressure exponential modulo three through degree twenty-four

The two quotient sweeps count rotation-invariant even subgraphs. They
supply all eight inputs to the finite test for the degree-24 congruence.
-/

namespace Turns.Pressure

theorem fixedCount_eq (m : ℕ) (hm : m = 4 ∨ m = 5) (j : ℕ) (hj : j ≤ 4) :
    fixedCount m j = (readCount m j : ℤ) := by
  classical
  have hc : (sweepEdges m).reverse.toFinset.card < 102 := by
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    rw [List.length_reverse]
    exact size_edges m hm
  rw [fixedCount_sweep m hm j, readCount, Sweep.run_eq _ _ (by decide) (by decide)
    _ (valid_edges m hm), subgraph_digit _ _ 102 918 _ hc (by omega)]

theorem fixed_four :
    [fixedCount 4 1, fixedCount 4 2, fixedCount 4 3, fixedCount 4 4] =
      [3, 49, 351, 2501] := by
  have h := congrArg (List.map (fun k : ℕ ↦ (k : ℤ))) counts4
  rw [fixedCount_eq 4 (by decide) 1 (by decide), fixedCount_eq 4 (by decide) 2 (by decide),
    fixedCount_eq 4 (by decide) 3 (by decide), fixedCount_eq 4 (by decide) 4 (by decide)]
  exact h

theorem fixed_five :
    [fixedCount 5 1, fixedCount 5 2, fixedCount 5 3, fixedCount 5 4] =
      [4, 102, 924, 10554] := by
  have h := congrArg (List.map (fun k : ℕ ↦ (k : ℤ))) counts5
  rw [fixedCount_eq 5 (by decide) 1 (by decide), fixedCount_eq 5 (by decide) 2 (by decide),
    fixedCount_eq 5 (by decide) 3 (by decide), fixedCount_eq 5 (by decide) 4 (by decide)]
  exact h

/-- Residue of the normalised logarithmic derivative at degree 24. -/
theorem z_twenty_four : z 24 % 3 = 0 := z24_of_fixed_counts fixed_four fixed_five

/-- Complete expansion of the pressure exponential modulo three to degree 24. -/
theorem exp_mod_three_le_twenty_four (n : ℕ) (hn : n ≤ 24) :
    PowerSeries.coeff n Euler.pressureUnit % 3 =
      if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 :=
  exp_mod_three_of_z24 z_twenty_four n hn

/-- The next five coefficients vanish modulo three by parity and divisibility
of the logarithmic derivative. -/
theorem exp_mod_three_le_twenty_nine (n : ℕ) (hn : n ≤ 29) :
    PowerSeries.coeff n Euler.pressureUnit % 3 =
      if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 := by
  rcases le_or_gt n 24 with h | h
  · exact exp_mod_three_le_twenty_four n h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hl : 13 ≤ k := by omega
    have hu : k ≤ 14 := by omega
    have hd := exp_dvd (2*k)
    interval_cases k <;> norm_num at hd ⊢ <;> omega
  · rw [exp_odd]
    decide

/-- Only the degree-22 row of the normalized pressure table remains
unchecked modulo three. All other rows, including degree 24, are certified. -/
theorem z_table_mod_three (n : ℕ) (hn : n ≤ 24) (hne : n ≠ 22) :
    z n % 3 = Residue.pressure n % 3 := by
  rcases le_or_gt n 20 with hl | hl
  · rw [z_table_le_twenty n hl]
  rcases (by omega : n = 21 ∨ n = 23 ∨ n = 24) with rfl | rfl | rfl
  · rw [show 21 = 2*10+1 from rfl, Euler.z_table_odd 10 (by decide)]
  · rw [show 23 = 2*11+1 from rfl, Euler.z_table_odd 11 (by decide)]
  · rw [z_twenty_four]
    decide

/-- The cyclic elimination targets computed directly from the pressure
under the remaining degree-22 residue assumption. -/
theorem target_of_z22 (h22 : z 22 % 3 = 2) (q : ℤ) (n : ℕ) (hn : n ≤ 24) :
    Residue.target q n =
      if n = 18 then (((q * z 18 - (q * z 6)^3) / 3 : ℤ) : ZMod 3)
      else ((q * z n : ℤ) : ZMod 3) := by
  rw [Residue.target]
  split
  · rw [← divided_target q, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  · apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
    apply Int.ModEq.mul_left
    by_cases h : n = 22
    · subst n
      exact h22.symm
    · exact (z_table_mod_three n hn h).symm

end Turns.Pressure
