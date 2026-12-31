import Turns.ReversalNormCalcRun

/-! # Exact, integer-only checks of the coefficient table

The seven checks run sequentially to keep peak memory down.
-/

namespace Turns.ReversalNorm
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem check0 : Passes 0 := by decide +kernel
private theorem check1 : Passes 1 := by decide +kernel
private theorem check2 : Passes 2 := by decide +kernel
private theorem check3 : Passes 3 := by decide +kernel
private theorem check4 : Passes 4 := by decide +kernel
private theorem check5 : Passes 5 := by decide +kernel
private theorem check6 : Passes 6 := by decide +kernel

theorem packed_eq_table (j : Fin 7) (n : ℕ) (hn : n ≤ 72) :
    ghostTable j n = -(packedGhost j n : ℤ) := by
  have h : Passes j := by
    obtain ⟨j,hj⟩ := j
    cases j
    · exact check0
    rename_i j
    cases j
    · exact check1
    rename_i j
    cases j
    · exact check2
    rename_i j
    cases j
    · exact check3
    rename_i j
    cases j
    · exact check4
    rename_i j
    cases j
    · exact check5
    rename_i j
    cases j
    · exact check6
    omega
  exact h ⟨n,Nat.lt_succ_of_le hn⟩

end Turns.ReversalNorm
