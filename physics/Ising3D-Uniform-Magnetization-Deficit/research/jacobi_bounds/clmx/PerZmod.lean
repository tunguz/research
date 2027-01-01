import PerBase

/-! A doubled periodic coordinate is a copy of the original coordinate
with a sheet bit. A forward step switches sheets exactly at the seam. -/
noncomputable section
namespace Ising3D.Per

private def sheet (n : ℕ) (a : ZMod n × Bool) : ZMod (2*n) :=
  ((a.1.val + (if a.2 then n else 0) : ℕ) : ZMod (2*n))

private theorem sheet_val (n : ℕ) [NeZero n] (i : ZMod n) (b : Bool) :
    (sheet n (i,b)).val = i.val + (if b then n else 0) := by
  apply ZMod.val_natCast_of_lt
  have hi := ZMod.val_lt i
  cases b <;> simp <;> omega

private theorem sheet_injective (n : ℕ) [NeZero n] : Function.Injective (sheet n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ heq
  have h := congrArg ZMod.val heq
  rw [sheet_val, sheet_val] at h
  have hi := ZMod.val_lt i
  have hj := ZMod.val_lt j
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  all_goals first | omega | exact Prod.ext (ZMod.val_injective n (show i.val = j.val by omega)) rfl

/-- Index the two sheets by a periodic coordinate and a bit. -/
def zsplit (n : ℕ) [NeZero n] : ZMod n × Bool ≃ ZMod (2*n) :=
  Equiv.ofBijective (sheet n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sheet_injective n, by simp [ZMod.card, Nat.mul_comm]⟩)

/-- The positive step out of the last site crosses the seam. -/
def flipBit (n : ℕ) [NeZero n] (i : ZMod n) : Bool := decide (i.val + 1 = n)

theorem zsplit_step (n : ℕ) [NeZero n] (i : ZMod n) (b : Bool) :
    zsplit n (i+1, b ^^ flipBit n i) = zsplit n (i,b) + 1 := by
  change sheet n (i+1, b ^^ flipBit n i) = sheet n (i,b) + 1
  have hval : (i+1).val = (i.val+1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hi := ZMod.val_lt i
  by_cases hc : i.val + 1 = n
  · rw [hc, Nat.mod_self] at hval
    have hb : flipBit n i = true := by simp [flipBit, hc]
    rw [hb]
    cases b
    · change (((i+1).val+n : ℕ) : ZMod (2*n)) = ((i.val+0 : ℕ) : ZMod (2*n)) + 1
      rw [hval, Nat.zero_add, Nat.add_zero, ← Nat.cast_add_one, hc]
    · change (((i+1).val+0 : ℕ) : ZMod (2*n)) = ((i.val+n : ℕ) : ZMod (2*n)) + 1
      rw [hval, Nat.add_zero, Nat.cast_zero, ← Nat.cast_add_one,
        show i.val+n+1=2*n by omega, ZMod.natCast_self]
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega)] at hval
    cases b <;> simp [sheet, flipBit, hc, hval]
    ring

end Ising3D.Per
