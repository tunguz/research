import Turns.CycleFiniteIdentity
import Turns.CycleFiniteChecks

/-!
# Finite residue exclusions using the reduced table

The only computed rows needed after removing the solved sixth equation
are 4, 8, 10, 12, 14, 18 and 24. In particular the degree-22 pressure
residue plays no role in the six unit certificates.
-/
namespace Turns.CycleFinite
open Residue MvPolynomial

set_option maxHeartbeats 2000000

private theorem unit_goal : unitGoal.poly = (X .d : Poly) ^ 12 := by
  simp [unitGoal, D, Formula.poly, term]

private theorem zero_goal_x : (zeroGoal X₁).poly = (X .x : Poly) ^ 15 := by
  simp [zeroGoal, X₁, Formula.poly, term]

private theorem zero_goal_y : (zeroGoal Y₁).poly = (X .y : Poly) ^ 15 := by
  simp [zeroGoal, Y₁, Formula.poly, term]

private theorem nz_goal_a :
    (nzGoal A 2).poly = X .c ^ 11 * (X .a - X .c) ^ 11 := by
  simp [nzGoal, C₁, A, numeral, Formula.poly, term, two_eq, sub_eq_add_neg]

private theorem nz_goal_b :
    (nzGoal B 1).poly = X .c ^ 11 * (X .b + X .c) ^ 11 := by
  simp [nzGoal, C₁, B, numeral, Formula.poly, term]

private theorem nz_goal_x :
    (nzGoal X₁ 2).poly = X .c ^ 11 * (X .x - X .c) ^ 11 := by
  simp [nzGoal, C₁, X₁, numeral, Formula.poly, term, two_eq, sub_eq_add_neg]

private theorem nz_goal_y :
    (nzGoal Y₁ 1).poly = X .c ^ 11 * (X .y + X .c) ^ 11 := by
  simp [nzGoal, C₁, Y₁, numeral, Formula.poly, term]

variable {R : ℕ → Poly}

private theorem units (h : fitsRows R) (s : ℕ) (hs : s = 0 ∨ s = 22)
    (q : ℤ) (hq : q ∈ ([1,2,4,5,7,8] : List ℤ)) :
    X .d ^ 12 ∈ rowIdeal R q s := by
  rw [← unit_goal]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked h 24 1 s false cofsUnit1 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit1
  · exact checked h 24 2 s false cofsUnit2 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit2
  · exact checked h 24 4 s false cofsUnit4 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit4
  · exact checked h 24 5 s false cofsUnit5 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit5
  · exact checked h 24 7 s false cofsUnit7 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit7
  · exact checked h 24 8 s false cofsUnit8 unitGoal 33 23
      (by rcases hs with rfl | rfl <;> decide +kernel) checkUnit8

private theorem branch4 (h : fitsRows R) :
    ZeroCertificates (rowIdeal R 0 4) := by
  constructor
  · rw [← zero_goal_x]
    exact checked h 15 0 4 true cofsNo1X (zeroGoal X₁) 22 18
      (by decide +kernel) checkNo1X
  · rw [← zero_goal_y]
    exact checked h 15 0 4 true cofsNo1Y (zeroGoal Y₁) 22 18
      (by decide +kernel) checkNo1Y
  · rw [← nz_goal_a]
    exact checked h 22 0 4 false cofsYes1A (nzGoal A 2) 29 19
      (by decide +kernel) checkYes1A
  · rw [← nz_goal_b]
    exact checked h 22 0 4 false cofsYes1B (nzGoal B 1) 29 19
      (by decide +kernel) checkYes1B
  · rw [← nz_goal_x]
    exact checked h 22 0 4 false cofsYes1X (nzGoal X₁ 2) 29 19
      (by decide +kernel) checkYes1X
  · rw [← nz_goal_y]
    exact checked h 22 0 4 false cofsYes1Y (nzGoal Y₁ 1) 29 19
      (by decide +kernel) checkYes1Y

private theorem branch18 (h : fitsRows R) :
    ZeroCertificates (rowIdeal R 0 18) := by
  constructor
  · rw [← zero_goal_x]
    exact checked h 15 0 18 true cofsNo2X (zeroGoal X₁) 22 18
      (by decide +kernel) checkNo2X
  · rw [← zero_goal_y]
    exact checked h 15 0 18 true cofsNo2Y (zeroGoal Y₁) 22 18
      (by decide +kernel) checkNo2Y
  · rw [← nz_goal_a]
    exact checked h 22 0 18 false cofsYes2A (nzGoal A 2) 29 19
      (by decide +kernel) checkYes2A
  · rw [← nz_goal_b]
    exact checked h 22 0 18 false cofsYes2B (nzGoal B 1) 29 19
      (by decide +kernel) checkYes2B
  · rw [← nz_goal_x]
    exact checked h 22 0 18 false cofsYes2X (nzGoal X₁ 2) 29 19
      (by decide +kernel) checkYes2X
  · rw [← nz_goal_y]
    exact checked h 22 0 18 false cofsYes2Y (nzGoal Y₁ 1) 29 19
      (by decide +kernel) checkYes2Y

theorem certificates_of_eq (h : ∀ n ∈ ([4,8,10,12,14,18,24] : List ℕ), R n = rows n) :
    Certificates R :=
  ⟨units h 0 (.inl rfl), branch4 h, branch18 h⟩

theorem certificates : Certificates rows := certificates_of_eq (fun _ _ => rfl)

theorem unit_short (q : ℤ) (hq : q ∈ ([1,2,4,5,7,8] : List ℤ)) :
    X .d ^ 12 ∈ rowIdeal rows q 22 :=
  units (fun _ _ => rfl) 22 (.inr rfl) q hq

end Turns.CycleFinite
