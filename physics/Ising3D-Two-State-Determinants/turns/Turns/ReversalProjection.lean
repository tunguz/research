import Turns.AxisLog
import Mathlib.Algebra.Module.Rat

/-!
# Separation of a formal norm

Place a marker X on total parameter degree. The coefficients may still
carry all the separate parameters. The two additive groups represent proper
fractions at the chosen group of roots, and the complementary fractions.
The proper part need not contain 1. The recursion uses no division.
-/
noncomputable section
namespace Turns.Projection

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- All products remain in the ambient localization. The decomposition
may be restricted to that localization even when R is a larger ring. -/
structure Split (R : Type*) [CommRing R] where
  ambient : Subring R
  left : AddSubgroup R
  right : AddSubgroup R
  lmem : ∀ {a}, a ∈ left → a ∈ ambient
  rmem : ∀ {b}, b ∈ right → b ∈ ambient
  lmul : ∀ {a b}, a ∈ left → b ∈ left → a * b ∈ left
  rmul : ∀ {a b}, a ∈ right → b ∈ right → a * b ∈ right
  disjoint : ∀ {a}, a ∈ left → a ∈ right → a = 0
  exists_part : ∀ z ∈ ambient, ∃ a ∈ left, z - a ∈ right

namespace Split

variable (S : Split R)

/-- Only the restriction to the ambient ring has mathematical significance. -/
def part (z : R) : R := by
  classical
  exact if h : z ∈ S.ambient then (S.exists_part z h).choose else 0

theorem part_mem {z : R} (hz : z ∈ S.ambient) :
    S.part z ∈ S.left ∧ z - S.part z ∈ S.right := by
  rw [part, dite_eq_left hz]
  exact (S.exists_part z hz).choose_spec

theorem unique {a b c d : R} (ha : a ∈ S.left) (hb : b ∈ S.right)
    (hc : c ∈ S.left) (hd : d ∈ S.right) (h : a + b = c + d) :
    a = c ∧ b = d := by
  have ht : a - c = d - b := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm c]
  have hz : a - c = 0 :=
    S.disjoint (S.left.sub_mem ha hc) (by rw [ht]; exact S.right.sub_mem hd hb)
  rw [sub_eq_zero.mp hz] at h ⊢
  exact ⟨rfl, add_left_cancel h⟩

theorem part_add {a b : R} (ha : a ∈ S.left) (hb : b ∈ S.right) :
    S.part (a + b) = a := by
  obtain ⟨h₁,h₂⟩ := S.part_mem (S.ambient.add_mem (S.lmem ha) (S.rmem hb))
  exact (S.unique h₁ h₂ ha hb (add_sub_cancel _ _)).1

/-- The remainder at degree n+1 after the lower-degree products have been removed. -/
def rem (Z : R⟦X⟧) (n : ℕ) : R :=
  coeff (n+1) Z - match n with
    | 0 => 0
    | m + 1 => ∑ i ∈ (antidiagonal m).attach,
        S.part (rem Z i.val.1) * (rem Z i.val.2 - S.part (rem Z i.val.2))
termination_by n
decreasing_by
  all_goals
    have h := mem_antidiagonal.mp i.property
    omega

def A (Z : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun i => S.part (S.rem Z i)

def B (Z : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun i => S.rem Z i - S.part (S.rem Z i)

theorem rem_zero (Z : R⟦X⟧) : S.rem Z 0 = coeff 1 Z := by
  rw [rem, sub_zero]

theorem rem_succ (Z : R⟦X⟧) (n : ℕ) :
    S.rem Z (n+1) = coeff (n+2) Z - coeff n (S.A Z * S.B Z) := by
  rw [rem, coeff_mul]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [A, B, coeff_mk]

theorem rem_mem {Z : R⟦X⟧} (hz : ∀ n, coeff (n+1) Z ∈ S.ambient) (n : ℕ) :
    S.rem Z n ∈ S.ambient := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [rem_zero]; exact hz _
    | succ m =>
      rw [rem_succ, coeff_mul]
      refine S.ambient.sub_mem (hz _) (S.ambient.sum_mem ?_)
      intro ij hij
      have h := mem_antidiagonal.mp hij
      rw [A, B, coeff_mk, coeff_mk]
      exact S.ambient.mul_mem (S.lmem (S.part_mem (ih ij.1 (by omega))).1)
        (S.rmem (S.part_mem (ih ij.2 (by omega))).2)

theorem factors {Z : R⟦X⟧} (hZ : constantCoeff Z = 1) :
    Z = (1 + X * S.A Z) * (1 + X * S.B Z) := by
  rw [show (1 + X * S.A Z) * (1 + X * S.B Z) =
    1 + X * (S.A Z + S.B Z + X * (S.A Z * S.B Z)) by ring]
  apply PowerSeries.ext
  rintro (_ | n)
  · simp [hZ]
  rw [map_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_succ_X_mul, map_add, map_add]
  have h : coeff n (S.A Z) + coeff n (S.B Z) = S.rem Z n := by
    rw [A, B, coeff_mk, coeff_mk, add_sub_cancel]
  rw [h]
  cases n with
  | zero => simp [rem_zero]
  | succ m => rw [coeff_succ_X_mul, rem_succ, sub_add_cancel]

theorem factors_mem {Z : R⟦X⟧} (hz : ∀ n, coeff (n+1) Z ∈ S.ambient) (n : ℕ) :
    coeff n (S.A Z) ∈ S.left ∧ coeff n (S.B Z) ∈ S.right := by
  rw [A, B, coeff_mk, coeff_mk]
  exact S.part_mem (S.rem_mem hz n)

theorem factors_unique {Z a b : R⟦X⟧}
    (hz : ∀ n, coeff (n+1) Z ∈ S.ambient)
    (ha : ∀ n, coeff n a ∈ S.left) (hb : ∀ n, coeff n b ∈ S.right)
    (he : Z = (1 + X * a) * (1 + X * b)) :
    a = S.A Z ∧ b = S.B Z := by
  have hc : constantCoeff Z = 1 := by simp [he]
  have h : a + b + X * (a * b) = S.A Z + S.B Z + X * (S.A Z * S.B Z) := by
    have e := he.symm.trans (S.factors hc)
    rw [show (1 + X * a) * (1 + X * b) = 1 + X * (a + b + X * (a * b)) by ring,
      show (1 + X * S.A Z) * (1 + X * S.B Z) =
        1 + X * (S.A Z + S.B Z + X * (S.A Z * S.B Z)) by ring] at e
    apply PowerSeries.ext
    intro n
    simpa only [coeff_succ_X_mul] using congrArg (coeff (n+1)) (add_left_cancel e)
  have hall (n : ℕ) : coeff n a = coeff n (S.A Z) ∧ coeff n b = coeff n (S.B Z) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨ha',hb'⟩ := S.factors_mem hz n
      apply S.unique (ha n) (hb n) ha' hb'
      have hh := congrArg (coeff n) h
      simp only [map_add] at hh
      suffices hc' : coeff n (X * (a * b)) = coeff n (X * (S.A Z * S.B Z)) by
        rw [hc'] at hh
        exact add_right_cancel hh
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hm := mem_antidiagonal.mp hij
        rw [(ih ij.1 (by omega)).1, (ih ij.2 (by omega)).2]
  exact ⟨PowerSeries.ext fun n => (hall n).1, PowerSeries.ext fun n => (hall n).2⟩

end Split
end Turns.Projection
