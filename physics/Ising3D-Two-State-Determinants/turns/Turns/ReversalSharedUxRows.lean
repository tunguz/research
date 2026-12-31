import Turns.ReversalSharedUxCheck

/-!
# Shared-eigenvalue exclusion from the unscaled rows alone

The eighteenth row is used in the first scale comparison. The remaining
identities, of degrees six through sixteen, pass to the shifted chart
after proving that the divisor is nonzero.
-/
namespace Turns.Reversal.Shared.Ux
variable {K : Type*} [NormedField K] [CharZero K]

omit [CharZero K] in
lemma original_recenter {E θ : K} (r i y : K) (hb : E*θ ≠ 0) :
    (recenter E θ r i y).original = entry E θ r i := by
  have h := pow_ne_zero 2 hb
  simp [X.original, entry, recenter, add_sub_cancel, mul_div_cancel₀, h]

lemma shift {E θ : K} (r i y : K) (hb : E*θ ≠ 0)
    {p l : List Mon} {z : ℤ} {k : ℕ} (h : check p l z k = true) :
    eval (entry E θ r i) p - (z:K)*y^k * eval (entry E θ r i) P4 =
      (E*θ)^4 * eval (recenter E θ r i y) l := by
  have e := check_eq h (recenter E θ r i y)
  rw [original_recenter r i y hb] at e
  exact e

lemma shift_zero {E θ : K} (r i y : K) (hb : E*θ ≠ 0)
    {p l : List Mon} {z : ℤ} {k : ℕ} (h : check p l z k = true)
    (hp : eval (entry E θ r i) p = (z:K)*y^k * eval (entry E θ r i) P4) :
    eval (recenter E θ r i y) l = 0 :=
  (mul_eq_zero.mp ((shift r i y hb h).symm.trans (sub_eq_zero.mpr hp))).resolve_left
    (pow_ne_zero 4 hb)

structure Raw (E θ r i y : K) : Prop extends Initial (entry E θ r i) y where
  twelfth : eval (entry E θ r i) P12 = 24044 * y^4 * eval (entry E θ r i) P4
  sixteen : eval (entry E θ r i) P16 = 6019677 * y^6 * eval (entry E θ r i) P4

variable [IsUltrametricDist K]

theorem raw_excluded_of_cases (h₃ : ‖(3:K)‖ < 1) (E θ r i y : K) (he : ‖E‖ ≤ 1)
    (ht : 0 < ‖θ‖) (ht1 : ‖θ‖ < 1) (hr : ‖r‖ < 1) (hi : ‖i‖ < 1)
    (h : Raw E θ r i y)
    (unit_case : ∀ {x : X K}, Small x → ‖x.e‖ = 1 → ShortScaled x → False)
    (nonunit_case : ∀ {x : X K}, Small x → ‖x.e‖ < 1 → ShortScaled x → False) : False := by
  refine excluded h₃ E θ r i y he ht ht1 hr hi ⟨h.toInitial, fun hb => ?_⟩ unit_case nonunit_case
  constructor
  · exact shift_zero r i y hb check6 (by norm_num; exact h.sixth)
  · exact shift_zero r i y hb check8 (by norm_num; exact h.eighth)
  · exact shift_zero r i y hb check10 (by norm_num; exact h.tenth)
  · exact shift_zero r i y hb check12 (by norm_num; exact h.twelfth)
  · exact shift_zero r i y hb check14 (by norm_num; exact h.fourteenth)
  · exact shift_zero r i y hb check16 (by norm_num; exact h.sixteen)

end Turns.Reversal.Shared.Ux
