import Turns.ReversalStraightLimitNorm

/-!
# The two alternatives at the straight boundary

The letter `E` denotes equality of the first scale and the pressure scale.
The argument works in an arbitrary residue field of characteristic three.
Only the residue `s` of the rational multiplier needs to be fixed by Frobenius.
-/

namespace Turns.Reversal.Straight
open PowerSeries

variable {K : Type*} [Field K] [CharP K 3]

/-- The divided logarithmic derivative equations force a union of two
coordinate strata. Rows 2 and 5 are used only on their specified branches. -/
theorem derivative_strata {E : Prop} {R D C s : K}
    (hs : s ^ 3 = s) (hstrict : ¬E → s = 0)
    (h₂ : E → D*C + C^2 = 2*s) (h₃ : C^3 = s)
    (h₄ : -R*D*C^2 + R*C^3 - D^3*C + D*C^3 = s)
    (h₅ : C = 0 → R*D^4 = 0) (h₆ : -C^3*(R^3 + D^3 + C^3) = s) :
    C = 0 ∧ s = 0 ∧ (R = 0 ∨ D = 0) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hc : C = s := frobenius_inj K 3 (show C^3 = s^3 from h₃.trans hs.symm)
  have hc3 := h₃.trans hc.symm
  have hc0 : C = 0 := by
    by_contra h
    have hE : E := by
      by_contra hn
      exact h (hc.trans (hstrict hn))
    have hdc : D + C = -1 := by
      apply mul_right_cancel₀ h
      linear_combination h₂ hE + C*h3 - 2*hc
    have hdc3 : D^3 + C^3 = -1 := by
      rw [← add_pow_char, hdc]
      ring
    have hd3 : D^3 = D := by linear_combination hdc3 - hdc - hc3
    have hr : R = 0 := by
      have hR : R^3 = 0 := by
        apply mul_left_cancel₀ h
        rw [mul_zero]
        nth_rw 1 [hc3] at h₆
        linear_combination -h₆ - C*hdc3 + hc
      exact eq_zero_of_pow_eq_zero hR
    rw [hr, hc3, hd3] at h₄
    apply h
    linear_combination hc - h₄
  refine ⟨hc0, hc.symm.trans hc0, ?_⟩
  exact (mul_eq_zero.mp (h₅ hc0)).imp_right eq_zero_of_pow_eq_zero

/-- Strictness of the straight scale, assuming the limiting determinant
identities and derivative rows. The two norm obstructions use the physical
exponential over the given residue field. -/
theorem limit_strict {E : Prop} {R D e C s : K} {N : K⟦X⟧}
    (he : e = D) (hne : R ≠ 0 ∨ D ≠ 0 ∨ e ≠ 0 ∨ C ≠ 0)
    (hs : s ^ 3 = s) (hstrict : ¬E → s = 0)
    (h₂ : E → D*C + C^2 = 2*s) (h₃ : C^3 = s)
    (h₄ : -R*D*C^2 + R*C^3 - D^3*C + D*C^3 = s)
    (h₅ : C = 0 → R*D^4 = 0) (h₆ : -C^3*(R^3 + D^3 + C^3) = s)
    (hN : C = 0 → R = 0 → N = normModel D)
    (hOne : C = 0 → D = 0 → N = 1)
    (hBelow : ¬E → N = 1) (hEq : E → Target N) :
    ¬E ∧ D = 0 ∧ e = 0 ∧ C = 0 ∧ R ≠ 0 := by
  obtain ⟨hC,_,hrd⟩ := derivative_strata hs hstrict h₂ h₃ h₄ h₅ h₆
  have hd : D = 0 := by
    by_contra hd
    have hnorm := hN hC (hrd.resolve_right hd)
    by_cases h : E
    · exact not_target_normModel D (hnorm ▸ hEq h)
    · exact normModel_ne_one hd (hnorm.symm.trans (hBelow h))
  have hnorm := hOne hC hd
  have hE : ¬E := fun h => not_target_one (K := K) (hnorm ▸ hEq h)
  exact ⟨hE, hd, he.trans hd, hC, by simpa [he,hd,hC] using hne⟩

end Turns.Reversal.Straight
