import Magnetization.Rate

/-!
# Optimizing the short- and long-connection estimate

Appendix A chooses a *single integer* cut-off for the two terms in the
susceptibility bound. Rounding up costs at most a factor two in the radius.
-/

namespace Magnetization

/-- An integer radius suffices for the field response rate when `0 < h ≤ 1`. -/
theorem radius_bound {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ R : ℕ, 0 < R ∧ h * (R : ℝ) ^ 2 + Real.sqrt (Real.log (Real.exp 1 * R) / R) ≤
      8 * fieldRate h := by
  obtain ⟨h₀, h₁⟩ := hh
  let L := Real.log (Real.exp 1 / h)
  have hL : L = 1 - Real.log h := by
    unfold L
    rw [Real.log_div (Real.exp_pos _).ne' h₀.ne', Real.log_exp]
  have hL₁ : 1 ≤ L := by linarith [Real.log_nonpos h₀.le h₁]
  have hL₀ : 0 < L := by linarith
  let x := h ^ (-(2 : ℝ) / 5) * L ^ ((1 : ℝ) / 5)
  have hx₁ : 1 ≤ x :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h₀ h₁ (by norm_num))
      (Real.one_le_rpow hL₁ (by norm_num))
  have hx : 0 < x := by linarith
  let R := ⌈x⌉₊
  have hR : 0 < R := Nat.ceil_pos.mpr hx
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast hR
  have hlo : x ≤ (R : ℝ) := Nat.le_ceil _
  have hhi : (R : ℝ) ≤ 2 * x :=
    (Nat.ceil_lt_add_one hx.le).le.trans (by linarith)
  have hrate : fieldRate h = h ^ ((1 : ℝ) / 5) * L ^ ((2 : ℝ) / 5) := rfl
  have hp : 0 < fieldRate h := by rw [hrate]; positivity
  -- Balancing the two terms gives two exact identities at the real radius.
  have hshort : h * x ^ 2 = fieldRate h := by
    rw [hrate]
    unfold x
    rw [mul_pow, ← Real.rpow_mul_natCast h₀.le, ← Real.rpow_mul_natCast hL₀.le,
      ← mul_assoc]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one h]
    rw [← Real.rpow_add h₀]
    norm_num
  have hlong : fieldRate h ^ 2 * x = L := by
    rw [hrate]
    unfold x
    rw [mul_pow, ← Real.rpow_mul_natCast h₀.le, ← Real.rpow_mul_natCast hL₀.le,
      mul_mul_mul_comm, ← Real.rpow_add h₀, ← Real.rpow_add hL₀]
    norm_num
  have hlog : Real.log (Real.exp 1 * R) ≤ 4 * L := by
    rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp]
    refine (add_le_add_right (Real.log_le_log hR₀ hhi) _).trans ?_
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
    unfold x
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow h₀, Real.log_rpow hL₀]
    linarith [Real.log_le_sub_one_of_pos hL₀,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨R, hR, ?_⟩
  have h₁ : h * (R : ℝ) ^ 2 ≤ 4 * fieldRate h := by
    calc
      _ ≤ h * (2 * x) ^ 2 := by gcongr
      _ = 4 * fieldRate h := by rw [← hshort]; ring
  have h₂ : Real.sqrt (Real.log (Real.exp 1 * R) / R) ≤ 2 * fieldRate h := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hR₀).mpr ?_⟩
    calc
      _ ≤ 4 * L := hlog
      _ = (2 * fieldRate h) ^ 2 * x := by rw [← hlong]; ring
      _ ≤ (2 * fieldRate h) ^ 2 * R := by gcongr
  linarith

end Magnetization
