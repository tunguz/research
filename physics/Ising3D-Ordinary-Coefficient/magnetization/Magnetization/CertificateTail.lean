import Ising.Shared.Foundations.Prelude

/-!
# Inner boundary of the harmonic majorant

Bound the odd powers in §5 starting with the coefficient of degree five.
The estimates hold on any disk of squared radius strictly below one.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

/-- The normalized central coefficient decreases with the order. -/
theorem central_antitone :
    Antitone (fun l : ℕ ↦ (1 / 4 : ℝ) ^ l * l.centralBinom) := by
  apply antitone_nat_of_succ_le
  intro l
  have h : (l + 1).centralBinom ≤ 4 * l.centralBinom := by
    apply le_of_mul_le_mul_left _ (show 0 < l + 1 by omega)
    rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : ((l + 1).centralBinom : ℝ) ≤ 4 * (l.centralBinom : ℝ) := by exact_mod_cast h
  linarith

/-- Coefficient of degree `2*l+1` multiplied by the degree. -/
def scaledCoeff (l : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ l * l.centralBinom *
    (4.2 + 0.275 * (2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1))

theorem scaledCoeff_bound {l : ℕ} (hl : 2 ≤ l) :
    0 ≤ scaledCoeff l ∧ scaledCoeff l ≤ (3 * 4.2 + 5 * 0.275) / 8 := by
  have h₂ : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  have hd : 0 < 2 * (l : ℝ) - 1 := by linarith
  have hc : (1 / 4 : ℝ) ^ l * l.centralBinom ≤ 3 / 8 := by
    refine (central_antitone hl).trans ?_
    norm_num [show Nat.centralBinom 2 = 6 by decide]
  have hr : 0.275 * (2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1) ≤ 0.275 * 5 / 3 := by
    rw [div_le_iff₀ hd]
    linarith
  unfold scaledCoeff
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 / 8 * (4.2 + 0.275 * 5 / 3) :=
      mul_le_mul hc (add_le_add_right hr _) (by positivity) (by norm_num)
    _ = _ := by norm_num

/-- Controlling the imaginary part keeps the bound sharp at the two real endpoints. -/
theorem im_pow_bound (w : ℂ) (n : ℕ) :
    |(w ^ (n + 1)).im| ≤ ((n : ℝ) + 1) * ‖w‖ ^ n * |w.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ w (n + 1), Complex.mul_im, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ‖w ^ (n + 1)‖ * |w.im| + (((n : ℝ) + 1) * ‖w‖ ^ n * |w.im|) * ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
          (mul_le_mul ih (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
      _ = _ := by rw [norm_pow, pow_succ]; ring

/-- Imaginary part of the tail term of index `l = j + 2`. -/
def tailTerm (w : ℂ) (j : ℕ) : ℝ :=
  let l := j + 2
  scaledCoeff l / (2 * (l : ℝ) + 1) * (w ^ (2 * l + 1)).im

theorem tailTerm_bound {w : ℂ} {R : ℝ} (hw : ‖w‖ ^ 2 ≤ R) (j : ℕ) :
    |tailTerm w j| ≤ 9 / 5 * R ^ 2 * |w.im| * R ^ j := by
  let l := j + 2
  have hl : 2 ≤ l := Nat.le_add_left _ _
  have hR : 0 ≤ R := (sq_nonneg _).trans hw
  obtain ⟨hc₀, hc⟩ := scaledCoeff_bound hl
  have hc' : scaledCoeff l ≤ 9 / 5 := hc.trans (by norm_num)
  have hpos : 0 < 2 * (l : ℝ) + 1 := by positivity
  have hpow := im_pow_bound w (2 * l)
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_mul] at hpow
  change |scaledCoeff l / (2 * (l : ℝ) + 1) * (w ^ (2 * l + 1)).im| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg hc₀ hpos.le)]
  calc
    _ ≤ scaledCoeff l / (2 * (l : ℝ) + 1) *
        ((2 * (l : ℝ) + 1) * (‖w‖ ^ 2) ^ l * |w.im|) :=
      mul_le_mul_of_nonneg_left hpow (div_nonneg hc₀ hpos.le)
    _ = scaledCoeff l * (‖w‖ ^ 2) ^ l * |w.im| := by field_simp
    _ ≤ 9 / 5 * R ^ l * |w.im| := by gcongr
    _ = _ := by rw [show l = j + 2 from rfl, pow_add]; ring

/-- Absolute convergence and the geometric majorant for all the terms with `l ≥ 2`. -/
theorem tail_bound {w : ℂ} {R : ℝ} (hw : ‖w‖ ^ 2 ≤ R) (hR : R < 1) :
    Summable (fun j : ℕ ↦ |tailTerm w j|) ∧
      (∑' j : ℕ, |tailTerm w j|) ≤ 9 / 5 * R ^ 2 / (1 - R) * |w.im| := by
  have hgeom := (hasSum_geometric_of_lt_one ((sq_nonneg _).trans hw) hR).mul_left
    (9 / 5 * R ^ 2 * |w.im|)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (tailTerm_bound hw) hgeom.summable
  refine ⟨hs, (hs.tsum_le_tsum (tailTerm_bound hw) hgeom.summable).trans_eq ?_⟩
  rw [hgeom.tsum_eq, div_eq_mul_inv (9 / 5 * R ^ 2)]
  ring

end Magnetization.Certificate.Inner
