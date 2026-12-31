import Turns.CircuitWeights
import Turns.CircuitBinomial
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The denominator bound

We work directly over the rationals. Substituting a variable of valuation `β`
changes a coefficient's valuation by its degree times `β`. Thus the obstruction
can be stated without constructing an extension containing a particular scale.
-/

open Finset PowerSeries

namespace Turns.Circuit

noncomputable section

variable {p m d : ℕ} [hp : Fact p.Prime] {r w β : ℚ} {F : PowerSeries ℚ}

/-- The formal binomial power `(1 + F)^r` for `F` of constant coefficient zero. -/
def unitPower (r : ℚ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  (binomialSeries ℚ r).subst F

/-- Coefficientwise integrality after rescaling by an element of valuation `β`. -/
def ScaleIntegral (p : ℕ) (β : ℚ) (G : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, coeff n G ≠ 0 → 0 ≤ (padicValRat p (coeff n G) : ℚ) + n * β

/-- Every nonconstant term vanishes on reduction after the indicated scaling. -/
def ReducesToOne (p : ℕ) (β : ℚ) (G : PowerSeries ℚ) : Prop :=
  constantCoeff G = 1 ∧
    ∀ n : ℕ, 0 < n → coeff n G ≠ 0 → 0 < (padicValRat p (coeff n G) : ℚ) + n * β

theorem unitPower_constant (r : ℚ) (hF : constantCoeff F = 0) :
    constantCoeff (unitPower r F) = 1 := by
  rw [unitPower, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hF,
    ← coeff_zero_eq_constantCoeff_apply, coeff_binomialSeries_eq_binom]
  simp [binom]

theorem unitPower_sum (r : ℚ) (hF : constantCoeff F = 0) (n : ℕ) :
    ∃ s : Finset ℕ, coeff n (unitPower r F) =
      ∑ k ∈ s, binom r k * coeff n (F ^ k) ∧
      ∀ k, binom r k * coeff n (F ^ k) ≠ 0 → k ∈ s := by
  classical
  have hs := HasSubst.of_constantCoeff_zero' hF
  have hf := coeff_subst_finite' hs (binomialSeries ℚ r) n
  refine ⟨hf.toFinset, ?_, ?_⟩
  · rw [unitPower, coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
      (by rw [hf.coe_toFinset])]
    simp only [coeff_binomialSeries_eq_binom, smul_eq_mul]
  · intro k hk
    rw [hf.mem_toFinset, Function.mem_support, coeff_binomialSeries_eq_binom, smul_eq_mul]
    exact hk

/-- At degrees `pʲ d` there is a unique lowest binomial summand. -/
theorem unitPower_exact (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ))
    (hF : constantCoeff F = 0) (hd : 0 < d)
    (h : Initial p F w ((m : ℚ) + 1 / ((p : ℚ) - 1)) d) (j : ℕ) :
    coeff (p ^ j * d) (unitPower r F) ≠ 0 ∧
      (padicValRat p (coeff (p ^ j * d) (unitPower r F)) : ℚ) +
        ((p ^ j * d : ℕ) : ℚ) * w = 1 / ((p : ℚ) - 1) := by
  obtain ⟨s, hs, hmem⟩ := unitPower_sum r hF (p ^ j * d)
  have hpj : 0 < p ^ j := pow_pos hp.out.pos _
  have hb := (binom_bound hm hr hpj).1
  have hne := mul_ne_zero hb (h.pow (p ^ j)).nonzero
  rw [hs, ← eq_sub_iff_add_eq]
  refine valuation_sum_exact (hmem _ hne) hne ?_ ?_
  · rw [padicValRat.mul hb (h.pow (p ^ j)).nonzero, Int.cast_add]
    linarith only [binom_exact hm hr j, (h.pow (p ^ j)).exactVal]
  · intro k _ hk hprod
    have hc := right_ne_zero_of_mul hprod
    have hk₀ : 0 < k := Nat.pos_of_ne_zero fun heq =>
      hc (by rw [heq, pow_zero, coeff_one, ite_eq_right (Nat.mul_pos hpj hd).ne'])
    have hneq : p ^ j * d ≠ k * d := fun heq => hk (mul_right_cancel₀ hd.ne' heq.symm)
    rw [padicValRat.mul (left_ne_zero_of_mul hprod) hc, Int.cast_add]
    linarith only [(binom_bound hm hr hk₀).2, (h.pow k).other _ hneq hc]

/-- No smaller scale can make the entire series integral. -/
theorem unitPower_lower (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ))
    (hF : constantCoeff F = 0) (hd : 0 < d)
    (h : Initial p F w ((m : ℚ) + 1 / ((p : ℚ) - 1)) d)
    (hβ : ScaleIntegral p β (unitPower r F)) : w ≤ β := by
  by_contra! hlt
  have hpos := sub_pos.mpr hlt
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 / ((p : ℚ) - 1)) / (w - β))
  have hbig : j < p ^ j * d := calc
    j < 2 ^ j := Nat.lt_two_pow_self
    _ ≤ p ^ j := Nat.pow_le_pow_left hp.out.two_le j
    _ ≤ p ^ j * d := Nat.le_mul_of_pos_right _ hd
  have hgt := (div_lt_iff₀ hpos).mp (hj.trans (Nat.cast_lt.mpr hbig))
  obtain ⟨hne, he⟩ := unitPower_exact hm hr hF hd h j
  rw [mul_sub] at hgt
  linarith only [hgt, he, hβ _ hne]

/-- At and above the critical scale all nonconstant coefficients vanish
in the residue field, including those at the exceptional degrees. -/
theorem unitPower_reduces (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ))
    (hF : constantCoeff F = 0) (h : Initial p F w ((m : ℚ) + 1 / ((p : ℚ) - 1)) d)
    (hβ : w ≤ β) : ReducesToOne p β (unitPower r F) := by
  refine ⟨unitPower_constant r hF, ?_⟩
  intro n hn hne
  obtain ⟨s, hs, _⟩ := unitPower_sum r hF n
  rw [hs] at hne ⊢
  apply sub_lt_iff_lt_add.mp
  refine valuation_sum_gt (fun k _ hprod => ?_) hne
  have hc := right_ne_zero_of_mul hprod
  have hk : 0 < k := Nat.pos_of_ne_zero fun heq =>
    hc (by rw [heq, pow_zero, coeff_one, ite_eq_right hn.ne'])
  have hpos : 0 < 1 / ((p : ℚ) - 1) :=
    one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.out.one_lt))
  rw [padicValRat.mul (left_ne_zero_of_mul hprod) hc, Int.cast_add]
  linarith only [(binom_bound hm hr hk).2, (h.pow k).bound hc, hpos,
    mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg n)]

end

end Turns.Circuit
