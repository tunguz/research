import Magnetization.Transfer
import Magnetization.Taylor
import Magnetization.Saddle

/-! # From the derivative bound to a single ordinary coefficient

The estimates use one common constant for all n, all groups, and all
temperatures. At column zero the linear error lemma bypasses the contour.
-/
open Polynomial
noncomputable section
namespace Magnetization

def scaleRatio (n a : ℝ) : ℝ := max (a / Real.sqrt n) (Real.sqrt n / a)

theorem scaleRatio_pos {n a : ℝ} (hn : 0 < n) (ha : 0 < a) : 0 < scaleRatio n a :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Section 4, inversion and rounding for one polynomial. -/
theorem inversion_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {a D y : ℝ} {T : ℝ[X]}, 0 < n →
      0 < a → a ≤ n → 0 ≤ D → y ∈ Set.Icc (0:ℝ) (3/4) →
      TaylorBounds T n a (D * a^2 * scaleRatio n a) →
      |extract n (column n y) T - T.eval y| ≤ C * D * blockCost n a := by
  obtain ⟨C,hC,h⟩ := saddle_error
  refine ⟨2+C, by positivity, ?_⟩
  intro n a D y T hn ha han hD hy ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let r := node n (column n y)
  let L := D * a^2 * scaleRatio n a
  have hL : 0 ≤ L := mul_nonneg (by positivity) (scaleRatio_pos hn' ha).le
  have hyr := rounding hn (y := y) ⟨hy.1, by linarith [hy.2]⟩
  have hr : r ≤ 3/4 := (sub_nonneg.mp hyr.1).trans hy.2
  let I := entropy (a / n)
  have hI : 0 ≤ I := (sq_nonneg _).trans (sq_le_entropy
    ⟨by positivity, (div_le_one hn').mpr han⟩)
  have hrem : 0 < column n y → |extract n (column n y) (linearRemainder T r)| ≤
      C / n * L * Real.exp (-0.004 * n * I) := by
    intro hk
    exact h hn hk ⟨ha.le, han⟩ hr hL fun θ _ =>
      ht.angular ha.le hL (node_mem hn _).1 hr θ
  refine (linear_error_of_deriv (T := T) (k := column n y) (r := r) (y := y)
    (A := L * Real.exp (-0.999 * n * I)) (B := C / n * L * Real.exp (-0.004 * n * I))
    hn rfl hyr.1 hyr.2.le (by positivity) (by positivity) hy.2 ht.real_deriv hrem).trans ?_
  have he : Real.exp (-0.999 * n * I) ≤ Real.exp (-0.004 * n * I) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hn'.le hI])
  calc
    _ ≤ 2 * (L * Real.exp (-0.004 * n * I)) / n + C / n * L * Real.exp (-0.004 * n * I) :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he hL) (by norm_num)) hn'.le) _
    _ = _ := by unfold L I blockCost scaleRatio; ring

def DerivativeEstimate : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    ∃ (N : ℕ) (T : ℕ → ℝ[X]), (row n = 1 + ∑ i ∈ Finset.range N, T i) ∧
      (∀ i ∈ Finset.range N, (1.001:ℝ)^i ≤ n) ∧
      ∀ i ∈ Finset.range N, let a := (1.001:ℝ)^i
                            TaylorBounds (T i) n a
                              (D * response (1 / Real.sqrt n) * a^2 * scaleRatio n a)

theorem DerivativeEstimate.invert (ht : DerivativeEstimate)
    (hΔ : ∀ n : ℕ, 0 < n → 0 ≤ response (1 / Real.sqrt n)) : BlockEstimate := by
  obtain ⟨D,hD,ht⟩ := ht
  obtain ⟨C,hC,h⟩ := inversion_bound
  refine ⟨C*D,by positivity,fun n hn => ?_⟩
  obtain ⟨N,T,hT,ha,hb⟩ := ht n hn
  refine ⟨N,T,hT,ha,fun y hy i hi => ?_⟩
  rw [mul_assoc C D]
  exact h hn (by positivity) (ha i hi) (mul_nonneg hD.le (hΔ n hn)) hy (hb i hi)

end Magnetization
