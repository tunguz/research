import Magnetization.PlusFieldEuler
import Magnetization.CertificateTheorem

/-!
# The plus-cube series on the real temperature interval

For real `0 ≤ y ≤ 1` the finite frequencies have a common unit bound.
It gives continuity at the uncoupled endpoint and permits the limit
over cubes at every `‖z‖ < 1`.
-/

namespace Magnetization

open Ising3D Certificate Polynomial Filter Topology

variable {A : Finset Site} {y : ℝ} {z : ℂ}

/-- The activity polynomial of a finite plus region has no zero in the
open unit disk, also at the two real endpoints. -/
theorem plus_activity_zero_free (A : Finset Site) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    (activity A y).eval z ≠ 0 := by
  rw [← induced_activity]
  exact Outer.real_zero_free _ (induced_degree Inner.cubic A (Inner.cubic_degree A)) hy hz

/-- Uniform majorant for the finite plus-volume series. -/
theorem plus_frequency_le_one (hA : A.Nonempty) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {j : ℕ} (hj : 0 < j) : ‖frequency A j y‖ ≤ 1 := by
  rw [frequency, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr hA.card_pos),
    ← induced_activity, ← Fintype.card_coe A]
  exact Outer.logDeriv_real _ (induced_degree Inner.cubic A (Inner.cubic_degree A)) hj hy

private theorem plus_term_bound (hA : A.Nonempty) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (j : ℕ) :
    ‖frequency A (j+1) y * z^(j+1)‖ ≤ ‖z‖^j * ‖z‖ := by
  rw [norm_mul, norm_pow, ← pow_succ]
  exact mul_le_of_le_one_left (by positivity) (plus_frequency_le_one hA hy (Nat.succ_pos j))

private theorem plus_series_Ico (hA : A.Nonempty) (hy : y ∈ Set.Ico (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => frequency A (j+1) y * z^(j+1)) (eulerMean A y z) := by
  have hn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
  have hd : diskGrowth y = 0 := by
    rw [diskGrowth, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy.2), hn, div_self (sub_pos.mpr hy.2).ne',
      Real.sqrt_one, Real.arcosh_zero, mul_zero]
  exact cubic_series hA (hn.trans_lt hy.2) (by simpa [hd] using hz)

private theorem plus_eulerMean_continuousAt (A : Finset Site) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : ‖z‖ < 1) : ContinuousAt (fun u : ℝ => eulerMean A u z) y := by
  have hd : Continuous (fun u : ℝ => (activity A u).eval z) := by
    simp only [plus_activity_eval]
    fun_prop
  have hn : Continuous (fun u : ℝ => z * (derivative (activity A u)).eval z) := by
    simp only [plus_activity_derivative]
    fun_prop
  simp only [eulerMean, ← mul_div_assoc]
  exact (hn.continuousAt.div hd.continuousAt (plus_activity_zero_free A hy hz)).div_const _

/-- The finite-volume expansion, including `y = 1` by continuity of
the uniformly convergent series on the real temperature interval. -/
theorem plus_activity_series (hA : A.Nonempty) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => frequency A (j+1) y * z^(j+1)) (eulerMean A y z) := by
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right ‖z‖
  rw [(hs.of_norm_bounded (plus_term_bound hA hy z)).hasSum_iff]
  have hc : ContinuousOn (fun u : ℝ => ∑' j : ℕ, frequency A (j+1) u * z^(j+1))
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (f := fun j (u : ℝ) => frequency A (j+1) u * z^(j+1))
      (fun j => ?_) hs (fun j _ hu => plus_term_bound hA hu z j)
    simp only [← plusPolynomial_eval]
    exact (((plusPolynomial A (j+1)).continuous_aeval.comp
      Complex.continuous_ofReal).mul continuous_const).continuousOn
  have hm : y ∈ closure (Set.Ico (0 : ℝ) 1) := by rwa [closure_Ico zero_ne_one]
  have := mem_closure_iff_nhdsWithin_neBot.mp hm
  have ht := (hc y hy).mono (Set.Ico_subset_Icc_self)
  refine tendsto_nhds_unique ht ?_
  refine ((plus_eulerMean_continuousAt A hy hz).continuousWithinAt
    (s := Set.Ico 0 1)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (plus_series_Ico hA hu hz).tsum_eq.symm

/-- The bulk series converges absolutely, including both temperature endpoints. -/
theorem summable_plus_series (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => aeval (y : ℂ) (IsingGalois.G (j+1)) * z^(j+1)) := by
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right ‖z‖).of_norm_bounded ?_
  intro j
  rw [norm_mul, norm_pow, ← pow_succ]
  exact mul_le_of_le_one_left (by positivity) (G_diameter (Nat.succ_pos j) hy)

/-- On the whole unit activity disk the plus cubes give the same
series as periodic tori. The sign reflects the convention `G j = -u j`. -/
theorem plus_cube_series_limit (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    Tendsto (fun L => 1 - 2 * eulerMean (lowT_cube L) y z) atTop
      (𝓝 (1 + 2 * ∑' j : ℕ, aeval (y : ℂ) (IsingGalois.G (j+1)) * z^(j+1))) := by
  have hA : ∀ᶠ L : ℕ in atTop, (lowT_cube L).Nonempty := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    rw [← Finset.card_pos, lowT_cube, card_box]
    positivity
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right ‖z‖
  have he : Tendsto (fun L => eulerMean (lowT_cube L) y z) atTop
      (𝓝 (∑' j : ℕ, -(aeval (y : ℂ) (IsingGalois.G (j+1))) * z^(j+1))) := by
    refine Tendsto.congr' ?_ (tendsto_tsum_of_dominated_convergence
      (f := fun L j => frequency (lowT_cube L) (j+1) y * z^(j+1)) hs ?_ ?_)
    · filter_upwards [hA] with L hL
      exact (plus_activity_series hL hy hz).tsum_eq
    · intro j
      rw [G_eval (Nat.succ_pos _)]
      exact (plus_eval_limit (Nat.succ_pos j) y).mul_const _
    · filter_upwards [hA] with L hL
      exact plus_term_bound hL hy z
  simpa only [neg_mul, tsum_neg, mul_neg, sub_neg_eq_add] using (he.const_mul 2).const_sub 1

end Magnetization
