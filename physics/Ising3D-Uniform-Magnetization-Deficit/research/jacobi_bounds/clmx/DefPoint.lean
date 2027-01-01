import DefCross
import DefDyad
import DefGHS
import MagMGF
import MagLimit

/-! Dyadic comparison at a fixed field and its quantitative bulk consequence. -/
namespace Ising3D.Per
open Filter IsingI.Magnetic
open scoped Topology
open private exp_pressure from MagMGF

private theorem compare_cube (n : ℕ) [NeZero n] (j : ℕ) {h : ℝ} (hh : 0 < h) :
    periodicMean h n ≤ periodicMean h (2^j*n) := by
  obtain ⟨hd,hm⟩ := dyadic_deficit lift_linear n j h hh
  rw [← exp_pressure] at hm
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg hh.le hd).trans hm) (by positivity))

/-- There is no shrinking-field limit in this step. Hold the period and
the field fixed, then take the limit along successive dyadic enlargements. -/
theorem periodicMean_le_bulk (n : ℕ) [NeZero n] {h : ℝ} (hh : 0 < h) :
    periodicMean h n ≤ homogeneous h := by
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ (NeZero.pos n))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
  exact ge_of_tendsto ((tendsto_periodicMean h hh.le).comp ht)
    (Eventually.of_forall fun j => compare_cube n j hh)

/-- A single enlargement with twice the susceptibility controls every
positive field at the original size. The cost in the exponential is
twice the volume ratio of the cubes. -/
theorem pointwise_deficit {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (n : ℕ) [NeZero n] (j : ℕ) (hs : 2 * chi n ≤ chi (2^j*n)) (h : ℝ) (hh : 0 < h) :
    periodicMean h n ≤ homogeneous h /
      (1 + Real.exp (-((2 * ((2:ℝ)^j)^3) * ((n:ℝ)^3 * (p h - p 0))))) := by
  let m := 2^j*n
  let u := (2 * ((2:ℝ)^j)^3) * ((n:ℝ)^3 * (p h - p 0))
  have hm : 0 < m := NeZero.pos _
  have hd : 0 ≤ periodicMean h m - periodicMean h n :=
    sub_nonneg.mpr (compare_cube n j hh)
  have he : (Z m h / Z m 0)^2 ≤ Real.exp u := by
    rw [← exp_pressure, sq, ← Real.exp_add, Real.exp_le_exp]
    have hinc : pressure h m - pressure 0 m ≤ p h - p 0 := by
      linarith only [excess_mono hp m hm 0 h le_rfl hh.le]
    calc
      _ ≤ (m:ℝ)^3 * (p h - p 0) + (m:ℝ)^3 * (p h - p 0) :=
        add_le_add (mul_le_mul_of_nonneg_left hinc (by positivity))
          (mul_le_mul_of_nonneg_left hinc (by positivity))
      _ = u := by unfold u m; push_cast; ring
  have hb : periodicMean h n ≤ Real.exp u * (homogeneous h - periodicMean h n) := by
    calc
      _ ≤ h * chi n := mean_le_chi n h hh
      _ ≤ h * (chi m - chi n) := mul_le_mul_of_nonneg_left (by
        change 2 * chi n ≤ chi m at hs
        linarith only [hs]) hh.le
      _ ≤ (Z m h / Z m 0)^2 * (periodicMean h m - periodicMean h n) :=
        (dyadic_deficit lift_linear n j h hh).2
      _ ≤ _ := (mul_le_mul_of_nonneg_right he hd).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub (periodicMean_le_bulk m hh) le_rfl)
          (Real.exp_pos _).le)
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have hb' := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-u)).le
  rw [mul_right_comm (Real.exp u), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul] at hb'
  change periodicMean h n * (1 + Real.exp (-u)) ≤ homogeneous h
  linarith only [hb']

end Ising3D.Per
