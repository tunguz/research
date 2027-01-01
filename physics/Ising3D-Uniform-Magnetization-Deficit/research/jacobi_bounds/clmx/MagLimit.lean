import MagLift
import MagDyad

/-! Pass the cover comparison to the excess by summing over successive
doublings and taking the bulk limit. -/
noncomputable section
namespace Ising3D.Per
open Filter
open scoped Topology
open private bondZ_neg from PerLift

theorem pressure_abs (h : ℝ) : pressure |h| = pressure h := by
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  rw [abs_of_nonpos hh]
  funext n
  by_cases hn : n = 0
  · simp [pressure, hn]
  let _ : NeZero n := ⟨hn⟩
  simp only [pressure, dite_eq_right hn, pres, lp, Z_eq_bondZ, bondZ_neg]

theorem excess_mono {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (n : ℕ) (hn : 0 < n) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    pressure b n - p b ≤ pressure a n - p a := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have aux (j : ℕ) :
      pressure b n - pressure b (2^j*n) ≤ pressure a n - pressure a (2^j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have step := dyadic_mono (fun f w => lift_ratio f w) (2^j*n) ha hab
      linarith only [step, ih]
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ hn)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ((hp b).comp ht))
    (tendsto_const_nhds.sub ((hp a).comp ht)) (Eventually.of_forall aux)

def excess (p : ℝ → ℝ) (n : ℕ) (h : ℝ) := (n : ℝ)^3 * (pressure h n - p h)

theorem excess_abs_mono {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (n : ℕ) (hn : 0 < n) (a b : ℝ) (hab : |a| ≤ |b|) :
    excess p n b ≤ excess p n a := by
  have he (h : ℝ) : p |h| = p h :=
    tendsto_nhds_unique (by simpa only [pressure_abs] using hp |h| :
      Tendsto (pressure h) atTop (𝓝 (p |h|))) (hp h)
  have h := excess_mono hp n hn _ _ (abs_nonneg _) hab
  rw [pressure_abs, pressure_abs, he, he] at h
  exact mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)^3)

end Ising3D.Per
