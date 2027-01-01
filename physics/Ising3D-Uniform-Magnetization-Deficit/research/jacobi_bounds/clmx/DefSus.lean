import DefDefs
import MagLimit

/-! A single dyadic enlargement doubles the zero-field susceptibility
eventually. The calibration is used only at two fixed field multiples. -/

namespace Ising3D.Per
open Filter
open scoped Topology
open private periodic_tangent from PerMean

private theorem choose_probe {B q : ℝ} (hB : 0 < B) (hq : q < 2) (M C : ℝ) :
    ∃ (r : ℝ) (j : ℕ), 0 < r ∧ 2 * M * r^2 + C / ((2 : ℝ)^j)^3 < B * r^q := by
  have ht := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hpos.and (ht.eventually (eventually_gt_atTop (2*M/B)))).exists
  change 2 * M / B < r ^ (q - 2) at hr'
  rw [Real.rpow_sub hr, Real.rpow_two, div_lt_div_iff₀ hB (by positivity),
    mul_comm (r^q)] at hr'
  have hc := sub_pos.mpr hr'
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C / (B * r^q - 2 * M * r^2))
    (by norm_num : 1 < (2 : ℝ)^3)
  rw [← pow_mul, mul_comm 3 j, pow_mul] at hj
  refine ⟨r,j,hr,?_⟩
  have hsmall : C / ((2 : ℝ)^j)^3 < B * r^q - 2 * M * r^2 :=
    (div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ hc).mp hj)
  linarith only [hsmall]

/-- Compare the base cube at `H n` with a larger cube at `r * H n`.
The tangent at the latter field suffices for the quadratic upper bound. -/
theorem sus_double {p : ℝ → ℝ} {H : ℕ → ℝ} {C B q : ℝ}
    (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (hs : ∀ h n, 0 < n → p h ≤ pressure h n)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ h, pressure h n - p h ≤ C / (n : ℝ)^3)
    (hB : 0 < B) (hq : q < 2) (hh : ∀ᶠ n in atTop, 0 < H n)
    (hl : ∀ t : ℝ, 0 ≤ t → Tendsto
      (fun n : ℕ => (n : ℝ)^3 * (p (t * H n) - p 0)) atTop (𝓝 (B * t^q)))
    (hm : ∀ (n : ℕ) [NeZero n] (h : ℝ), 0 < h → periodicMean h n ≤ h * chi n)
    (hc : ∀ (n : ℕ) [NeZero n] (h : ℝ), (n : ℝ)^3 * h^2 * chi n ≤
      2 * (Real.exp ((n : ℝ)^3 * (pressure h n - pressure 0 n)) - 1)) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, 2 * chi n ≤ chi (2^j*n) := by
  let M := 2 * (Real.exp (B + 1) - 1)
  obtain ⟨r,j,hr,hr'⟩ := choose_probe hB hq M C
  let k : ℕ := 2^j
  have hk : 0 < k := by unfold k; positivity
  have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have h1 := hl 1 zero_le_one
  simp only [one_mul, Real.one_rpow, mul_one] at h1
  refine ⟨j,?_⟩
  filter_upwards [eventually_gt_atTop 0, hh, hkn.eventually hu,
    h1.eventually_lt_const (lt_add_of_pos_right _ one_pos),
    (hl r hr.le).eventually_const_lt hr'] with n hn hH hu' hbase hlarge
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  have hv : 0 < (n : ℝ)^3 := by positivity
  have hbound : (n : ℝ)^3 * (H n)^2 * chi n ≤ M := by
    have hinc : pressure (H n) n - pressure 0 n ≤ p (H n) - p 0 := by
      linarith only [excess_mono hp n hn 0 (H n) le_rfl hH.le]
    have h := (mul_le_mul_of_nonneg_left hinc hv.le).trans hbase.le
    exact (hc n (H n)).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (Real.exp_le_exp.mpr h) le_rfl) (by norm_num))
  have hrH := mul_pos hr hH
  have hinc : p (r * H n) - p 0 ≤
      (r * H n)^2 * chi (k*n) + C / ((k*n : ℕ) : ℝ)^3 := by
    linarith only [hs (r * H n) (k*n) (Nat.mul_pos hk hn), hu' 0,
      periodic_tangent (k*n) (r * H n) 0,
      mul_le_mul_of_nonneg_left (hm (k*n) _ hrH) hrH.le]
  have hscaled := mul_le_mul_of_nonneg_left hinc hv.le
  rw [mul_add, Nat.cast_mul, mul_pow (k : ℝ), mul_div_assoc',
    mul_comm ((k : ℝ)^3), mul_div_mul_left _ _ hv.ne'] at hscaled
  have hvol : (k : ℝ) = (2 : ℝ)^j := by unfold k; push_cast; rfl
  rw [hvol] at hscaled
  change 2 * chi n ≤ chi (k*n)
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^3 * (r * H n)^2 by positivity)
  linarith only [hlarge, hscaled, mul_le_mul_of_nonneg_right hbound (sq_nonneg r)]

end Ising3D.Per
