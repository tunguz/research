import PerWindow
import IsingI.Wall
import IsingI.Magnetic.Thermodynamic
import IsingI.Barrier.Tangent

/-!
# The bulk magnetic response from periodic cubes

Compare every site on the torus to the center of an embedded free cube.
The wired-arm estimate is uniform in the side length and the prescribed
field. Free-cube convergence then identifies the thermodynamic mean.
Finite-volume supporting planes give the two pressure inequalities without
interchanging differentiation and the volume limit.
-/

noncomputable section
namespace Ising3D.Per

open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI IsingI.Magnetic Filter
open scoped Topology

/-- Spatially averaged periodic expectation, extended by zero at side zero. -/
def periodicMean (h : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (∑ x : T n, DSS.mean (J n) (fun _ => h) x) / (n : ℝ)^3

/-- Every site is deep inside a translated free window once the period
is sufficiently large. -/
theorem periodic_site_uniform (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (x : T n),
      |DSS.mean (J n) (fun _ => h) x - homogeneous h| < ε := by
  have hlim : Tendsto (fun r : ℕ => 2 * wiredArm r + |center h r - homogeneous h|)
      atTop (𝓝 0) := by
    have h1 := wiredArm_tendsto_zero.const_mul 2
    have h2 := ((tendsto_center hh).sub_const (homogeneous h)).abs
    simpa only [mul_zero, sub_self, abs_zero, add_zero] using h1.add h2
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_gt_atTop (2*(r+1))] with n hn
  intro inst x
  have hwin := (window x hn).abs_mean_sub_le hr (g := fun _ => h) (h := fun _ => h)
    (fun _ _ => rfl)
  rw [localMap_origin, Shell.coupling_eq] at hwin
  change |DSS.mean (J n) (fun _ => h) x - center h r| ≤ 2 * wiredArm r at hwin
  exact (abs_sub_le _ (center h r) _).trans_lt
    ((add_le_add_left hwin _).trans_lt he)

/-- Periodic and free spatial means converge to the same thermodynamic
magnetization at every fixed nonnegative field. -/
theorem tendsto_periodicMean (h : ℝ) (hh : 0 ≤ h) :
    Tendsto (periodicMean h) atTop (𝓝 (homogeneous h)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [periodic_site_uniform h hh (ε / 2) (by positivity),
    eventually_gt_atTop 0] with n hB hn
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ)^3 := by positivity
  let M := fun x : T n => DSS.mean (J n) (fun _ => h) x
  have hsum : |∑ x, (M x - homogeneous h)| ≤ ∑ _x : T n, ε / 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => (hB x).le)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_T,
    nsmul_eq_mul, Nat.cast_pow] at hsum
  rw [Real.dist_eq, periodicMean, dite_eq_right hn.ne']
  change |(∑ x, M x) / (n : ℝ)^3 - homogeneous h| < ε
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  exact hsum.trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_left (by linarith) hn')

private theorem periodic_tangent (n : ℕ) [NeZero n] (h k : ℝ) :
    pressure h n + (k - h) * periodicMean h n ≤ pressure k n := by
  have ht := Barrier.tangent (J n) (fun _ => h) (fun _ => k)
  simp only [← Finset.mul_sum, Barrier.P] at ht
  rw [pressure, pressure, periodicMean, dite_eq_right (NeZero.ne n), dite_eq_right (NeZero.ne n),
    dite_eq_right (NeZero.ne n)]
  change Real.log (DSS.part (J n) (fun _ => h)) / (n : ℝ)^3 + (k - h) *
    ((∑ x, DSS.mean (J n) (fun _ => h) x) / (n : ℝ)^3) ≤
    Real.log (DSS.part (J n) (fun _ => k)) / (n : ℝ)^3
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [ht]) (by positivity)

theorem bulk_tangent {p : ℝ → ℝ}
    (hp : ∀ h : ℝ, 0 ≤ h → Tendsto (pressure h) atTop (𝓝 (p h)))
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    p h + (k - h) * homogeneous h ≤ p k := by
  refine le_of_tendsto_of_tendsto
    ((hp h hh).add ((tendsto_periodicMean h hh).const_mul (k - h))) (hp k hk) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  exact periodic_tangent n h k

/-- A pair of real-field supporting planes, sufficient also at fields on
the critical probe scale. -/
theorem bulk_bounds {p : ℝ → ℝ}
    (hp : ∀ h : ℝ, 0 ≤ h → Tendsto (pressure h) atTop (𝓝 (p h))) (h : ℝ) (hh : 0 ≤ h) :
    h / 2 * homogeneous (h / 2) ≤ p h - p 0 ∧ p h - p 0 ≤ h * homogeneous h := by
  have hm : 0 ≤ h / 2 := by positivity
  have h0 : p 0 ≤ p (h / 2) := by
    refine le_of_tendsto_of_tendsto (hp 0 le_rfl) (hp _ hm) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    have hP := Barrier.P_nonneg (J n) (fun _ => h / 2)
    rw [pressure, pressure, dite_eq_right hn.ne', dite_eq_right hn.ne']
    exact div_le_div_of_nonneg_right (sub_nonneg.mp hP) (by positivity)
  constructor
  · linarith only [h0, bulk_tangent hp hm hh]
  · linarith only [bulk_tangent hp hh (le_refl 0)]

end Ising3D.Per
