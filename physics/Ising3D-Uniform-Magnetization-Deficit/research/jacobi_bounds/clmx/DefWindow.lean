import DefIntegral

/-! A uniform relative magnetization deficit and linear pressure drop on a bounded window. -/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI.Magnetic Filter
open scoped Topology
open private log_drop from DefIntegral

/-- Bounding the bulk pressure increment at the right endpoint gives the same
deficit coefficient for the mean and for every subinterval of the window. -/
theorem deficit_window {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n)
    (hm : ∀ h : ℝ, 0 < h → periodicMean h n ≤ homogeneous h /
      (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0))))))
    {R M : ℝ} (hU : (n:ℝ)^3 * (p R - p 0) ≤ M) :
    (∀ h : ℝ, 0 < h → h ≤ R →
      periodicMean h n / homogeneous h ≤ 1 - 1 / (1 + Real.exp (A*M))) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      1 / (1 + Real.exp (A*M)) * ((n:ℝ)^3 * (p y - p x)) ≤
        excess p n x - excess p n y) := by
  obtain ⟨_, _, _, hpos, _⟩ := Ising3D.critical_isotherm_regular_variation
  let U := fun h => A * ((n : ℝ)^3 * (p h - p 0))
  let c := 1 / (1 + Real.exp (A*M))
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : U x ≤ U y := by
    have hh : 0 ≤ homogeneous x := by
      rcases hx.eq_or_lt with rfl | hx
      · have hc (j : ℕ) : center 0 j = 0 := DSS.mean_zero _ _
        simp [homogeneous, hc]
      · exact (hpos x hx).1.le
    have hbulk := bulk_tangent (p := p) (fun z _ => hp z) hx (hx.trans hxy)
    have hle : p x ≤ p y :=
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) hh)).trans hbulk
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hle _) (by positivity)) hA.le
  have bound {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ R) :
      1 / (1 + Real.exp (-(U h))) ≤ 1 - c := by
    have hu : U h ≤ A*M := (mono hh hr).trans (mul_le_mul_of_nonneg_left hU hA.le)
    calc
      _ ≤ 1 / (1 + Real.exp (-(A*M))) := one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hu)) _)
      _ = 1 - c := by
        unfold c
        rw [Real.exp_neg]
        field_simp
        ring
  constructor
  · intro h hh hr
    refine le_trans ?_ (bound hh.le hr)
    rw [div_le_iff₀ (hpos h hh).1, mul_comm, mul_one_div]
    exact hm h hh
  intro x y hx hxy hy
  -- Use the supporting line at the right endpoint, where the deficit is smallest.
  have hs := (div_le_iff₀ (by positivity)).mp (bound (hx.trans hxy) hy)
  have hlog := log_drop (u := U y) (v := U x) (m := (U x - U y) * (1 - c)) (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr (mono hx hxy))).trans_eq (mul_one _))
  refine le_trans ?_ (integrated_deficit hp hA hn hm x y hx hxy)
  rw [Real.log_div (by positivity) (by positivity), one_div A, le_inv_mul_iff₀ hA]
  unfold U c at hlog
  linarith only [hlog]

end Ising3D.Per

#print axioms Ising3D.Per.deficit_window
