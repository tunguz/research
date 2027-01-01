import MagLimit
import PerMean
import RegularVariation

/-!
# From the magnetization comparison to the pressure drop

Bulk and periodic supporting lines on a uniform partition suffice. The
error after summation is the mesh times the change of the periodic slope.
-/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI.Magnetic Filter
open scoped Topology
open private periodic_tangent from PerMean

/-- The supporting line of `log (1 + exp u)`, written in terms of the
negative exponential. Apply the exponential tangent to both summands. -/
private theorem log_drop {u v m : ℝ} (hm : m * (1 + Real.exp (-u)) ≤ v - u) :
    Real.log (1 + Real.exp (-u)) - Real.log (1 + Real.exp (-v)) + m ≤ v - u := by
  let d := Real.log (1 + Real.exp (-u)) - Real.log (1 + Real.exp (-v))
  have he : Real.exp d + Real.exp (-u) * Real.exp (d - (v-u)) = 1 + Real.exp (-u) := by
    calc
      _ = Real.exp d * (1 + Real.exp (-v)) := by
        rw [← Real.exp_add, show -u + (d - (v-u)) = d + -v by ring,
          Real.exp_add, mul_add, mul_one]
      _ = _ := by
        unfold d
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity),
          div_mul_cancel₀ _ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < 1 + Real.exp (-u) by positivity)).mp
  linarith only [hm, he, Real.add_one_le_exp d,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d - (v-u))) (Real.exp_pos (-u)).le]

private theorem mesh_antitone (F G : ℝ → ℝ)
    (h : ∀ u v, 0 ≤ u → u ≤ v → F v - F u ≤ (v-u) * (G v - G u))
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : F y ≤ F x := by
  have grid (d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
      F (x + k*d) - F x ≤ d * (G (x + k*d) - G x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      let u := x + k*d
      have hs := h u (u+d) (by unfold u; positivity) (le_add_of_nonneg_right hd)
      linarith only [ih, hs]
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (y-x)).mul_const (G y - G x)
  rw [zero_mul] at ht
  refine sub_nonpos.mp (ge_of_tendsto ht ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hg := grid ((y-x)/k) (div_nonneg (sub_nonneg.mpr hxy) (by positivity)) k
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel] at hg
  exact hg

/-- A pointwise relative deficit in the periodic mean gives a simultaneous
lower bound for the drop of the pressure excess at every endpoint pair. -/
theorem integrated_deficit {p : ℝ → ℝ} (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n)
    (hm : ∀ h : ℝ, 0 < h → periodicMean h n ≤ homogeneous h /
      (1 + Real.exp (-(A * ((n:ℝ)^3 * (p h - p 0))))))
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    1 / A * Real.log ((1 + Real.exp (-(A * ((n:ℝ)^3 * (p x - p 0))))) /
      (1 + Real.exp (-(A * ((n:ℝ)^3 * (p y - p 0)))))) ≤ excess p n x - excess p n y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let U := fun h => A * ((n : ℝ)^3 * (p h - p 0))
  let F := fun h => A * excess p n h - Real.log (1 + Real.exp (-(U h)))
  let G := fun h => A * (n : ℝ)^3 * periodicMean h n
  have hV : 0 ≤ A * (n : ℝ)^3 := by positivity
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      F b - F a ≤ (b-a) * (G b - G a) := by
    have hmean : periodicMean a n * (1 + Real.exp (-(U a))) ≤ homogeneous a := by
      rcases ha.eq_or_lt with rfl | ha
      · have hzero : periodicMean 0 n = 0 := by
          rw [periodicMean, dite_eq_right hn.ne']
          change (∑ x, DSS.mean (J n) 0 x) / (n : ℝ)^3 = 0
          simp [DSS.mean_zero]
        have hc (j : ℕ) : center 0 j = 0 := DSS.mean_zero _ _
        simp [hzero, homogeneous, hc]
      · exact (le_div_iff₀ (by positivity)).mp (hm _ ha)
    have hbulk := bulk_tangent (p := p) (fun z _ => hp z) ha (ha.trans hab)
    have hlog := log_drop (u := U a) (v := U b) (m := (b-a) * G a) (by
      unfold U G
      linarith only [mul_le_mul_of_nonneg_left hbulk hV,
        mul_le_mul_of_nonneg_left hmean (mul_nonneg hV (sub_nonneg.mpr hab))])
    unfold F excess
    unfold U G at hlog ⊢
    linarith only [hlog, mul_le_mul_of_nonneg_left (periodic_tangent n b a) hV]
  have h := mesh_antitone F G step x y hx hxy
  rw [Real.log_div (by positivity) (by positivity), one_div, inv_mul_le_iff₀ hA]
  unfold F U at h
  linarith only [h]

end Ising3D.Per

#print axioms Ising3D.Per.integrated_deficit
