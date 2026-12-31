import Magnetization.CertificateParam
import Magnetization.CertificateOuter

/-! # Boundary estimates for the half-annulus -/

noncomputable section
namespace Magnetization.Certificate

open Real Filter Set
open scoped Topology

def region : Set ℂ := {w | Inner.R < ‖w‖^2 ∧ ‖w‖ < 1 ∧ 0 < w.im}

theorem region_open : IsOpen region := by
  change IsOpen ({z : ℂ | Inner.R < ‖z‖^2} ∩
    ({z : ℂ | ‖z‖ < 1} ∩ {z : ℂ | 0 < z.im}))
  exact (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

theorem region_bounded : Bornology.IsBounded region := by
  refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
  intro z hz
  simpa [Metric.mem_ball] using hz.2.1

lemma region_closure {w : ℂ} (hw : w ∈ closure region) :
    Inner.R ≤ ‖w‖^2 ∧ ‖w‖ ≤ 1 ∧ 0 ≤ w.im := by
  have h : IsClosed {z : ℂ | Inner.R ≤ ‖z‖^2 ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.im} :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
  have hsub : region ⊆ {z : ℂ | Inner.R ≤ ‖z‖^2 ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.im} :=
    fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  exact closure_minimal hsub h hw

/-- The arctangent correction has no unique limit at the two inner
corners. We discard it on approach to the diameter. -/
def base (w : ℂ) : ℝ :=
  let r := ‖w‖^2
  let a := w.im
  let t := angleVar r a
  (21/5) * arsinh (√t) - (11/40)*(2*(1-r+t)-1)*√t*√(1+t) -
    a * (11/100 + (15/4)*g 1 r + (67/80)*g 3 r*(3*r-4*a^2))

/-- The reciprocal form extends continuously to every nonreal boundary point. -/
def extended (w : ℂ) :=
  base w + 2 * Inner.F / π * (π / 2 - arctan ((‖w‖^2 - Inner.R) / (2 * √Inner.R * w.im)))

set_option maxHeartbeats 900000 in
lemma base_continuous {w : ℂ} (hr : Inner.R ≤ ‖w‖^2) : ContinuousAt base w := by
  have hw : 0 < ‖w‖^2 := lt_of_lt_of_le (by norm_num [Inner.R]) hr
  have h₁ : (‖w‖^2)^1 * (1-(17/100)^1) ≠ 0 := by positivity
  have h₃ : (‖w‖^2)^3 * (1-(17/100)^3) ≠ 0 := by positivity
  unfold base angleVar g
  fun_prop

lemma extended_continuous {w : ℂ} (hr : Inner.R ≤ ‖w‖^2) (ha : 0 < w.im) :
    ContinuousAt extended w := by
  have hR : 0 < Inner.R := by norm_num [Inner.R]
  have hb := base_continuous hr
  unfold extended
  fun_prop (disch := positivity)

lemma base_real {w : ℂ} (hr : ‖w‖ ≤ 1) (ha : w.im = 0) : base w = 0 := by
  have hs : 0 ≤ 1 - ‖w‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hr)
  simp [base, angleVar, ha, sqrt_sq hs]

lemma base_le_majorant {w : ℂ} (hw : w ∈ region) : base w ≤ majorant w := by
  have ha := hw.2.2
  have hd := sub_pos.mpr hw.1
  have hf : 0 < Inner.F := by norm_num [Inner.F]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (arctan_nonneg.mpr (by positivity)))

lemma extended_eq {w : ℂ} (hr : Inner.R < ‖w‖^2) (ha : 0 < w.im) :
    extended w = majorant w := by
  have hR : 0 < Inner.R := by norm_num [Inner.R]
  have hd := sub_pos.mpr hr
  have hp : 0 < 2 * √Inner.R * w.im / (‖w‖^2 - Inner.R) := by positivity
  unfold extended
  have hinv := arctan_inv_of_pos hp
  rw [inv_div] at hinv
  rw [hinv, sub_sub_cancel]
  rfl

lemma extended_inner {w : ℂ} (hr : ‖w‖^2 = Inner.R) : extended w = majorant w + Inner.F := by
  change extended w = (base w + 2 * Inner.F / π *
    arctan (2 * √Inner.R * w.im / (‖w‖^2 - Inner.R))) + Inner.F
  unfold extended
  simp only [hr, sub_self, zero_div, div_zero, arctan_zero, sub_zero, mul_zero, add_zero]
  field_simp

lemma extended_outer {w : ℂ} (hr : ‖w‖ = 1) (ha : 0 < w.im) :
    Outer.L w.im ≤ extended w := by
  have hs : w.im ∈ Icc (0 : ℝ) 1 := ⟨ha.le, (Complex.im_le_norm w).trans_eq hr⟩
  have ht : angleVar 1 w.im = w.im := by
    unfold angleVar
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, sub_zero,
      show 4*w.im^2 = (2*w.im)^2 by ring, sqrt_sq (by positivity)]
    ring
  have hb : base w = Outer.U w.im - 0.11 * w.im := by
    unfold base Outer.U
    dsimp only
    rw [hr, one_pow, ht, sqrt_mul ha.le]
    norm_num [g]
    ring
  rw [extended_eq (by norm_num [hr, Inner.R]) ha]
  change Outer.L w.im ≤ base w + 2 * Inner.F / π *
    arctan (2 * √Inner.R * w.im / (‖w‖^2 - Inner.R))
  rw [hb, hr, one_pow]
  linarith only [(Outer.outer_comparison hs).1, Inner.arc_lower_at_boundary hs]

end Magnetization.Certificate
