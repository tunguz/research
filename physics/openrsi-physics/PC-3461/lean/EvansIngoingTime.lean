import EvansUnscaleRegular
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The advanced time change. We separate the pole and the logarithm
by a polynomial identity, with no asymptotic remainder estimates.
The remaining term has a smooth primitive on y > −1. -/
open Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PC3461.Evans.Future

def X (y : ℝ) := y + 7/5
def A (y : ℝ) := X y + 19/5
def D (y : ℝ) := X y ^ 2 + (7/5)^2 * (19/5)
def twist (y : ℝ) := (X y ^ 2 - (7/5)^2)/D y
def speed (y : ℝ) := Real.sqrt (19/14 * X y * D y) / (2 * A y)
def pole (y : ℝ) := speed y / y^2
def c : ℝ := Real.sqrt (2793/16900)
def b : ℝ := 685/2184 * c

def res (y : ℝ) := -209323/202800 + 75563/283920*y - 356611/5483712*y^2
def rem (y : ℝ) := res y / (4 * A y ^ 2 * (speed y + (c + b*y)))

theorem X_pos {y : ℝ} (hy : -1 < y) : 0 < X y := by unfold X; linarith
theorem A_pos {y : ℝ} (hy : -1 < y) : 0 < A y := by unfold A X; linarith
theorem D_pos (y : ℝ) : 0 < D y := by unfold D; positivity
theorem speed_pos {y : ℝ} (hy : -1 < y) : 0 < speed y := by
  have := X_pos hy
  have := A_pos hy
  have := D_pos y
  unfold speed
  positivity

theorem speed_sq {y : ℝ} (hy : -1 < y) :
    speed y ^ 2 = (19/14 * X y * D y) / (4 * A y ^ 2) := by
  have hx := X_pos hy
  have hd := D_pos y
  rw [speed,div_pow,Real.sq_sqrt (by positivity),mul_pow]
  norm_num

theorem speed_sum_pos {y : ℝ} (hy : -1 < y) : 0 < speed y + (c + b*y) := by
  have hc : 0 < c := by unfold c; positivity
  apply add_pos (speed_pos hy)
  rw [b]
  nlinarith [mul_pos hc (sub_pos.mpr hy)]

theorem speed_expansion {y : ℝ} (hy : -1 < y) : speed y = c + b*y + y^2 * rem y := by
  have hs : speed y ^ 2 - (c + b*y)^2 = y^2 * res y / (4 * A y ^ 2) := by
    rw [speed_sq hy, b, show c + 685/2184*c*y = c*(1+685/2184*y) by ring,
      mul_pow c,c,Real.sq_sqrt (by norm_num)]
    have ha := A_pos hy
    field_simp
    unfold res D A X
    ring
  have ha := A_pos hy
  apply mul_right_cancel₀ (speed_sum_pos hy).ne'
  rw [rem]
  convert congrArg (fun r => r + (c+b*y)^2 + speed y*(c+b*y)) hs using 1
  · ring
  · have h := speed_sum_pos hy
    field_simp
    ring

theorem X_smooth : ContDiff ℝ ∞ X := by unfold X; fun_prop
theorem A_smooth : ContDiff ℝ ∞ A := by unfold A X; fun_prop
theorem D_smooth : ContDiff ℝ ∞ D := by unfold D X; fun_prop
theorem twist_smooth : ContDiff ℝ ∞ twist := by
  exact ((X_smooth.pow 2).sub contDiff_const).div D_smooth (fun y => (D_pos y).ne')

theorem speed_smooth : ContDiffOn ℝ ∞ speed (Ioi (-1)) := by
  have h : ContDiffOn ℝ ∞ (fun y => 19/14 * X y * D y) (Ioi (-1)) :=
    ((contDiff_const.mul X_smooth).mul D_smooth).contDiffOn
  exact (h.sqrt (fun y hy => (mul_pos (mul_pos (by norm_num) (X_pos hy)) (D_pos y)).ne')).div
    (contDiff_const.mul A_smooth).contDiffOn (fun y hy => (mul_pos (by norm_num) (A_pos hy)).ne')

theorem rem_smooth : ContDiffOn ℝ ∞ rem (Ioi (-1)) := by
  have hr : ContDiff ℝ ∞ res := by unfold res; fun_prop
  exact hr.contDiffOn.div
    ((contDiff_const.mul (A_smooth.pow 2)).contDiffOn.mul
      (speed_smooth.add (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))))
    (fun y hy => (mul_pos (mul_pos (by norm_num) (pow_pos (A_pos hy) 2))
      (speed_sum_pos hy)).ne')

theorem primitive_deriv {l a y : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi l)) (ha : l < a) (hy : l < y) :
    HasDerivAt (fun t => ∫ z in a..t, f z) (f y) y := by
  have hi : uIcc a y ⊆ Ioi l := fun _ hx => lt_of_lt_of_le (lt_min ha hy) hx.1
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.continuousOn.mono hi).intervalIntegrable
    (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi y hy)
    (hf.continuousOn.continuousAt (Ioi_mem_nhds hy))

theorem primitive_smooth {l a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi l)) (ha : l < a) :
    ContDiffOn ℝ ∞ (fun t => ∫ z in a..t, f z) (Ioi l) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hy => (primitive_deriv hf ha hy).differentiableAt.differentiableWithinAt,
    hf.congr fun _ hy => (primitive_deriv hf ha hy).deriv⟩

def regularTime (y : ℝ) := ∫ z in (0:ℝ)..y, rem z
def time (y : ℝ) := -c*y⁻¹ + b * Real.log y + regularTime y
def angle (y : ℝ) := ∫ z in (1:ℝ)..y, twist z * pole z
def weight (s : Rate) (y : ℝ) := Real.exp (k s - w s * regularTime y)

theorem regularTime_smooth : ContDiffOn ℝ ∞ regularTime (Ioi (-1)) :=
  primitive_smooth rem_smooth (by norm_num)

theorem time_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt time (pole y) y := by
  have hm : -1 < y := by linarith
  have h₁ := ((hasDerivAt_id' y).inv hy.ne').const_mul (-c)
  have h₂ := (Real.hasDerivAt_log hy.ne').const_mul b
  apply ((h₁.add h₂).add (primitive_deriv rem_smooth (by norm_num : (-1:ℝ) < 0) hm)).congr_deriv
  rw [pole,speed_expansion hm]
  field_simp

theorem twist_pole_smooth : ContDiffOn ℝ ∞ (fun y => twist y * pole y) (Ioi 0) :=
  twist_smooth.contDiffOn.mul ((speed_smooth.mono (Ioi_subset_Ioi (by norm_num))).div
    (contDiffOn_id.pow 2) (fun _ hy => (pow_pos (show (0:ℝ) < _ from hy) 2).ne'))

theorem angle_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt angle (twist y * pole y) y :=
  primitive_deriv twist_pole_smooth zero_lt_one hy

theorem time_smooth : ContDiffOn ℝ ∞ time (Ioi 0) := by
  have hx : ∀ x ∈ Ioi (0:ℝ), x ≠ 0 := fun x hx => (show 0 < x from hx).ne'
  exact ((contDiffOn_const.mul (contDiffOn_id.inv hx)).add
    (contDiffOn_const.mul (contDiffOn_id.log hx))).add
    (regularTime_smooth.mono (Ioi_subset_Ioi (by norm_num)))

theorem angle_smooth : ContDiffOn ℝ ∞ angle (Ioi 0) :=
  primitive_smooth twist_pole_smooth zero_lt_one

theorem weight_smooth (s : Rate) : ContDiffOn ℝ ∞ (weight s) (Ioi (-1)) :=
  (contDiffOn_const.sub (contDiffOn_const.mul regularTime_smooth)).exp

theorem weight_pos (s : Rate) (y : ℝ) : 0 < weight s y := Real.exp_pos _

theorem cancel_time (s : Rate) (v : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.exp (w s * (v - time y)) * radialEnvelope .inner s y =
      Real.exp (w s * v) * weight s y := by
  rw [radialEnvelope,Real.rpow_def_of_pos hy,weight,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold time b c k
  ring

#print axioms speed_expansion
#print axioms time_deriv
#print axioms angle_deriv
#print axioms cancel_time
#print axioms weight_smooth
end PC3461.Evans.Future
