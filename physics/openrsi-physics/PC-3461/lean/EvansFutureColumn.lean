import EvansFutureOrder

/-! Isolate the constant and the divisible parts of the normalized
coefficient in the equation of the exact inner columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Finset
open scoped ContDiff
noncomputable section
namespace PC3461.Evans.Future.Radial
open Horizon

abbrev strip := Ico (0:ℝ) (Pack.cut .inner)
abbrev inside := Ioo (0:ℝ) (Pack.cut .inner)
def n : ℝ := Pack.freqDen .inner
def factor (s : Rate) (y : ℝ) := n / Arb.f .inner s (n*y)
def Y (s : Rate) (j : Fin 5) := ((Pack.family .inner).col s j).y
def X (s : Rate) (j : Fin 5) (y : ℝ) :=
  scale weights (Pack.unflatten (Y s j y))
def D (s : Rate) (j : Fin 5) (y : ℝ) :=
  scale weights (Pack.unflatten (derivWithin (Y s j) strip y))
def tail (s : Rate) (y : ℝ) :=
  poly (fun i : Fin 16 => Arb.C .inner s i.succ) (n*y)
def B (s : Rate) (j : Fin 5) (y : ℝ) :=
  (factor s y*n) • scale weights (tail s y (Pack.unflatten (Y s j y))) - D s j y

theorem smooth_y (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (Y s j) strip :=
  ((Pack.family .inner).initial_regular s j rfl).2

theorem smooth_unflatten {Z : ℝ → Pack.Vec} (h : ContDiffOn ℝ ∞ Z strip) :
    ContDiffOn ℝ ∞ (fun y => Pack.unflatten (Z y)) strip :=
  (contDiffOn_pi.mpr fun i => contDiffOn_pi.mp h (Fin.castAdd 10 i)).prodMk
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mp h (Fin.natAdd 10 i))

theorem smooth_x (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (X s j) strip :=
  (scale weights).contDiff.comp_contDiffOn (smooth_unflatten (smooth_y s j))

theorem smooth_d (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (D s j) strip :=
  (scale weights).contDiff.comp_contDiffOn (smooth_unflatten
    ((smooth_y s j).derivWithin (uniqueDiffOn_Ico _ _) (by simp)))

theorem smooth_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (A : Fin m → E) : ContDiffOn ℝ ∞ (fun y => poly A (n*y)) strip := by
  unfold poly
  exact ContDiffOn.sum fun i _ =>
    ((contDiffOn_const.mul contDiffOn_id).pow i.val).smul contDiffOn_const

theorem smooth_factor (s : Rate) : ContDiffOn ℝ ∞ (factor s) strip := by
  refine contDiffOn_const.div (smooth_poly (Arb.den .inner s)) ?_
  intro x hx
  exact (zero_lt_one.trans_le (Arb.f_bound .inner s
    (mul_nonneg (Pack.freq_pos _).le hx.1))).ne'

theorem smooth_b (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (B s j) strip :=
  (((smooth_factor s).mul contDiffOn_const).smul
    ((scale weights).contDiff.comp_contDiffOn
      ((smooth_poly (fun i : Fin 16 => Arb.C .inner s i.succ)).clm_apply
        (smooth_unflatten (smooth_y s j))))).sub (smooth_d s j)

theorem raw_equation (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ inside) :
    let q := Pack.unflatten (Y s j y)
    (y^2) • Pack.unflatten (derivWithin (Y s j) strip y) =
      -generator .inner s q + (factor s y * y) • poly (Arb.C .inner s) (n*y) q := by
  intro q
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans (Pack.cut_lt .inner)⟩
  have hd : derivWithin (Y s j) strip y = Pack.motion .inner y s (Y s j y) :=
    (((Pack.family .inner).equation s j y (Ioo_subset_Ioc_self hy')).hasDerivAt
      (Ioc_mem_nhds hy'.1 hy'.2)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico _ _ _
        (Ioo_subset_Ico_self hy))
  have he : Pack.flatten q = Y s j y := Pack.unflatter _
  have hf : 0 < Arb.f .inner s (n*y) := zero_lt_one.trans_le
    (Arb.f_bound .inner s (mul_nonneg (Pack.freq_pos _).le hy.1.le))
  have hden : Pack.value (Pack.system .inner s).g y = y^2 * Arb.f .inner s (n*y) :=
    Pack.denominator_eq _ _ _
  apply (show Function.Injective Pack.flatten from
    Function.LeftInverse.injective Pack.flatter)
  rw [hd,map_smul,Pack.unflatter,map_add,map_neg,map_smul]
  funext i
  have ha := (Pack.motion_iff .inner s (Ioo_subset_Ioc_self hy') (Y s j y) _).mp rfl i
  rw [hden,← he,Pack.act_eq] at ha
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,factor,← he]
  change y^2 * _ = -_ + (n / _ * y) * _
  apply mul_left_cancel₀ hf.ne'
  rw [← mul_assoc,mul_comm _ (y^2),ha,Pack.extra,one_mul]
  unfold n
  unfold n at hf
  field_simp

#print axioms smooth_x
#print axioms smooth_b
#print axioms raw_equation
end PC3461.Evans.Future.Radial
