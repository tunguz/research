import EvansCutoff

/-! The metric in the regular interior coordinates τ, ψ, μ, φ, u =
log y. Compact radius t = y/(y+7/5) is just an argument of coefficient
functions. The radial velocity of t is t(1−t). -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

def scaleX (t : ℝ) := (7/5)/(1-t)

def logMetric (t μ : ℝ) : Square :=
  Matrix.of (Fin.snoc
    (fun i : Tangent => Fin.snoc (fun j : Tangent => scaleX t * metric t μ i j) (0:ℝ))
    (Fin.snoc (fun _ : Tangent => (0:ℝ)) (lapse t ^ 2)))

theorem log_uu (t μ : ℝ) : logMetric t μ 4 4 = lapse t ^ 2 := rfl

theorem log_ui (t μ : ℝ) (i : Tangent) : logMetric t μ 4 i.castSucc = 0 := by
  change logMetric t μ (Fin.last 4) _ = 0
  simp only [logMetric,of_apply,Fin.snoc_last,Fin.snoc_castSucc]

theorem log_iu (t μ : ℝ) (i : Tangent) : logMetric t μ i.castSucc 4 = 0 := by
  change logMetric t μ _ (Fin.last 4) = 0
  simp only [logMetric,of_apply,Fin.snoc_last,Fin.snoc_castSucc]

theorem log_ij (t μ : ℝ) (i j : Tangent) :
    logMetric t μ i.castSucc j.castSucc = scaleX t * metric t μ i j := by
  simp only [logMetric,of_apply,Fin.snoc_castSucc]

def toLog (y : ℝ) (h : Square) (i j : Idx) :=
  (if i = 4 then y else 1) * (if j = 4 then y else 1) * h i j

theorem scaleX_eq (s : Rate) {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) : scaleX t = (compactPoint s ht hm).r + 7/5 := by
  have h := compactPoint_t s ht hm
  have hp := (compactPoint s ht hm).hr
  rw [scaleX,div_eq_iff (sub_pos.mpr ht.2).ne']
  rw [div_eq_iff (by positivity)] at h
  linarith

private theorem cast_ne (i : Tangent) : i.castSucc ≠ (4:Idx) := by fin_cases i <;> decide

theorem logPullback (s : Rate) {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) (i j : Idx) :
    let p := compactPoint s ht hm
    logMetric t μ i j = toLog p.r (kerrPullback p) i j := by
  intro p
  rw [← kerr_background]
  have ht' : p.r/(p.r+7/5) = t := compactPoint_t s ht hm
  have hm' : p.m = μ := rfl
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      change logMetric t μ 4 4 = toLog p.r (background p) 4 4
      simp only [log_uu,toLog,ite_true,background,of_apply,met_radial,ht']
      have hp := p.hr
      field_simp
    | cast j =>
      change logMetric t μ 4 _ = toLog p.r (background p) 4 _
      simp [log_ui,toLog,background,met_symm 4 j.castSucc,met_mixed]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      change logMetric t μ _ 4 = toLog p.r (background p) _ 4
      simp [log_iu,toLog,background,met_mixed]
    | cast j =>
      simp only [log_ij,toLog,cast_ne,ite_false,one_mul,background,of_apply,met_tangent,ht',hm']
      rw [scaleX_eq s ht hm]

theorem scale_tangent (t : ℝ) (ht : t < 1) :
    scaleX t * (t*(1-t)) = 7/5*t := by
  have : 0 < 1 - t := sub_pos.mpr ht
  unfold scaleX
  field_simp

private theorem metric_time_diff (t μ : ℝ) {i j : Tangent} (hi : i ≠ 0) :
    DifferentiableAt ℝ (fun z => metric z μ i j) t := by
  have hh := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
  have hc := ((hh.pow 2).const_sub 1).differentiableAt
  have he' : DifferentiableAt ℝ cross t := hc
  have hF (z) := metric_affine z μ (j := j) (Or.inl hi)
  rw [show (fun z => metric z μ i j) = _ from funext hF]
  fun_prop

theorem log_tangent_dot {t : ℝ} (ht : t < 1) (μ : ℝ) {i j : Tangent} (hi : i ≠ 0) :
    t*(1-t)*deriv (fun z => logMetric z μ i.castSucc j.castSucc) t =
      scaleX t * metricDot t μ i j := by
  have hh : HasDerivAt scaleX ((7/5)/(1-t)^2) t := by
    apply ((hasDerivAt_const t ((7:ℝ)/5)).div ((hasDerivAt_id' t).const_sub 1)
      (sub_pos.mpr ht).ne').congr_deriv
    ring
  simp only [log_ij]
  rw [(hh.fun_mul (metric_time_diff t μ (j := j) hi).hasDerivAt).deriv,metricDot]
  have := sub_pos.mpr ht
  unfold scaleX
  field_simp

#print axioms logPullback
#print axioms log_tangent_dot
end PC3461.Evans.Geometry
