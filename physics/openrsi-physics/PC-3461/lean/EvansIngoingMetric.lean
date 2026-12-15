import EvansIngoingMode

/-! In the advanced metric the coefficient of dy² vanishes exactly
and the coefficient g(v,y) is positive, right up to y=0. -/
open Set Matrix Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Future
open Symbol

def redshift (y : ℝ) := A y / (19/14 * D y)
def size (y : ℝ) := D y / X y

def form (y m d e : ℝ) : Square :=
  let F := size y
  let L := twist y
  let v := 1 - m^2
  !![-redshift y*y^2 + F*L^2, F*L, 0, F*L*m/2, d;
     F*L, F, 0, F*m/2, 0;
     0,0,X y/(4*v),0,0;
     F*L*m/2,F*m/2,0,F*m^2/4 + X y*v/4,0;
     d,0,0,0,e]

def advancedMetric (x : Coord) : Square :=
  form (x 4) (x 2) (redshift (x 4) * speed (x 4)) 0

private theorem num (n : ℕ) (p : Domain) :
    (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p

theorem radial_balance {y : ℝ} (hy : -1 < y) :
    redshift y * speed y^2 = X y/(4*A y) := by
  have hd := D_pos y
  have ha := A_pos hy
  rw [speed_sq hy,redshift]
  field_simp

theorem form_background (p : Domain) :
    background p = form p.r p.m 0 (redshift p.r * speed p.r^2 / p.r^2) := by
  have hr := p.hr
  have hv := p.hv
  rw [radial_balance (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [background,met,form,redshift,size,twist,X,A,D,Den.val,
      num 5,num 7,num 14,num 125,num 350,num 931,num 1176] <;>
    field_simp <;> ring_nf

theorem form_cancel {y : ℝ} (hy : 0 < y) (m : ℝ) :
    (jac y)ᵀ * form y m 0 (redshift y * speed y^2 / y^2) * jac y =
      form y m (redshift y * speed y) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac,form,Matrix.mul_apply,Fin.sum_univ_succ,Idx,pole]
    <;> field_simp <;> ring

theorem pullback_kerr (s : Rate) {x : Coord} (hx : x ∈ chartInterior) :
    pullback kerrChart x = advancedMetric x := by
  obtain ⟨hr,hm,_⟩ := chartPoint_eq s (stationary_mem hx)
  rw [pullback,kerrChart_eq s,← kerr_background,form_background,hr,hm]
  exact form_cancel hx.1 (x 2)

theorem redshift_pos {y : ℝ} (hy : -1 < y) : 0 < redshift y :=
  div_pos (A_pos hy) (mul_pos (by norm_num) (D_pos y))

theorem advanced_cross {x : Coord} (hx : x ∈ collar) :
    0 < advancedMetric x 0 4 ∧ advancedMetric x 4 4 = 0 :=
  ⟨mul_pos (redshift_pos (radius_range hx)) (speed_pos (radius_range hx)),rfl⟩

def patch : Set Coord := {x | -1 < x 4 ∧ x 2 ∈ Ioo (-1:ℝ) 1}

theorem patch_open : IsOpen patch :=
  (isOpen_lt continuous_const (continuous_apply (4 : Idx))).inter
    (isOpen_Ioo.preimage (continuous_apply (2 : Idx)))

theorem collar_subset : collar ⊆ patch := fun _ hx => ⟨radius_range hx,hx.2⟩

theorem metric_smooth (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => advancedMetric x i j) patch := by
  have he (k : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) k patch
  have hr : MapsTo (fun x => x 4) patch (Ioi (-1:ℝ)) := fun _ hx => hx.1
  have hx := X_smooth.comp_contDiffOn (he 4)
  have ht := twist_smooth.comp_contDiffOn (he 4)
  have hs := speed_smooth.comp (he 4) hr
  have hf : ContDiffOn ℝ ∞ (fun x => size (x 4)) patch :=
    (D_smooth.comp_contDiffOn (he 4)).div hx (fun _ h => (X_pos h.1).ne')
  have hd : ContDiffOn ℝ ∞ (fun x => redshift (x 4)) patch :=
    (A_smooth.comp_contDiffOn (he 4)).div (contDiffOn_const.mul (D_smooth.comp_contDiffOn (he 4)))
      (fun _ _ => (mul_pos (by norm_num) (D_pos _)).ne')
  have hv (x : Coord) (h : x ∈ patch) : 4 * (1 - (x 2)^2) ≠ 0 := by
    have : 0 < 1 - (x 2)^2 := by nlinarith [mul_pos (sub_pos.mpr h.2.2) (sub_pos.mpr h.2.1)]
    positivity
  fin_cases i <;> fin_cases j <;> norm_num [advancedMetric,form] <;>
    first | exact hx.div (by fun_prop) hv |
      fun_prop

theorem form_det (y m d : ℝ) (hv : 0 < 1-m^2) :
    (form y m d 0).det = -(d^2 * size y * X y^2/16) := by
  rw [det_succ_row _ 4]
  norm_num [Fin.sum_univ_succ,form,Idx]
  have h₄ : (4 : Fin 5).succAbove = Fin.castSucc := Fin.succAbove_last
  have h₃ : (3 : Fin 4).succAbove = Fin.castSucc := Fin.succAbove_last
  rw [h₄,det_succ_column _ 3]
  norm_num [Fin.sum_univ_succ,Matrix.submatrix_apply,h₃,det_fin_three]
  field_simp
  ring

theorem advanced_unit {x : Coord} (hx : x ∈ patch) : IsUnit (advancedMetric x) := by
  have h := hx.1
  have hv : 0 < 1 - (x 2)^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2.2) (sub_pos.mpr hx.2.1)]
  have hsize : 0 < size (x 4) := div_pos (D_pos _) (X_pos h)
  have hd := redshift_pos h
  have hs := speed_pos h
  have hp := X_pos h
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,advancedMetric,form_det _ _ _ hv]
  exact (neg_neg_of_pos (by positivity)).ne

#print axioms metric_smooth
#print axioms form_det
#print axioms advanced_unit
#print axioms form_background
#print axioms form_cancel
#print axioms pullback_kerr
#print axioms advanced_cross
end PC3461.Evans.Future
