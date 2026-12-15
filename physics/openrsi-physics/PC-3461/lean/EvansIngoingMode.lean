import EvansIngoingFrame

/-! Formula for the perturbation in the advanced chart.
All expressions in the extension are defined at the horizon. -/
open Set Matrix Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PC3461.Evans.Future
open Symbol

def collar : Set Coord :=
  {x | x 4 ∈ Ico 0 (Pack.cut .inner) ∧ x 2 ∈ Ioo (-1:ℝ) 1}

def mode (s : Rate) (q : ℝ → Fin 10 → ℝ) (x : Coord) : Square :=
  let F := frame (x 4) (x 2)
  (Real.exp (w s * x 0) * weight s (x 4) * X (x 4)) •
    (Fᵀ * Geometry.amplitudes (x 2) (q (x 4)) * F)

theorem pullback_mode {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g)
    (q : ℝ → Fin 10 → ℝ)
    (h : ∀ y ∈ Ioo 0 (Pack.cut .inner), ∀ l : Fin 10,
      physicalSum .inner s a y (Fin.castAdd 10 l) =
        radialEnvelope .inner s y * y ^ order l * q y l)
    {x : Coord} (hx : x ∈ collar) (hy : 0 < x 4) :
    pullback (chartMode s a B g) x = mode s q x := by
  let p := chartPoint s (stationary x)
  have hp : p.r = x 4 ∧ p.m = x 2 := by
    have z := chartPoint_eq s (stationary_mem (show x ∈ chartInterior from ⟨hy,hx.2⟩))
    exact ⟨z.1,z.2.1⟩
  have hr : p.r ≤ 1 := hp.1.le.trans (hx.1.2.trans (Pack.cut_lt .inner)).le
  have hq (l : Fin 10) : Q .inner s a p l =
      radialEnvelope .inner s (x 4) * (x 4)^order l * q (x 4) l := by
    rw [Q,hp.1]
    exact h (x 4) ⟨hy,hx.1.2⟩ l
  change (jac (x 4))ᵀ * joinedField s a B g (x 0 - time (x 4)) p * jac (x 4) = _
  rw [hg.inner _ p hr,inner_field,amplitudes_scale _ _ _ _ _ hq,hp.1,hp.2,mode]
  simp only [frame_eq hy,transpose_mul,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  rw [mul_right_comm (Real.exp _),cancel_time s _ hy]

theorem coord_smooth (k : Idx) : ContDiffOn ℝ ∞ (fun x => x k) collar :=
  contDiffOn_apply ℝ _ k collar

theorem radius_range : MapsTo (fun x => x 4) collar (Ioi (-1:ℝ)) :=
  fun _ hx => lt_of_lt_of_le (by norm_num) hx.1.1

theorem frame_smooth (i : Fin 4) (j : Idx) :
    ContDiffOn ℝ ∞ (fun x => frame (x 4) (x 2) i j) collar := by
  have h (x : Coord) (hx : x ∈ collar) : X (x 4) ≠ 0 := (X_pos (radius_range hx)).ne'
  have ht := twist_smooth.comp_contDiffOn (coord_smooth 4)
  have hu := speed_smooth.comp (coord_smooth 4) radius_range
  have hd := X_smooth.comp_contDiffOn (coord_smooth 4)
  fin_cases i <;> fin_cases j <;> norm_num [frame] <;>
    first | exact contDiffOn_const | exact ht | exact hu.neg.div hd h |
      exact ((coord_smooth 4).pow 2).div hd h | fun_prop

theorem v_pos {x : Coord} (hx : x ∈ collar) : 0 < 1 - (x 2)^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.2.2) (sub_pos.mpr hx.2.1)]

theorem amplitudes_smooth {q : ℝ → Fin 10 → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico 0 (Pack.cut .inner))) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => Geometry.amplitudes (x 2) (q (x 4)) i j) collar := by
  have hq' (l : Fin 10) : ContDiffOn ℝ ∞ (fun x => q (x 4) l) collar :=
    (contDiffOn_pi.mp hq l).comp (coord_smooth 4) (fun _ hx => hx.1)
  have hm := coord_smooth 2
  have hv (x : Coord) (hx : x ∈ collar) : 1 - (x 2)^2 ≠ 0 := (v_pos hx).ne'
  fin_cases i <;> fin_cases j <;> norm_num [Geometry.amplitudes] <;>
    repeat' first
      | exact hq' _
      | exact hm
      | exact contDiffOn_const
      | exact hv
      | apply ContDiffOn.inv
      | apply ContDiffOn.neg
      | apply ContDiffOn.mul
      | apply ContDiffOn.add


theorem mode_smooth (s : Rate) {q : ℝ → Fin 10 → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico 0 (Pack.cut .inner))) (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => mode s q x i j) collar := by
  have hw := (weight_smooth s).comp (coord_smooth 4) radius_range
  have hx := X_smooth.comp_contDiffOn (coord_smooth 4)
  simp only [mode,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  refine ((((contDiffOn_const.mul (coord_smooth 0)).exp.mul hw).mul hx).mul ?_)
  exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ =>
    (frame_smooth l i).mul (amplitudes_smooth hq l k)).mul (frame_smooth k j)

#print axioms pullback_mode
#print axioms mode_smooth
end PC3461.Evans.Future
