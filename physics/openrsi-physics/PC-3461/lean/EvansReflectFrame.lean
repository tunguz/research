import EvansReflectData

/-! Components on the doubled compactified chart (τ,ψ,μ,φ,ρ).
All four angular-time components and the radial metric are rescaled by
the same defining function squared after the radial coordinate change. -/
open Set Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol

abbrev Coord := Idx → ℝ

def strip : Set Coord := {x | x 4 ∈ collar ∧ x 2 ∈ Ioo (-1:ℝ) 1}

def modes (s : Rate) (a : Amplitude) (r : ℝ) (l : Fin 10) :=
  data s a r (Fin.castAdd 10 l)

def frame (x : Coord) := Geometry.coframe (t (x 4)) (x 2)

def stress (s : Rate) (a : Amplitude) (x : Coord) (i j : Fin 4) :=
  Real.exp (w s*x 0) * ((frame x)ᵀ * Geometry.amplitudes (x 2) (modes s a (x 4))
    * frame x) i j

def normal (r : ℝ) := 1/(t r ^ 2 * (1 + 19/5*r^2))

def tangential (x : Coord) := Geometry.metric (t (x 4)) (x 2)

theorem strip_open : IsOpen strip :=
  (isOpen_Ioo.preimage (continuous_apply (4:Idx))).inter
    (isOpen_Ioo.preimage (continuous_apply (2:Idx)))

theorem smooth_modes (s : Rate) (a : Amplitude) : ContDiffOn ℝ ∞ (modes s a) collar :=
  contDiffOn_pi.mpr fun l => contDiffOn_pi.mp (data_smooth s a) (Fin.castAdd 10 l)

theorem angular_pos {x : Coord} (hx : x ∈ strip) : 0 < 1 - x 2 ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.2.1) (sub_pos.mpr hx.2.2)]

theorem smooth_amplitudes (s : Rate) (a : Amplitude) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x : Coord => Geometry.amplitudes (x 2) (modes s a (x 4)) i j)
      strip := by
  have hq (l : Fin 10) : ContDiffOn ℝ ∞ (fun x : Coord => modes s a (x 4) l) strip :=
    (contDiffOn_pi.mp (smooth_modes s a) l).comp (contDiffOn_apply ℝ (fun _ => ℝ) 4 strip)
      (fun _ hx => hx.1)
  fin_cases i <;> fin_cases j <;> norm_num [Geometry.amplitudes] <;>
    fun_prop (disch := exact fun _ hx => (angular_pos hx).ne')

theorem smooth_frame (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => frame x i j) strip := by
  have hb (r : ℝ) : fibre r ≠ 0 := by unfold fibre; positivity
  have h : ContDiffOn ℝ ∞ (fun x : Coord => Geometry.cross (t (x 4))/fibre (t (x 4))) strip :=
    ContDiffOn.div (by unfold Geometry.cross t; fun_prop) (by unfold fibre t; fun_prop)
      (fun _ _ => hb _)
  fin_cases i <;> fin_cases j <;> norm_num [frame,Geometry.coframe] <;>
    first | exact h | unfold t; fun_prop | fun_prop

theorem smooth_stress (s : Rate) (a : Amplitude) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => stress s a x i j) strip := by
  simp only [stress,Matrix.mul_apply,transpose_apply]
  exact ContDiffOn.mul (by fun_prop) (ContDiffOn.sum fun k _ =>
    (ContDiffOn.sum fun l _ => (smooth_frame l i).mul (smooth_amplitudes s a l k)).mul
      (smooth_frame k j))

theorem smooth_normal : ContDiffOn ℝ ∞ normal collar :=
  ContDiffOn.div contDiffOn_const (by unfold t; fun_prop)
    (fun _ h => by have := t_pos h; positivity)

theorem smooth_tangential (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => tangential x i j) strip := by
  have hb (r : ℝ) : fibre r ≠ 0 := by unfold fibre; positivity
  have hg : ContDiffOn ℝ ∞ (fun x : Coord => t (x 4)) strip := by unfold t; fun_prop
  have hf : ContDiffOn ℝ ∞ (fun x : Coord => fibre (t (x 4))) strip := by unfold fibre; fun_prop
  have hd : ContDiffOn ℝ ∞ (fun x : Coord => Geometry.cross (t (x 4))) strip :=
    by unfold Geometry.cross; fun_prop
  have ht : ContDiffOn ℝ ∞ (fun x : Coord => timeCoeff (t (x 4))) strip :=
    ContDiffOn.div (by unfold lapseRatio; fun_prop) (by fun_prop)
      (fun _ _ => mul_ne_zero (by norm_num) (hb _))
  fin_cases i <;> fin_cases j <;> norm_num [tangential,Geometry.metric] <;>
    fun_prop (disch := first | exact fun _ _ => hb _ | exact fun _ hx => (angular_pos hx).ne')

#print axioms smooth_stress
#print axioms smooth_tangential
#print axioms smooth_normal
end PC3461.Evans.Reflect
