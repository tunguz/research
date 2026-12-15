import EvansTransverseUnique
import EvansDisplacementData

/-! Solve the residual displacement ODE in the physical radius.
The radial component is given by conservation of N times the radial
displacement. The other four components then follow by quadrature. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans
open Symbol

def lapseShift (y : ℝ) : ℝ := Real.sqrt ((5*y+26)/(5*y+7)*(12/31))

theorem lapseShift_one : lapseShift 1 = 1 := by norm_num [lapseShift]

theorem lapseShift_deriv (u : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt lapseShift (L y u 0 0 * lapseShift y / y) y := by
  have hp : 0 < (5*y+26)/(5*y+7)*(12/31) := by positivity
  have hx := ((hasDerivAt_id' y).const_mul 5)
  have hc := (((hx.add_const 26).div (hx.add_const 7) (by dsimp; positivity)).mul_const
    (12/31)).sqrt hp.ne'
  refine hc.congr_deriv ?_
  have hr := Real.sqrt_pos.mpr hp
  simp only [Pi.div_apply]
  have he : L y u 0 0 = (-95*y)/(2*(5*y+7)*(5*y+26)) := by
    norm_num [L,shiftLaw,Fraction.val,Fraction.param]
    field_simp
  rw [he,lapseShift]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem shift_column (y u : ℝ) (i : Fin 5) (v : Amplitude) :
    (L y u *ᵥ v) i = L y u i 0 * v 0 := by
  have hz (j : Fin 5) (hj : j ≠ 0) : L y u i j = 0 := by
    rw [L,of_apply, show shiftLaw i j = Fraction.zero by
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hj rfl)]
    simp [Fraction.zero,Fraction.val,Fraction.param]
  rw [mulVec,dotProduct,Finset.sum_eq_single 0]
  · intro j _ hj
    rw [hz j hj,zero_mul]
  · simp

def shiftSpeed (u : ℝ) (g : Amplitude) (i : Fin 5) (y : ℝ) : ℝ :=
  (L y u i 0 * (lapseShift y * g 0)) / y

theorem shiftSpeed_cont (u : ℝ) (g : Amplitude) (i : Fin 5) :
    ContinuousOn (shiftSpeed u g i) (Ioi 0) := by
  have he : ContinuousOn lapseShift (Ioi 0) := fun _ hy =>
    (lapseShift_deriv u hy).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun y => L y u i 0) (Ioi 0) :=
    (radial_fraction_smooth u (shiftLaw i 0)).continuousOn
  exact (hl.mul (he.mul continuousOn_const)).div continuousOn_id
    (fun y hy => (show 0 < y from hy).ne')

def displacement (u : ℝ) (g : Amplitude) (y : ℝ) : Amplitude := fun i =>
  if i = 0 then lapseShift y * g 0 else g i + ∫ t in (1:ℝ)..y, shiftSpeed u g i t

theorem displacement_one (u : ℝ) (g : Amplitude) : displacement u g 1 = g := by
  funext i
  by_cases h : i = 0 <;> simp [displacement,h,lapseShift_one]

theorem displacement_zero (u : ℝ) (g : Amplitude) (y : ℝ) :
    displacement u g y 0 = lapseShift y * g 0 := by simp [displacement]

theorem displacement_fixed (u : ℝ) (g : Amplitude) (h : g 0 = 0) (y : ℝ) :
    displacement u g y = g := by
  funext i
  by_cases hi : i = 0 <;> simp [displacement,hi,h,shiftSpeed]

theorem displacement_deriv (u : ℝ) (g : Amplitude) {y : ℝ} (hy : 0 < y) (i : Fin 5) :
    HasDerivAt (fun t => displacement u g t i)
      ((L y u *ᵥ displacement u g y) i / y) y := by
  rw [shift_column,displacement_zero]
  by_cases hi : i = 0
  · subst i
    simp only [displacement_zero]
    refine ((lapseShift_deriv u hy).mul_const (g 0)).congr_deriv ?_
    ring
  · have hc := shiftSpeed_cont u g i
    have hs : uIcc 1 y ⊆ Ioi (0:ℝ) := ordConnected_Ioi.uIcc_subset zero_lt_one hy
    have ht := intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc y hy)
      (hc.continuousAt (Ioi_mem_nhds hy))
    simp only [displacement, ite_eq_right hi]
    exact ht.const_add (g i)

#print axioms lapseShift_deriv
#print axioms displacement_deriv
#print axioms displacement_fixed
end PC3461.Evans
