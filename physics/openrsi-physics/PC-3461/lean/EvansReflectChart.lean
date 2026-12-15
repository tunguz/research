import EvansReflect
import EvansFiveCoordinates

/-! Relate the compactified tensor directly to the physical chart in
which the linearized Einstein equation is proved. The defining function
is the reciprocal of the Kerr radial coordinate R. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol

def physical (x : Coord) : Coord := ![x 0,x 1,x 2,x 3,y (x 4)]
def compact (x : Coord) : Coord := ![x 0,x 1,x 2,x 3,(Kerr.R (x 4))⁻¹]
def jac (x : Coord) : Square := Matrix.diagonal (jacobian (x 4))

theorem physical_mem {x : Coord} (hx : x ∈ strip) (hr : 0 < x 4) :
    physical x ∈ chartInterior :=
  ⟨zero_lt_one.trans (y_large hx.1 hr.ne'),hx.2⟩

theorem compact_physical {x : Coord} (hr : 0 < x 4) : compact (physical x) = x := by
  have h : (Kerr.R (y (x 4)))⁻¹ = x 4 := by
    rw [Kerr.R,Kerr.s,y,sub_add_cancel,Real.sqrt_sq (inv_nonneg.mpr hr.le),inv_inv]
  funext i
  fin_cases i <;> first | rfl | exact h

theorem physical_compact {x : Coord} (hx : x ∈ chartInterior) : physical (compact x) = x := by
  have h : y (Kerr.R (x 4))⁻¹ = x 4 := by
    rw [y,inv_inv,Kerr.R_sq hx.1.le,Kerr.s,add_sub_cancel_right]
  funext i
  fin_cases i <;> first | rfl | exact h

theorem compact_mem {x : Coord} (hx : x ∈ chartInterior) (hy : 13/5 < x 4) :
    compact x ∈ strip ∧ 0 < compact x 4 := by
  have hR : 0 < Kerr.R (x 4) := Kerr.R_pos hx.1.le
  have hp := inv_pos.mpr hR
  refine ⟨⟨⟨?_,?_⟩,hx.2⟩,hp⟩
  · exact (by norm_num : -(1/2:ℝ) < 0).trans hp
  · change (Kerr.R (x 4))⁻¹ < 1/2
    rw [inv_lt_comm₀ hR (by norm_num)]
    have hs := Kerr.R_sq hx.1.le
    unfold Kerr.s at hs
    norm_num
    nlinarith

theorem coordinate_limit : Tendsto (fun q => (Kerr.R q)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ Kerr.s tendsto_id))

theorem compact_smooth : ContDiffOn ℝ ∞ compact chartInterior := by
  have he (i : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) i chartInterior
  have hR : ContDiffOn ℝ ∞ (fun x : Coord => Kerr.R (x 4)) chartInterior :=
    ((he 4).add contDiffOn_const).sqrt
      (fun x hx => by have := hx.1; unfold Kerr.s; positivity)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3
  · exact hR.inv (fun _ h => (Kerr.R_pos h.1.le).ne')

theorem physical_smooth :
    ContDiffOn ℝ ∞ physical (strip ∩ {x | 0 < x 4}) := by
  have he (i : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) i
    (strip ∩ {x | 0 < x 4})
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3
  · exact (((he 4).inv (fun x h => (show 0 < x 4 from h.2).ne')).pow 2).sub contDiffOn_const

theorem jac_deriv {x : Coord} (hr : 0 < x 4) (i j : Idx) :
    HasDerivAt (fun z => physical (chartLine x j z) i) (jac x i j) 0 := by
  have h (u : Idx) := show HasDerivAt (fun z => chartLine x j z u) (axis u j) 0 by
    simp only [chartLine_apply]
    simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul (axis u j)).const_add (x u))
  have hy : HasDerivAt y (-2/(x 4)^3) (chartLine x j 0 4) := by
    simpa [chartLine] using y_deriv hr.ne'
  have hJ (k : Idx) : jac x k j = axis k j * jacobian (x 4) k := by
    rw [jac,Matrix.diagonal_apply,axis]
    by_cases he : k = j <;> simp [he,Ne.symm]
  rw [hJ]
  fin_cases i
  · simpa [jacobian] using! h 0
  · simpa [jacobian] using! h 1
  · simpa [jacobian] using! h 2
  · simpa [jacobian] using! h 3
  · exact hy.scomp 0 (h 4)

theorem Reflecting.chart {s : Rate} {a : Amplitude} {H : MetricField} (h : Reflecting s a H)
    {x : Coord} (hx : x ∈ strip) (hr : 0 < x 4) (ε : ℝ) :
    (x 4)^2 • ((jac x)ᵀ *
      (kerrChart (physical x) + ε • chartLift s H (physical x)) * jac x) =
      Matrix.of (extension s a ε x) := by
  obtain ⟨hy,hm,hw⟩ := chartPoint_eq s (physical_mem hx hr)
  rw [kerrChart_eq s,← kerr_background,chartLift]
  ext i j
  rw [jac,Matrix.diagonal_transpose,Matrix.smul_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Matrix.of_apply,smul_eq_mul]
  rw [← h.agrees (chartPoint s (physical x)) x hx hr hy hm hw ε i j,pull]
  rw [show physical x 0 = x 0 from rfl]
  ring

#print axioms compact_physical
#print axioms physical_compact
#print axioms coordinate_limit
#print axioms compact_smooth
#print axioms physical_smooth
#print axioms jac_deriv
#print axioms Reflecting.chart
end PC3461.Evans.Reflect
