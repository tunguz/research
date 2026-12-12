import KerrScaling
import KerrPeriods

/- The two-sided near-horizon limit on every tangent vector in the
regular polar chart. The normalized pullback identifies its quadratic
form with the one used in the full (including both axes) classification. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global
variable (p : Horizon) {x : ℝ}

def throat (x ρ V dr dx : ℝ) (u : Plane) :=
  p.G x*(2*V*dr-p.c*ρ^2*V^2)+dx^2/(p.Q x/p.G x)+
    p.H x (u+(ρ*V) • p.e) (u+(ρ*V) • p.e)

theorem at_zero (hx : x ∈ I) (ρ V dr dx : ℝ) (u : Plane) :
    p.regularized x ρ V dr dx u 0 = p.throat x ρ V dr dx u := by
  have ec : p.c = 4*p.r^2*p.E₀ p.R/(p.A*p.B) := by
    rw [p.curvature,E₀,R]
    ring
  have eu : p.U₀ x p.R = p.U x := rfl
  have ea : p.A₀ p.R = p.A := rfl
  have eb : p.B₀ p.R = p.B := rfl
  unfold regularized
  dsimp only
  rw [p.corrected_zero,p.square_zero,p.χ_horizon,eu,ea,eb,throat,p.radial_eq hx,ec,
    div_div_eq_mul_div,div_div,linTerm]
  have f := p.F_horizon hx
  unfold H diag
  rw [ea,eb]
  linear_combination 2*p.G x*V*dr*f

theorem continuous (hx : x ∈ J) (ρ V dr dx : ℝ) (u : Plane) :
    ContinuousAt (p.regularized x ρ V dr dx u) 0 := by
  have hc := p.corrected_cont ρ V u
  have hc₁ := continuousAt_pi.mp hc 0
  have hc₂ := continuousAt_pi.mp hc 1
  have hs : ContinuousAt (p.square ρ) 0 := by unfold square; fun_prop
  have ha : ContinuousAt (fun ε => p.A₀ (p.square ρ ε)) 0 := by unfold A₀; fun_prop
  have hb : ContinuousAt (fun ε => p.B₀ (p.square ρ ε)) 0 := by unfold B₀; fun_prop
  have hu : ContinuousAt (fun ε => p.U₀ x (p.square ρ ε)) 0 := by unfold U₀; fun_prop
  have hf₀ : ContinuousAt (fun ε => p.f₀ (p.square ρ ε)) 0 := by unfold f₀; fun_prop
  have hf : ContinuousAt (fun ε => p.F x (p.square ρ ε)) 0 := by
    unfold F
    have h := p.pR
    fun_prop (disch := simp only [p.square_zero]; first | exact (p.pA₀ h).ne' | exact (p.pB₀ h).ne' | exact (p.pf₀ h).ne')
  have hi := Ioo_subset_Icc_self hx
  have hC := p.pC.ne'
  have hD := p.pD.ne'
  have hΔ := (p.pΔ hi).ne'
  have hxx : 4*(1-x^2) ≠ 0 := by
    have ht : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
    exact mul_ne_zero (by norm_num) (sub_pos.mpr ht).ne'
  have hh := (p.pU₀ hi p.pR).ne'
  have hab := (mul_pos (p.pA₀ p.pR) (p.pB₀ p.pR)).ne'
  have hd : ContinuousAt (fun ε => p.diag x (p.square ρ ε) (p.corrected ρ V u ε)
      (p.corrected ρ V u ε)) 0 := by
    unfold diag
    fun_prop (disch := assumption)
  have hn : ContinuousAt (fun ε => p.one x (p.corrected ρ V u ε)) 0 := by
    unfold one
    fun_prop (disch := assumption)
  have hj : ContinuousAt (fun ε => p.χ x (p.square ρ ε)) 0 := by
    unfold χ
    fun_prop (disch := simp only [p.square_zero]; assumption)
  have he : ContinuousAt (fun ε => p.E₀ (p.square ρ ε)) 0 := by unfold E₀; fun_prop
  unfold regularized linTerm
  dsimp only
  fun_prop (disch := first | assumption | simp only [p.square_zero]; assumption)

theorem limit (hx : x ∈ J) (ρ V dr dx : ℝ) (u : Plane) :
    Tendsto (p.scaled x ρ V dr dx u) (𝓝[≠] (0:ℝ)) (𝓝 (p.throat x ρ V dr dx u)) := by
  have hi := Ioo_subset_Icc_self hx
  rw [← p.at_zero hi]
  apply (p.continuous hx ρ V dr dx u).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(p.positive ρ).filter_mono nhdsWithin_le_nhds] with ε he h
  exact (p.cancel hi ρ V dr dx u he h).symm

open AdSGeometry

theorem metric {x : E} (hx : ξ x ∈ J) (t : E) :
    p.throat (ξ x) (AdSGeometry.r x) (AdSGeometry.v t) (AdSGeometry.r t) (ξ t)
      (p.toPhysical ![θ t,η t]) = Norm.metric p.data p.c x t t := by
  have hi := Ioo_subset_Icc_self hx
  have e : p.toPhysical (Norm.raised x t) = p.toPhysical ![θ t,η t]+(AdSGeometry.r x*AdSGeometry.v t) • p.e := by
    simp [Norm.raised,toPhysical,add_smul]
    abel
  rw [Norm.metric,p.angular hi,p.det hi,e,throat]
  change _ = p.G (ξ x)*_ + _ + _
  ring

theorem normalized_limit {x : E} (hx : ξ x ∈ J) (t : E) :
    Tendsto (fun ε => -p.Λ*p.scaled (ξ x) (AdSGeometry.r x) (AdSGeometry.v t) (AdSGeometry.r t)
      (ξ t) (p.toPhysical ![θ t,η t]) ε) (𝓝[≠] (0:ℝ))
      (𝓝 (p.frame.space.chart.g (p.frame.change x)
        (AdSGeometry.D p.frame.change x t) (AdSGeometry.D p.frame.change x t))) := by
  rw [p.frame.pullback hx]
  exact ((p.metric hx t) ▸ (p.limit hx (AdSGeometry.r x) (AdSGeometry.v t) (AdSGeometry.r t) (ξ t)
    (p.toPhysical ![θ t,η t])).const_mul (-p.Λ))

#print axioms at_zero
#print axioms limit
#print axioms metric
#print axioms normalized_limit
end PC3461.Kerr.Horizon
end
