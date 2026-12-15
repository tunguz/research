import EvansMetricPencil
import EvansIndices
import EvansChartDeriv

/-! Equal-spin Kerr–AdS in the nonrotating Hopf coordinates (T, Ψ, μ, φ, R),
AdS radius one. We use the radial function Δ = g⁻² and the fibre coefficient
H = h² in the conventions of Cardoso et al., arXiv:1312.5323, §7.
The physical radius R is positive. In the exterior R² = y + 7/5. -/
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Symbol

namespace Kerr

def Δ (M a R : ℝ) := 1 + R^2 - M*(1-a^2)/R^2 + M*a^2/R^4
def H (M a R : ℝ) := R^2 + M*a^2/R^2
def Ω (M a R : ℝ) := M*a/(R^2*H M a R)

def η (μ : ℝ) (U : Idx → ℝ) := U 1 + μ/2 * U 3

/-- The mass parameter here is M = r_M². -/
def metric (M a R μ : ℝ) (U V : Idx → ℝ) :=
  -(R^2 * Δ M a R / H M a R) * U 0 * V 0 + U 4 * V 4 / Δ M a R +
  R^2/4 * (U 2 * V 2 / (1-μ^2) + (1-μ^2)*U 3*V 3) +
  H M a R * (η μ U - Ω M a R * U 0) * (η μ V - Ω M a R * V 0)

def s : ℝ := 7/5
def ω : ℝ := Real.sqrt (19/14)
def mass := 2*s*(1+s)^2
def spin := s*ω/(1+s)
def R (y : ℝ) := Real.sqrt (y+s)

theorem ω_pos : 0 < ω := by unfold ω; positivity
theorem ω_sq : ω^2 = 19/14 := by unfold ω; rw [Real.sq_sqrt (by norm_num)]

theorem R_pos {y : ℝ} (hy : 0 ≤ y) : 0 < R y := by unfold R s; positivity
theorem R_sq {y : ℝ} (hy : 0 ≤ y) : R y ^ 2 = y+s := by
  unfold R s
  rw [Real.sq_sqrt (by positivity)]

theorem extremal {y : ℝ} (hy : 0 ≤ y) :
    Δ mass spin (R y) = y^2*(y+26/5)/(y+s)^2 := by
  rw [Δ,show R y^4 = (R y^2)^2 by ring,R_sq hy,mass,spin,div_pow,mul_pow,ω_sq]
  unfold s
  field_simp
  ring

theorem fibre {y : ℝ} (hy : 0 ≤ y) :
    H mass spin (R y) = ((y+s)^2+s^2*(19/5))/(y+s) := by
  rw [H,R_sq hy,mass,spin,div_pow,mul_pow,ω_sq]
  unfold s
  field_simp
  ring

theorem rotation {y : ℝ} (hy : 0 ≤ y) :
    Ω mass spin (R y) = ω * (2*s^2*(1+s)/((y+s)^2+s^2*(19/5))) := by
  rw [Ω,fibre hy,R_sq hy,mass,spin]
  unfold s
  field_simp

theorem horizon : Δ mass spin (R 0) = 0 ∧ Ω mass spin (R 0) = ω := by
  rw [extremal le_rfl,rotation le_rfl]
  norm_num [s]

theorem exterior {y : ℝ} (hy : 0 < y) : 0 < Δ mass spin (R y) := by
  rw [extremal hy.le]
  unfold s
  positivity

theorem growth (σ T : ℝ) : Real.exp (w σ * (ω*T)) = Real.exp (σ*T) := by
  change Real.exp (σ / ω * (ω*T)) = _
  rw [← mul_assoc,div_mul_cancel₀ _ ω_pos.ne']

def coordinates (τ ψ μ φ y : ℝ) : Idx → ℝ := ![τ/ω,ψ+τ,μ,φ,R y]

def jac (y : ℝ) (i : Idx) : Idx → ℝ :=
  ![axis 0 i / ω, axis 1 i + axis 0 i,axis 2 i,axis 3 i,axis 4 i / (2*R y)]

theorem jac_deriv (τ ψ μ φ y : ℝ) (hy : 0 < y) (i j : Idx) :
    HasDerivAt (fun z => coordinates (advance τ i z) (ψ+axis 1 i*z)
      (μ+axis 2 i*z) (φ+axis 3 i*z) (y+axis 4 i*z) j) (jac y i j) 0 := by
  have h (x c : ℝ) : HasDerivAt (fun z => x+c*z) c 0 := by
    simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add x)
  fin_cases j
  · exact (advance_deriv τ i).div_const ω
  · exact (h ψ _).add (advance_deriv τ i)
  · exact h μ _
  · exact h φ _
  · have hp : 0 < y+axis 4 i*0+s := by simp [s]; positivity
    change HasDerivAt (fun z => R (y+axis 4 i*z)) (axis 4 i / (2*R y)) 0
    simpa only [R,mul_zero,add_zero] using! (((h y (axis 4 i)).add_const s).sqrt hp.ne')

end Kerr

open Kerr in
def kerrPullback (p : Domain) : Square := Matrix.of fun i j =>
  metric mass spin (R p.r) p.m (jac p.r i) (jac p.r j)

private theorem chart_num (n : ℕ) (p : Domain) :
    (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p

open Kerr in
theorem kerr_background (p : Domain) : background p = kerrPullback p := by
  have hr := p.hr
  have hv := p.hv
  have hw := ω_pos
  have hT (c x y : ℝ) : c * (x/ω) * (y/ω) = c*x*y/(19/14) := by
    rw [← ω_sq]; field_simp
  have hY (x y : ℝ) : x / (2*R p.r) * (y / (2*R p.r)) =
      x*y / (4*(p.r+s)) := by
    rw [← R_sq hr.le]
    have h := R_pos hr.le
    field_simp
    ring
  have hΩ (c x : ℝ) : ω*c * (x/ω) = c*x := by field_simp
  have hj (i : Idx) : jac p.r i 4 = axis 4 i / (2*R p.r) := rfl
  ext i j
  simp only [background,kerrPullback,Matrix.of_apply,metric,hj,hY]
  simp only [η,jac,Matrix.cons_val_zero,hT,R_sq hr.le,extremal hr.le,Kerr.fibre hr.le,rotation hr.le,hΩ]
  fin_cases i <;> fin_cases j <;>
    norm_num [axis,met,Den.val,s,chart_num 5,chart_num 7,chart_num 14,chart_num 125,
      chart_num 350,chart_num 931,chart_num 1176] <;> field_simp <;> ring_nf
  simp

#print axioms Kerr.extremal
#print axioms Kerr.horizon
#print axioms Kerr.jac_deriv
#print axioms Kerr.exterior
#print axioms Kerr.growth
#print axioms kerr_background
end PC3461.Evans.Symbol
