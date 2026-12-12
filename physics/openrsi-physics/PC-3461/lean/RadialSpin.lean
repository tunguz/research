import RadialConserve
import FieldTangent

/- The primitive angular field has exactly unit angular velocity
when its parameter is measured in radians. The stabilizer acts
linearly in the normal chart, including its derivative away from
the center of the disk. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {a : Data H} {p : H} {b : Action.Frame} {P Q : Rod}

def per (P : Rod) : Plane := (2*Real.pi)⁻¹ • direction P

theorem per_turn (P : Rod) (u : ℝ) : flow (per P) u=circle P (↑(u/(2*Real.pi))) := by
  rw [← flow_rod]
  simp [flow,per,smul_smul,div_eq_mul_inv]

theorem angle_rad (u : ℝ) :
    (AddCircle.toCircle (↑(u/(2*Real.pi)) : UnitAddCircle) : ℂ) = Complex.exp (u * Complex.I) := by
  simp only [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp]
  rw [mul_div_cancel₀ _ (show 2*Real.pi ≠ 0 by positivity)]

theorem normal_D {t : Torus} {u v : T} (e : Rel a p p u v t) (ht : t +ᵥ p=p)
    (m : R (a.coord p) t u=v) (x : T) :
    D a p p t u x = R (a.coord p) t x := by
  let L := R (a.coord p) t
  change L u=v at m
  have c : shift a p p t =ᶠ[𝓝 u] L := by
    filter_upwards [(a.coord p).open_source.eventually_mem e.source,
      L.continuous.continuousAt.eventually ((a.coord p).open_source.eventually_mem
        (show L u ∈ _ by rw [m]; exact e.target))] with y hy ey
    change (a.coord p).symm (t +ᵥ a.coord p y)=L y
    rw [(a.action.chart p).radial t ht y hy]
    exact (a.coord p).left_inv ey
  exact DFunLike.congr_fun (c.fderiv_eq.trans L.hasFDerivAt.fderiv) _

namespace Spin
variable (d : Axis (a.action.chart p) b P Q)
include d

theorem fixed (s : UnitAddCircle) : circle P s +ᵥ p=p := (d.stabilizer _).mpr ⟨s,rfl⟩

theorem real_axis (s : UnitAddCircle) :
    R (a.coord p) (circle P s) b.f=b.combine (0,(s.toCircle:ℂ)) := by
  have e := d.rotation s 1
  simpa [b.normal] using e

theorem imag_axis (s : UnitAddCircle) :
    R (a.coord p) (circle P s) b.g=b.combine (0,(s.toCircle:ℂ)*Complex.I) := by
  have e := d.rotation s Complex.I
  simpa [b.normal] using e

theorem primitive_rate {x : ℝ} (hx : x • b.f ∈ (a.coord p).source) :
    V (a.coord p) (x • b.f) (per P)=x • b.g := by
  let F (t : ℝ) := Complex.exp (t*Complex.I)*(x:ℂ)
  have m : HasDerivAt F (Complex.I*x) 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const (x:ℂ))
  have j := (disk b).hasFDerivAt.comp_hasDerivAt 0 m
  have u : disk b (Complex.I*x)=x • b.g := by
    change b.combine (0,Complex.I*x)=_
    simp [b.normal]
  rw [u] at j
  have z : disk b (x:ℂ)=x • b.f := by
    change b.combine (0,(x:ℂ))=_
    simp [b.normal]
  have c := j.continuousAt
  have o : (disk b ∘ F) 0 ∈ (a.coord p).source := by simpa [F,z] using hx
  apply (a.move_D p hx (per P)).unique
  apply j.congr_of_eventuallyEq
  filter_upwards [c.eventually ((a.coord p).open_source.eventually_mem o)] with y hy
  have k := d.acts (↑(y/(2*Real.pi))) (z.symm ▸ hx : disk b (x:ℂ) ∈ (a.coord p).source)
  rw [angle_rad] at k
  change circle P (↑(y/(2*Real.pi))) +ᵥ a.coord p (disk b (x:ℂ))=a.coord p (disk b (F y)) at k
  rw [z] at k
  rw [Action.move,per_turn,k]
  exact (a.coord p).left_inv hy

end Spin

theorem velocity_axis [ContinuousVAdd Torus H] (d : Axis (a.action.chart p) b P Q)
    (v : Plane) : dot b.f (velocity (a.coord p) v)=0 := by
  let s := angle (-1) (by simp)
  have e := (a.action.chart p).metric _ (Spin.fixed d s) b.f (velocity (a.coord p) v)
  have n : R (a.coord p) (circle P s) b.f= -b.f := by
    rw [Spin.real_axis d s,show (s.toCircle:ℂ) = -1 from angle_to _ _]
    simp [b.normal]
  change dot (R (a.coord p) (circle P s) b.f)
    (R (a.coord p) (circle P s) (velocity (a.coord p) v)) = _ at e
  rw [n,(a.action.chart p).R_fix (Spin.fixed d s) v,← neg_one_smul ℝ b.f,dot_smul'] at e
  linarith

#print axioms normal_D
#print axioms Spin.primitive_rate
#print axioms velocity_axis
end PC3461.Field
end
