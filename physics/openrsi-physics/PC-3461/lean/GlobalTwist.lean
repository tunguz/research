import GlobalRigid
import LensClassification

/- Positive twist fixes the sign convention on both angular planes.
The angular map of the closed Gram fields is determined by the interval
orientation and the difference between the two center gauges. -/
open Set Filter Topology BiaxialHorizon Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global

def Space.data (a : Space) := horizonData a.G a.P (fun t => a.Q t/a.G t) a.ω

structure Twisted (a : Space) : Prop where
  pos : 0 < a.K
  smooth : ContDiffOn ℝ ∞ a.ω I
  law : Law a (Real.sqrt a.K)

variable {a b : Space} {u t : ℝ}

theorem Twisted.axis (h : Twisted a) :
    AxisData (-1) 1 a.G a.P (fun t => a.Q t/a.G t) a.ω :=
  axisData_of_profile a.model.ordered a.model.cg a.model.cp a.model.cq h.smooth
    a.model.pg a.model.pp a.model.pq a.model.qa a.model.qb a.model.la a.model.lb
    (Real.sqrt_pos.mpr h.pos) h.law

theorem Twisted.regular (h : Twisted a) : RegularSphericalData (-1) 1 a.data :=
  horizonData_regular h.axis

theorem Twisted.rods (h : Twisted a) :
    ∃ v w, LensRods.Twisting a.data v w := LensRods.of_profile h.axis

def gauge (a b : Space) (u : ℝ) := a.ω 0 - u*b.ω 0

theorem Twisted.omega (h : Twisted a) (r : Twisted b) (kk : a.K = b.K)
    (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q) (ht : t ∈ I) :
    a.ω t = gauge a b u + u*b.ω (u*t) := by
  let g := fun x => a.ω x - u*b.ω (u*x)
  have d (x) (hx : x ∈ J) : HasDerivAt g 0 x := by
    have du : HasDerivAt (fun y => u*y) u x := by
      simpa only [mul_one] using! (hasDerivAt_id' x).const_mul u
    refine ((h.law x hx).fun_sub (((r.law _ (sign_maps sg hx)).comp x du).const_mul u)).congr_deriv ?_
    obtain ⟨eg,ep,_⟩ := same _ (Ioo_subset_Icc_self hx)
    rw [kk,eg,ep,mul_left_comm,← sq,sg,mul_one,sub_self]
  have eq : EqOn g (fun _ => gauge a b u) J := by
    intro x hx
    have zero : (0:ℝ) ∈ J := by constructor <;> norm_num
    have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (d x hx).deriv) hx zero
    simpa [g,gauge] using e
  have ci : Continuous (fun y => u*y) := by fun_prop
  have mi : MapsTo (fun y => u*y) I I := by
    have hp := (sign_maps sg).closure ci
    rwa [show closure J = I from closure_Ioo (by norm_num)] at hp
  have gc : ContinuousOn g I :=
    h.smooth.continuousOn.sub (continuousOn_const.mul
      (r.smooth.continuousOn.comp ci.continuousOn mi))
  exact sub_eq_iff_eq_add.mp (closed_eq gc continuousOn_const eq ht)

abbrev Plane := LensAxes.V

def Angle (a b : Space) (u : ℝ) (sg : u^2 = 1) : Plane ≃ₗ[ℝ] Plane where
  toFun w := ![w 0 + gauge a b u * w 1, u*w 1]
  invFun w := ![w 0 - gauge a b u * (u*w 1), u*w 1]
  left_inv w := by
    ext i
    fin_cases i <;> simp [← mul_assoc,← sq,sg]
  right_inv w := by
    ext i
    fin_cases i <;> simp [← mul_assoc,← sq,sg]
  map_add' w y := by ext i; fin_cases i <;> simp [mul_add]; ring
  map_smul' z w := by ext i; fin_cases i <;> simp <;> ring

def swap (u : ℝ) : Bool := decide (u = -1)

theorem orient (sg : u^2 = 1) (x : ℝ) : LensAxes.orient (swap u) x = u*x := by
  rcases sq_eq_one_iff.mp sg with e|e <;> rw [e] <;> norm_num [swap,LensAxes.orient]

private theorem gram (a : Space) (x : ℝ) (w y : Plane) :
    LensAxes.pair a.data x w y =
    a.P x * (w 0 + a.ω x*w 1) * (y 0 + a.ω x*y 1) +
      (a.Q x / a.G x) / a.P x * w 1 * y 1 := by
  simp [LensAxes.pair,OrbitData.gram,Space.data,horizonData,
    Matrix.mulVec_apply_eq_sum, dotProduct, Fin.sum_univ_two]
  ring

theorem Twisted.matching (h : Twisted a) (r : Twisted b) (kk : a.K = b.K)
    (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q) :
    LensAxes.Match a.data b.data (swap u) (Angle a b u sg) := by
  constructor
  · intro x hx w y
    obtain ⟨hg,hp,hq⟩ := same x hx
    rw [gram,gram,orient sg,hg,hp,hq,h.omega r kk sg same hx]
    simp only [Angle,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring_nf
    simp only [sg,mul_one,one_mul]
  · intro x hx
    obtain ⟨hg,hp,hq⟩ := same x hx
    have pn := (a.model.pp _ hx).ne'
    have qn := hp.trans_ne pn
    simp only [Function.comp_apply,orient sg,Space.data,
      horizonData_det _ _ _ _ pn,horizonData_det _ _ _ _ qn,hg,hq]
  · ext i
    fin_cases i <;> simp [Angle]

#print axioms Twisted.regular
#print axioms Twisted.rods
#print axioms Twisted.omega
#print axioms Twisted.matching
end PC3461.Global
end
