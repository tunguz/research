import PolarGauge

/- At either center, x−xᵢ has nonzero first derivative in ρ².
The determinant and the norm of a primitive circle therefore
have simple one-sided derivatives whose product equals four. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Polar
variable {R : ℝ} {f F : ℝ → ℝ}

theorem second_zero (h : EvenRay R F) (hr : 0<R)
    (e : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^2*F t) :
    deriv (deriv f) 0 = 2*F 0 := by
  let g := fun t => 2*t*F t+t^2*deriv F t
  have k : deriv f =ᶠ[𝓝 (0:ℝ)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds (zero_in hr),e.eventually_nhds] with t ht et
    have q := ((hasDerivAt_id' t).fun_pow 2).fun_mul (diff h.smooth ht)
    apply (q.congr_of_eventuallyEq et).deriv.trans
    unfold g
    norm_num
  have d : HasDerivAt g (2*F 0) 0 := by
    have z := hasDerivAt_id' (0:ℝ)
    have h₁ := diff h.smooth (zero_in hr)
    have h₂ := diff h.derivative.smooth (zero_in hr)
    apply (((z.const_mul 2).fun_mul h₁).fun_add ((z.fun_pow 2).fun_mul h₂)).congr_deriv
    norm_num
  exact k.deriv_eq.trans d.deriv

namespace Raw
variable {k : Raw} {s : ℝ}
namespace Axis
variable (a : k.Axis s)

theorem quotient (h : EvenRay a.R F)
    (e : ∀ t ∈ Ico 0 a.R, f (k.ray s t) = t^2*F t) :
    a.slope f 0 = s*(2*F 0/Real.sqrt (a.D 0)) := by
  have k' : ∀ᶠ t in 𝓝 (0:ℝ), k.reflect s f t = t^2*F t := by
    filter_upwards [isOpen_Ioo.mem_nhds (zero_in a.pos)] with t ht
    rw [reflect,e |t| ⟨abs_nonneg _,abs_lt.mpr ht⟩,sq_abs,h.at_abs ht]
  rw [slope,ratio,dslope_same,second_zero h a.pos k']

theorem determinant_rate :
    a.slope k.det 0 = s*(2*a.D 0/Real.sqrt (a.D 0)) := a.quotient a.D_even a.D_eq

theorem norm_rate :
    a.slope (k.H.axisNormSquared a.u) 0 = s*(2/Real.sqrt (a.D 0)) := by
  rw [a.quotient a.N_even a.N_eq,a.N_unit,mul_one]

theorem positive : 0 < 2*a.D 0/Real.sqrt (a.D 0) := by
  have h := a.D_pos 0 (zero_in a.pos)
  positivity

theorem unit : a.slope k.det 0*a.slope (k.H.axisNormSquared a.u) 0 = 4 := by
  have h := a.D_pos 0 (zero_in a.pos)
  rw [a.determinant_rate,a.norm_rate,mul_mul_mul_comm,← sq,a.sign,one_mul,div_mul_div_comm,
    ← sq,Real.sq_sqrt h.le]
  field_simp
  norm_num
end Axis

namespace Geometry
variable (g : k.Geometry)

theorem dleft (h : g.Good f) :
    derivWithin (f ∘ k.distance) (Icc 0 k.b) 0 = g.left.slope f 0 := by
  have hx := left_mem_Icc.mpr g.ordered.le
  rw [(h.dr hx).derivWithin (uniqueDiffOn_Icc g.ordered _ hx),Function.comp_apply,g.at_left]
  simp [rate,fill]

theorem dright (h : g.Good f) :
    derivWithin (f ∘ k.distance) (Icc 0 k.b) k.b = g.right.slope f 0 := by
  have hx := right_mem_Icc.mpr g.ordered.le
  rw [(h.dr hx).derivWithin (uniqueDiffOn_Icc g.ordered _ hx),Function.comp_apply,g.at_right]
  simp [rate,fill,g.length.ne']

theorem axis_left : RegularAxis 0 k.b 0 g.data g.left.u := by
  refine ⟨?_,?_,?_⟩
  · change 0 < k.g11 (k.distance 0)+k.g22 (k.distance 0)
    rw [g.at_left]
    simpa using g.left.trace
  · change (k.H.gram (k.distance 0)).mulVec g.left.u = 0
    rw [g.at_left]
    simpa using g.left.collapse
  rw [g.determinant,g.norm,g.dleft g.goodD,g.dleft (g.good_norm _)]
  exact g.left.unit

theorem axis_right : RegularAxis 0 k.b k.b g.data g.right.u := by
  refine ⟨?_,?_,?_⟩
  · change 0 < k.g11 (k.distance k.b)+k.g22 (k.distance k.b)
    rw [g.at_right]
    simpa using g.right.trace
  · change (k.H.gram (k.distance k.b)).mulVec g.right.u = 0
    rw [g.at_right]
    simpa using g.right.collapse
  rw [g.determinant,g.norm,g.dright g.goodD,g.dright (g.good_norm _)]
  exact g.right.unit

theorem regular : RegularSphericalData 0 k.b g.data := by
  refine ⟨g.ordered,g.smooth_gamma,g.good11.descend,g.good12.descend,g.good22.descend,
    fun _ _ => g.gamma_pos _,fun _ ht => g.positive _ (g.inside ht),?_,?_,
    ⟨_,_,g.axis_left,g.axis_right,g.independent⟩⟩
  · rw [g.determinant,Function.comp_apply,Function.comp_apply,g.at_left,g.at_right]
    exact ⟨by simpa using g.left.at_axis,by simpa using g.right.at_axis⟩
  rw [g.determinant,g.dleft g.goodD,g.dright g.goodD,g.left.determinant_rate,
    g.right.determinant_rate,one_mul,neg_one_mul]
  exact ⟨g.left.positive,neg_neg_of_pos g.right.positive⟩

#print axioms dleft
#print axioms dright
#print axioms axis_left
#print axioms axis_right
#print axioms regular
end Geometry
end Raw
end PC3461.Polar
end
