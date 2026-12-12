import NormGram

/- Metric and one-form in the original real Killing basis. The
angular matrix is the actual Gram matrix of the starting data. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Norm
open Global AdSGeometry PositiveReduction

def raised (x z : E) : Plane := ![θ z+r x*v z,η z]

def metric (d : OrbitData) (c : ℝ) (x y z : E) :=
  d.gamma (ξ x)*(v y*r z+r y*v z-c*r x^2*v y*v z) +
  ξ y*ξ z/d.determinant (ξ x) + LensAxes.pair d (ξ x) (raised x y) (raised x z)

def form (d : OrbitData) (x y : E) :=
  d.hRadial (ξ x)*ξ y+d.hAngular (ξ x) 0*θ y+d.hAngular (ξ x) 1*η y

namespace Frame
variable {Λ a b : ℝ} {d : OrbitData} (p : Frame Λ a b d) {x : E}

theorem raised_eq (x z : E) :
    raised (p.change x) (p.tangent z) = p.angles (raised x z) := by
  ext i
  fin_cases i
  · change p.c*θ z+p.c*r x*v z=p.c*(θ z+r x*v z)
    ring
  rfl

theorem expression (hx : x ∈ band) (y z : E) :
    p.space.chart.g x y z = metric p.space.data 1 x y z := by
  have hi : ξ x ∈ I := Ioo_subset_Icc_self hx
  have pp := p.space.model.pp _ hi
  unfold metric
  rw [factor,show p.space.data.determinant (ξ x) = p.space.Q (ξ x)/p.space.G (ξ x)
    from horizonData_det _ _ _ _ pp.ne']
  change (metricChart p.G p.P p.Qn p.om).g x y z =
    p.G (ξ x)*(v y*r z+r y*v z-1*r x^2*v y*v z) +
    ξ y*ξ z/(p.Qn (ξ x)/p.G (ξ x)) +
    (p.P (ξ x)*(θ y+r x*v y+p.om (ξ x)*η y)*(θ z+r x*v z+p.om (ξ x)*η z)+
      p.Qn (ξ x)/p.G (ξ x)/p.P (ξ x)*η y*η z)
  rw [evaluate]
  ring

theorem pullback (hx : ξ x ∈ Ioo a b) (y z : E) :
    p.space.chart.g (p.change x) (D p.change x y) (D p.change x z) =
      -Λ*metric d p.c x y z := by
  have hi : ψ a b (ξ x) ∈ J := (p.maps x).mpr hx
  have hj := Ioo_subset_Icc_self hi
  have c := p.pc
  have l := p.neg.ne
  have u := p.alpha_pos
  have e : p.space.data.gamma (ξ (p.change x)) = -Λ*d.gamma (ξ x)/p.c := by
    change p.G (ψ a b (ξ x)) = _
    rw [G,p.right]
  rw [p.expression hi,D,(p.derivative x).fderiv,metric,e,p.raised_eq,p.raised_eq,
    show ξ (p.change x) = ψ a b (ξ x) from rfl,p.gram hj,p.determinant hj,p.right,
    metric,mul_add,add_left_inj,mul_add]
  change -Λ*d.gamma (ξ x)/p.c * (v y*(p.c*r z)+p.c*r y*v z-1*(p.c*r x)^2*v y*v z) +
    α a b*ξ y*(α a b*ξ z)/((α a b)^2/(-Λ)*d.determinant (ξ x)) = _
  congr 1 <;> field_simp

theorem pullback_form (hx : ξ x ∈ Ioo a b) {y : E} (hy : y ∈ V) :
    oneForm p.space.chart (p.change x) (D p.change x y) = form d x y := by
  have hi : ψ a b (ξ x) ∈ J := (p.maps x).mpr hx
  have hp := p.data.pp _ (Ioo_subset_Icc_self hx)
  have hg := p.data.pg _ (Ioo_subset_Icc_self hx)
  have c := p.pc
  have dl := p.delta_ne
  have l := p.neg.ne
  have u := p.alpha_pos
  have dm : deriv p.G (ψ a b (ξ x)) =
      -Λ*(deriv d.gamma (ξ x)*(1/α a b))/p.c := by
    have e := (((dif p.reg.smooth_gamma hx).comp_of_eq _ (dφ a b (ψ a b (ξ x)))
      (p.right _).symm).const_mul (-Λ)).div_const p.c
    exact e.deriv
  have hv : p.tangent y ∈ V := by
    refine ⟨(memV.mp hy).1,?_⟩
    change p.c*r y = 0
    rw [(memV.mp hy).2,mul_zero]
  rw [D,(p.derivative x).fderiv,oneForm,logPart,p.space.dx (x := p.change x) hi,p.space.metric.warp,
    angular,p.space.first _ hv,p.space.metric.warp]
  change -(deriv p.G (ψ a b (ξ x))*(α a b*ξ y)/p.G (ψ a b (ξ x)))+
    p.P (ψ a b (ξ x))*(p.c*θ y+p.om (ψ a b (ξ x))*(p.δ*η y))/p.G (ψ a b (ξ x)) =
    -deriv d.gamma (ξ x)/d.gamma (ξ x)*ξ y +
    d.g11 (ξ x)/d.gamma (ξ x)*θ y+d.g12 (ξ x)/d.gamma (ξ x)*η y
  rw [dm,G,P,om,p.right]
  field_simp
  ring

#print axioms pullback
#print axioms pullback_form
end Frame
end PC3461.Norm
end
