import GlobalLeaves

/- The map carries each regular horizon section onto a complete regular
section, and their closures onto each other in the ambient spaces. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {a b : Space} {x y : E} {j u : ℝ}
    {Y Z : Type*} {π : E → Y} {ρ : E → Z} {φ : Y → Z} {Δ : AddSubgroup Plane}

theorem move_slice (a b : Space) (j : ℝ) (sg : u^2 = 1) (xy : X y = u*X x)
    {z : E} (hz : z ∈ slice x) : y + push a b j u (z-x) ∈ slice y := by
  constructor
  · change ξ (y + push a b j u (z-x)) ∈ J
    rw [map_add,push_x,map_sub,show ξ y = u*ξ x from xy,mul_sub,add_sub_cancel]
    exact sign_maps sg hz.1
  · rw [add_sub_cancel_left]
    exact push_vert a b j u hz.2

theorem Uniform.onto (q : Projects Δ ρ) (ha : Twisted a) (vary : Varying a)
    (h : Uniform a b π ρ φ j u) (hx : x ∈ band) (hy : y ∈ band) (rep : ρ y = φ (π x)) :
    φ '' (π '' slice x) = ρ '' slice y := by
  obtain ⟨v',hv',ey,ev,js,sg⟩ := h.coords vary hx
  have xy : X y = u*X x := by
    obtain ⟨w,_,hw⟩ := (q v' y hv' hy).mp (ev.trans rep.symm)
    rw [hw,shift_X,ey]
  have yx : X x = u*X y := by rw [xy,← mul_assoc,← sq,sg,one_mul]
  have e := h.formula q ha vary hx hy rep
  ext z
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,move_slice a b j sg xy ht,(e t ht).symm⟩
  rintro ⟨w,hw,rfl⟩
  have hit := move_slice b a j sg yx hw
  refine ⟨_,⟨_,hit,rfl⟩,?_⟩
  rw [e _ hit,add_sub_cancel_left,push_left b a js sg,add_sub_cancel]

variable [TopologicalSpace Y] [TopologicalSpace Z] {R : Y → ℝ} {S : Z → ℝ}

/-- A common vertical linear part on every regular section and equality
of completed sections. No global trivialization of the angles on the
source or target is assumed. -/
theorem sections {ψ : Y ≃ₜ Z} (src : Ambient π R) (tgt : Ambient ρ S)
    (q : Projects Δ ρ) (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (h : Overlap a b π ρ ψ) :
    ∃ j u, j^2 = 1 ∧ u^2 = 1 ∧ ∀ x ∈ band, ∃ y ∈ band, ρ y = ψ (π x) ∧
      X y = u*X x ∧ (∀ z ∈ slice x, ψ (π z) = ρ (y + push a b j u (z-x))) ∧
      ψ '' (π '' slice x) = ρ '' slice y ∧
      ψ '' closure (π '' slice x) = closure (ρ '' slice y) := by
  obtain ⟨j,u,act⟩ := (h.regular src tgt ha vary).2.uniform q ha hb vary
  obtain ⟨_,_,_,_,js,sg⟩ := act.coords vary origin
  refine ⟨j,u,js,sg,fun x hx => ?_⟩
  obtain ⟨y,hy,xy,rep,_⟩ := act.coords vary hx
  have e := act.onto q ha vary hx hy rep
  exact ⟨y,hy,rep,xy,act.formula q ha vary hx hy rep,e,by rw [ψ.image_closure,e]⟩

#print axioms Uniform.onto
#print axioms sections
end PC3461.Global
end
