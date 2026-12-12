import NormSpace

/- Explicit affine change of the spacetime chart. Translation to the
centered volume interval and scalings of the radius and both angles
are performed together. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Norm.Frame
open Global AdSGeometry

variable {Λ a b : ℝ} {d : OrbitData} (p : Frame Λ a b d)

def angles : Plane ≃ₗ[ℝ] Plane where
  toFun w := ![p.c*w 0,p.δ*w 1]
  invFun w := ![w 0/p.c,w 1/p.δ]
  left_inv w := by
    have c := p.pc
    have t := p.delta_ne
    ext i
    fin_cases i <;> simp <;> field_simp
  right_inv w := by
    have c := p.pc
    have t := p.delta_ne
    ext i
    fin_cases i <;> simp <;> field_simp
  map_add' w z := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' t w := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem angle₁ (w : Plane) : p.angles w 0 = p.c*w 0 := rfl
@[simp] theorem angle₂ (w : Plane) : p.angles w 1 = p.δ*w 1 := rfl

def tangent : E →L[ℝ] E :=
  v.prod ((p.c • r).prod ((α a b • ξ).prod ((p.c • θ).prod (p.δ • η))))

def change (x : E) : E := (v x,p.c*r x,ψ a b (ξ x),p.c*θ x,p.δ*η x)
def undo (x : E) : E := (v x,r x/p.c,φ a b (ξ x),θ x/p.c,η x/p.δ)

theorem left_inverse (x : E) : p.undo (p.change x) = x := by
  have c := p.pc
  have t := p.delta_ne
  change (v x,p.c*r x/p.c,φ a b (ψ a b (ξ x)),p.c*θ x/p.c,p.δ*η x/p.δ) =
    (v x,r x,ξ x,θ x,η x)
  rw [p.right]
  simp only [Prod.mk.injEq,true_and]
  exact ⟨by field_simp,by field_simp,by field_simp⟩

theorem right_inverse (x : E) : p.change (p.undo x) = x := by
  have c := p.pc
  have t := p.delta_ne
  change (v x,p.c*(r x/p.c),ψ a b (φ a b (ξ x)),p.c*(θ x/p.c),p.δ*(η x/p.δ)) =
    (v x,r x,ξ x,θ x,η x)
  rw [p.left]
  simp only [Prod.mk.injEq,true_and]
  exact ⟨by field_simp,by field_simp,by field_simp⟩

theorem smooth_pair : ContDiff ℝ ∞ p.change ∧ ContDiff ℝ ∞ p.undo := by
  constructor
  · unfold change ψ
    fun_prop
  unfold undo φ
  fun_prop

def homeo : E ≃ₜ E where
  toFun := p.change
  invFun := p.undo
  left_inv := p.left_inverse
  right_inv := p.right_inverse
  continuous_toFun := p.smooth_pair.1.continuous
  continuous_invFun := p.smooth_pair.2.continuous

theorem derivative (x : E) : HasFDerivAt p.change p.tangent x := by
  have eq : p.change = fun y => p.tangent y + (0,0,-α a b*a-1,0,0) := by
    funext y
    change (v y,p.c*r y,ψ a b (ξ y),p.c*θ y,p.δ*η y) =
      (v y,p.c*r y,α a b*ξ y,p.c*θ y,p.δ*η y)+(0,0,-α a b*a-1,0,0)
    simp [ψ]
    ring
  rw [eq]
  exact p.tangent.hasFDerivAt.add_const _

theorem maps (x : E) : p.change x ∈ band ↔ ξ x ∈ Ioo a b := by
  change ψ a b (ξ x) ∈ J ↔ _
  rw [← p.opened,p.right]

theorem turns (x : E) (w : Plane) : p.change (shift x w) = shift (p.change x) (p.angles w) := by
  apply coords
  · change v (shift x w) = v (shift _ _)
    rw [shift_v,shift_v]
    rfl
  · change p.c*r (shift x w) = r (shift _ _)
    rw [shift_r,shift_r]
    rfl
  · change ψ a b (ξ (shift x w)) = ξ (shift _ _)
    rw [shift_x,shift_x]
    rfl
  · change p.c*θ (shift x w) = θ (shift _ _)
    rw [shift_theta,shift_theta,angle₁,show θ (p.change x) = p.c*θ x from rfl]
    ring
  · change p.δ*η (shift x w) = η (shift _ _)
    rw [shift_eta,shift_eta,angle₂,show η (p.change x) = p.δ*η x from rfl]
    ring

#print axioms homeo
#print axioms derivative
#print axioms maps
#print axioms turns
end PC3461.Norm.Frame
end
