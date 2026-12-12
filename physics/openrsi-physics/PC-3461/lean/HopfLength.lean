import HopfPolar

/- Euclidean and Hermitian measurements on the regular sphere. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Hopf
open Global AdSGeometry AdSTwist

variable {x : E} {a : Space}

theorem measurement (a : Space) (hx : x ∈ band) (w : E) :
    herm (z a x) (Dz a x w) =
      (↑(d₁ x * left a w - d₂ x * right a w) : ℂ)*Complex.I := by
  rw [herm,phase_z a hx,differential a hx]
  simp only [speed_contact (depths hx).1,speed_contact (depths hx).2]
  push_cast
  ring

theorem orthogonal (a : Space) (hx : x ∈ band) (w : E) :
    (herm (z a x) (Dz a x w)).re = 0 := by
  rw [measurement a hx]
  simp

theorem angular (a : Space) (hx : x ∈ band) (w : E) :
    contact (z a x) (Dz a x w) = d₁ x * left a w - d₂ x * right a w := by
  rw [contact,measurement a hx]
  simp

private theorem length_aux {t : ℝ} (ht : t ∈ J) (l r v : ℝ) :
    (v/2)^2/(4*((1+t)/2))+(1+t)/2*l^2 +
      ((-v/2)^2/(4*((1-t)/2))+(1-t)/2*(-r)^2) =
    v^2/(4*(1-t^2))+(1-t^2)/4*(l+r)^2 + ((1+t)/2*l - (1-t)/2*r)^2 := by
  have h₁ : 0 < 1+t := by linarith [ht.1]
  have h₂ : 0 < 1-t := by linarith [ht.2]
  rw [show 1-t^2 = (1+t)*(1-t) by ring]
  field_simp
  ring

theorem length (a : Space) (hx : x ∈ band) (w : E) :
    normSq (Dz a x w) = ξ w^2/(4*(1-ξ x^2))+(1-ξ x^2)/4*(left a w+right a w)^2 +
      contact (z a x) (Dz a x w)^2 := by
  rw [angular a hx,normSq,differential a hx]
  simp only [speed_norm (depths hx).1,speed_norm (depths hx).2]
  exact length_aux (show ξ x ∈ J from hx) (left a w) (right a w) (ξ w)

theorem radial (a : Space) (hx : x ∈ band) :
    herm (z a x) (Dz a x AdSTwist.radial) = 0 ∧ Dz a x AdSTwist.radial ≠ 0 := by
  have eq : herm (z a x) (Dz a x AdSTwist.radial) = 0 := by
    rw [measurement a hx]
    have left0 : left a AdSTwist.radial = 0 := by
      change 2*Real.pi * (phase a AdSTwist.radial).1 = 0
      simp [phase,show θ AdSTwist.radial = 0 from rfl,show η AdSTwist.radial = 0 from rfl]
    have right0 : right a AdSTwist.radial = 0 := by
      change 2*Real.pi * (phase a AdSTwist.radial).2 = 0
      simp [phase,show θ AdSTwist.radial = 0 from rfl,show η AdSTwist.radial = 0 from rfl]
    simp [left0,right0]
  refine ⟨eq,?_⟩
  have hi : ξ x ∈ J := hx
  have nz : 0 < 1-ξ x^2 := by nlinarith [hi.1,hi.2]
  have pos : 0 < normSq (Dz a x AdSTwist.radial) := by
    rw [length a hx,show ξ AdSTwist.radial = 1 from rfl]
    positivity
  intro e
  simp [e,normSq] at pos

#print axioms orthogonal
#print axioms length
#print axioms radial
end PC3461.Hopf
end
