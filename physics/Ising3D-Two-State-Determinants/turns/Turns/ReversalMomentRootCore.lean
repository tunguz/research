import Turns.ReversalMomentResidueSingleDefs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Congruences of the affine face

A subring of the product records a pair of compatible evaluations.
Evaluating at x = j = q = 0 leaves the active parameters unchanged.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic
open Cone.SingleFace LastPole.Tensor

section
variable {R : Type*} [CommRing R]

theorem face_congr (S : Subring (R × R)) {x j q p e g b d₂ d₃ : R}
    (hx : (x,0) ∈ S) (hj : (j,0) ∈ S) (hq : (q,0) ∈ S)
    (hp : (p,p) ∈ S) (he : (e,e) ∈ S) (hg : (g,g) ∈ S) (hb : (b,b) ∈ S)
    (hd₂ : (d₂,d₂) ∈ S) (hd₃ : (d₃,d₃) ∈ S) :
    (E x j q d₂ d₃,1) ∈ S ∧
    (-A₀ x j q p e g d₂ d₃,-(2*p+8*e)+e*(d₂+d₃)) ∈ S ∧
    (-A₁ x j q b d₂ d₃,0) ∈ S ∧ (-A₂ x j q d₂ d₃,0) ∈ S := by
  let X : S := ⟨_,hx⟩
  let J : S := ⟨_,hj⟩
  let Q : S := ⟨_,hq⟩
  let P : S := ⟨_,hp⟩
  let G : S := ⟨_,hg⟩
  let F : S := ⟨_,he⟩
  let B : S := ⟨_,hb⟩
  let d : S := ⟨_,hd₂⟩
  let f : S := ⟨_,hd₃⟩
  have h2 : ((2:S) : R × R).2 = 2 := rfl
  have h8 : ((8:S) : R × R).2 = 8 := rfl
  refine ⟨?_,?_,?_,?_⟩
  · convert (E X J Q d f).property using 1
    apply Prod.ext
    · rfl
    · simp [E,V,T,H,U,X,J,Q,d,f]
  · convert (-(A₀ X J Q P F G d f)).property using 1
    apply Prod.ext
    · rfl
    · simp [A₀,V,T,H,U,Δ,X,J,Q,P,F,G,d,f,h2,h8]
      ring
  · convert (-(A₁ X J Q B d f)).property using 1
    apply Prod.ext
    · rfl
    · simp [A₁,T,H,U,X,J,Q,B,d,f]
  · convert (-(A₂ X J Q d f)).property using 1
    apply Prod.ext
    · rfl
    · simp [A₂,V,T,H,U,X,J,Q,d,f]

end
end Turns.ReversalMoment.Analytic
