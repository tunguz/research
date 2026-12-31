import Turns.ReversalMixedPhaseTwistCombination
import Turns.ReversalMixedPhaseTwistTest

/-! # Principal coefficient after combining the implicit and explicit variations -/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
private theorem map_s {S : Type*} [CommRing S] (φ : R →+* S) (B P Q : R) :
    s₀ (φ B) (φ P) (φ Q) = φ (s₀ B P Q) ∧
    s₁ (φ B) (φ P) (φ Q) = φ (s₁ B P Q) ∧
    s₂ (φ B) (φ P) (φ Q) = φ (s₂ B P Q) ∧
    s₃ (φ B) (φ P) (φ Q) = φ (s₃ B P Q) ∧
    s₄ (φ B) (φ P) (φ Q) = φ (s₄ B P Q) ∧
    s₅ (φ B) (φ P) (φ Q) = φ (s₅ B P Q) := by
  simp [s₀,s₁,s₂,s₃,s₄,s₅,map_ofNat]

theorem combination_test (G : Decay.PoleGroup R)
    (hp : Decay.PoleGroup.factor (1:R) ∈ G.pole) (B P Q : R) (f : R⟦X⟧)
    (h : X*f*(1-X)^3 =
      X * Explicit.dr (C B) (C P) (C Q) X * (1-X) +
      Explicit.da (C B) (C P) (C Q) X * (1-X) +
      implicitNumerator (C B) (C P) 1 (C Q) X) :
    2*coeff 1 (G.test (X*derivative f)) - coeff 2 (G.test (X*derivative f)) = 2*s₁ B P Q := by
  let p := Polynomial.C (s₃ B P Q) + Polynomial.C (s₄ B P Q)*(1-Polynomial.X) +
    Polynomial.C (s₅ B P Q)*(1-Polynomial.X)^2
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := map_s C B P Q
  rw [mul_assoc X f,combination,h₀,h₁,h₂,h₃,h₄,h₅] at h
  apply test₂ G hp f (s₀ B P Q) (s₁ B P Q) (s₂ B P Q) p
  simpa only [p,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_mul,Polynomial.coe_one,
    Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X] using X_mul_cancel h

end Turns.ReversalMixed.Phase
