import Turns.ReversalMomentResidueTensor

/-!
# Nonnegative scaling at the last pole

For a chosen active axis, put w=s² and v=1. For each of the other axes,
put w=1 and v=s². After scaling by the parameter weights and these axis
weights, the full determinant has the factor w₁w₂w₃. The quotient is a
polynomial even at s=0. This is the nonnegative-weight assertion before
the reciprocal factors and the logarithm.
-/

namespace Turns.LastPole.Tensor
open ReversalTensor

variable {R : Type*} [CommRing R]

def scaledW (τ d s w v : R) := v*τ^2 - 2*(2-s*τ)*d + w*d^2

def scaledH (x j p e τ d s w v : R) :=
  d * Dx x (s*τ) (w*d) + v*(2*p+8*e)*(1-s*τ)*(Dx x (s*τ) (w*d) + 2*j*(1-s*τ)) +
    s^2*(p+2*e)*scaledW τ d s w v + j*(v*τ^2 + w*d^2 - 2*d)

def scaledU (x j q e γ b τ d s w v : R) :=
  (v*(γ*(1-s*τ) + b*τ) - s*b*d) * (Dx x (s*τ) (w*d) + 2*j*(1-s*τ)) +
    (q-s^2*e)*scaledW τ d s w v

theorem scaled_W (τ d s w v : R) (hw : w*v = s^2) :
    Wn (s*τ) (w*d) = w * scaledW τ d s w v := by
  unfold Wn scaledW
  linear_combination -τ^2 * hw

theorem scaled_H (x j p e τ d s w v : R) (hw : w*v = s^2) :
    Hn x j (s^2*p) (s^2*e) (s*τ) (w*d) = w * scaledH x j p e τ d s w v := by
  rw [Hn, scaled_W _ _ _ _ _ hw, scaledH]
  linear_combination -((2*p+8*e)*(1-s*τ)*(Dx x (s*τ) (w*d)+2*j*(1-s*τ)) + j*τ^2)*hw

theorem scaled_U (x j q e γ b τ d s w v : R) (hw : w*v = s^2) :
    Un x j q (s^2*e) (s^2*γ) (s*b) (s*τ) (w*d) =
      w * scaledU x j q e γ b τ d s w v := by
  rw [Un, scaled_W _ _ _ _ _ hw, scaledU]
  linear_combination -((γ*(1-s*τ)+b*τ)*(Dx x (s*τ) (w*d)+2*j*(1-s*τ)))*hw

def scaledPair (s w v w' v' d d' : R) := w*v'*d^2 - 2*s^2*d*d' + w'*v*d'^2

theorem scaled_pair (s w v w' v' d d' : R) (hw : w*v = s^2) (hw' : w'*v' = s^2) :
    s^2 * (w*d - w'*d')^2 = w*w' * scaledPair s w v w' v' d d' := by
  unfold scaledPair
  linear_combination -(w'*d')^2 * hw - (w*d)^2 * hw'

def scaledNumerator (h u d w v : Fin 3 → R) (s e δ : R) :=
  core h u - e*δ * (scaledPair s (w 0) (v 0) (w 1) (v 1) (d 0) (d 1) * (h 2+u 2)
    + scaledPair s (w 1) (v 1) (w 2) (v 2) (d 1) (d 2) * (h 0+u 0)
    + scaledPair s (w 2) (v 2) (w 0) (v 0) (d 2) (d 0) * (h 1+u 1))

private theorem scale_core (h u d w v : Fin 3 → R) (s e δ : R)
    (hw : ∀ i, w i * v i = s^2) :
    numerator (fun i => w i * h i) (fun i => w i * u i) (fun i => w i * d i) (s^2*e) δ =
      w 0 * w 1 * w 2 * scaledNumerator h u d w v s e δ := by
  unfold numerator scaledNumerator core
  dsimp
  linear_combination
    -(e*δ*w 2*(h 2+u 2))*scaled_pair _ _ _ _ _ (d 0) (d 1) (hw 0) (hw 1)
    - (e*δ*w 0*(h 0+u 0))*scaled_pair _ _ _ _ _ (d 1) (d 2) (hw 1) (hw 2)
    - (e*δ*w 1*(h 1+u 1))*scaled_pair _ _ _ _ _ (d 2) (d 0) (hw 2) (hw 0)

def scaled (x j q p e γ b τ s : R) (d w v : Fin 3 → R) :=
  scaledNumerator (fun i => scaledH x j p e τ (d i) s (w i) (v i))
    (fun i => scaledU x j q e γ b τ (d i) s (w i) (v i)) d w v s e (Δ x j (s*τ))

theorem scale_tensor (r j q p e g b τ s : R) (d w v : Fin 3 → R)
    (hw : ∀ i, w i*v i = s^2) :
    invariantTensor (restore (point r j q (s^2*p) (s^2*e) (s^2*g) (s*b)))
      (1-s*τ) (fun i => 2-s*τ-w i*d i) =
        w 0 * w 1 * w 2 * scaled (1-2*r) j q p e (2*g) b τ s d w v := by
  rw [pole_tensor _ _ _ _ _ _ _ _ (fun i => w i*d i)]
  have hh (i : Fin 3) := scaled_H (1-2*r) j p e τ (d i) s _ _ (hw i)
  have hu (i : Fin 3) := scaled_U (1-2*r) j q e (2*g) b τ (d i) s _ _ (hw i)
  simp only [hh,hu,show 2 * (s^2*g) = s^2*(2*g) by ring]
  exact scale_core _ _ _ _ _ _ _ _ hw



/-- The initial form when just the first axis is active. This keeps x
as an arbitrary ring element, so the identity holds in every x-degree. -/
theorem initial_one (x p e γ b τ d₁ d₂ d₃ : R) :
    scaled x 0 0 p e γ b τ 0 ![d₁,d₂,d₃] ![0,1,1] ![1,0,0] =
      (1-x)^2 * d₂*d₃ * ((d₁ + 2*p+8*e)*Dx x 0 d₂*Dx x 0 d₃ -
        e*(1+x)^2*(d₂*Dx x 0 d₃+d₃*Dx x 0 d₂)) := by
  simp [scaled, scaledNumerator, scaledH, scaledU, core, scaledPair, Δ]
  rw [show Dx x 0 0 = (1-x)^2 by simp [Dx]]
  ring

/-- With two active axes the cleared initial form has one inactive
factor d₃. The remaining determinant supplies the pair contribution. -/
theorem initial_two (p e γ b τ d₁ d₂ d₃ : R) :
    scaled 0 0 0 p e γ b τ 0 ![d₁,d₂,d₃] ![0,0,1] ![1,1,0] =
      d₃ * ((d₁ + 2*p+8*e-e*d₃)*(d₂ + 2*p+8*e-e*d₃) -
        (γ+e*d₃+b*τ)^2) := by
  simp [scaled, scaledNumerator, scaledH, scaledU, core, scaledPair, Δ, Dx]
  ring

/-- The normalization formula for the single-axis root as an equality
in any ring containing the two required inverse series. -/
theorem initial_root (x p e γ b τ d₁ d₂ d₃ a₂ a₃ : R)
    (h₂ : a₂ * Dx x 0 d₂ = 1) (h₃ : a₃ * Dx x 0 d₃ = 1) :
    scaled x 0 0 p e γ b τ 0 ![d₁,d₂,d₃] ![0,1,1] ![1,0,0] =
      (1-x)^2 * d₂*d₃ * Dx x 0 d₂ * Dx x 0 d₃ *
        (d₁ - (-(2*p+8*e) + e*(1+x)^2*(d₂*a₂ + d₃*a₃))) := by
  rw [initial_one]
  linear_combination
    ((1-x)^2*d₂*d₃*e*(1+x)^2*d₂*Dx x 0 d₃)*h₂ +
    ((1-x)^2*d₂*d₃*e*(1+x)^2*d₃*Dx x 0 d₂)*h₃

/-- The first residue relation gives the C used in the two-axis
determinant after specializing the remaining phase. -/
theorem pair_C (p e Z : R) (hp : 2*p + 4*e = 0) :
    2*p + 8*e-e*(2-Z) = e*(2+Z) := by
  linear_combination hp

end Turns.LastPole.Tensor
