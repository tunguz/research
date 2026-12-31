import Turns.ReversalRepeatDegreeTranspose

/-!
# Marking one axis by an independent polynomial variable

The outer power series counts ordinary parameter degree. Its coefficients
carry the weight variable W and a polynomial coordinate Y for the negative
power of the distinguished axis. J transposes the two series variables and
includes constants in Y.
-/
noncomputable section
namespace Turns.ReversalMoment.Single

open PowerSeries
open RepeatDegree (transpose coeff_transpose transpose_C transpose_involution)

abbrev B (R : Type*) [CommRing R] := (Polynomial R)⟦X⟧⟦X⟧

def J (R : Type*) [CommRing R] : R⟦X⟧⟦X⟧ →+* B R :=
  (PowerSeries.map (PowerSeries.map Polynomial.C)).comp (transpose R)

def embed (R : Type*) [CommRing R] : R⟦X⟧ →+* B R :=
  PowerSeries.map (PowerSeries.C.comp Polynomial.C)

variable {R : Type*} [CommRing R]

def quad (P₀ P₁ P₂ : R⟦X⟧) : R⟦X⟧⟦X⟧ :=
  C P₀ * X^2 + C P₁ * X + C P₂

def line (Q P₀ P₁ P₂ : R⟦X⟧) : B R :=
  J R (C Q) + C (C Polynomial.X) * J R (quad P₀ P₁ P₂)

def sectionY (F : B R) (j d : ℕ) : R⟦X⟧ :=
  mk fun m => (coeff d (coeff m F)).coeff j

theorem coeff_J (V : R⟦X⟧⟦X⟧) (d m : ℕ) :
    coeff d (coeff m (J R V)) = Polynomial.C (coeff m (coeff d V)) := by
  rw [J, RingHom.comp_apply, coeff_map, coeff_map, coeff_transpose]

theorem J_C (Q : R⟦X⟧) : J R (C Q) = embed R Q := by
  ext1 m
  rw [J, RingHom.comp_apply, transpose_C, coeff_map, coeff_map, map_C, embed, coeff_map]
  rfl

theorem J_X : J R X = C X := by
  have he : transpose R X = C X := by
    simpa only [transpose_C, map_X] using transpose_involution (R:=R) (C X)
  rw [J, RingHom.comp_apply, he, map_C, map_X]

theorem line_eq (Q P₀ P₁ P₂ : R⟦X⟧) :
    line Q P₀ P₁ P₂ = embed R Q + C (C Polynomial.X) *
      (embed R P₀ * C X^2 + embed R P₁ * C X + embed R P₂) := by
  rw [line, quad, map_add, map_add, map_mul, map_pow, map_mul, J_C, J_C, J_C, J_C, J_X]

theorem constant_embed (Q : R⟦X⟧) :
    constantCoeff (embed R Q) = C (Polynomial.C (constantCoeff Q)) := by
  rw [embed, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  rfl

theorem constant_factor (Q : R⟦X⟧) (hQ : constantCoeff Q = 1) :
    constantCoeff (J R (C Q)) = 1 := by
  rw [J_C, constant_embed, hQ, map_one, map_one]

theorem constant_quad (A₀ A₁ A₂ : R⟦X⟧)
    (h₀ : constantCoeff A₀ = 0) (h₁ : constantCoeff A₁ = 0)
    (h₂ : constantCoeff A₂ = 0) : constantCoeff (J R (quad A₀ A₁ A₂)) = 0 := by
  simp only [quad, map_add, map_mul, map_pow, J_C, constant_embed, h₀, h₁, h₂,
    map_zero, zero_mul, zero_add]

end Turns.ReversalMoment.Single
