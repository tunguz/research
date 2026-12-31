import Turns.ReversalMixedPhaseExplicitTensor
import Turns.ReversalMixedPhaseExplicitDiff

/-!
# The two explicit contributions at total degree two

Differentiating the already saturated logarithm in the explicit grading
amounts to extracting coefficients zero and one of the cleared quotient.
This leaves exactly one linear term for each marker and no higher powers.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree
open Turns.Projection.Jet Turns.Projection.Mixed Pole.Explicit

variable {R : Type*} [CommRing R]

theorem differential (B P Q r a y : R) (G : R⟦X⟧)
    (h : G * den (C B) (C r * X) (C a * X) (C y) =
      num (C B) (C P) (C Q) (C r * X) (C a * X) (C y)) :
    -coeff 1 G * (1-y)^2 = r * dr B P Q y + a * da B P Q y := by
  have h₀ := congrArg constantCoeff h
  have h₁ := congrArg (coeff 1) h
  simp only [den,num,pow_two,map_add,map_mul,map_sub,map_one,map_ofNat,constantCoeff_C,
    constantCoeff_X,coeff_one_mul,coeff_C,coeff_X,ite_true,ite_false,Nat.one_ne_zero,
    mul_zero,zero_mul,mul_one,one_mul,sub_zero,add_zero,zero_add] at h₀ h₁
  have h2 : coeff 1 (2 : R⟦X⟧) = 0 := by
    rw [← map_ofNat (C : R →+* R⟦X⟧),coeff_C,ite_eq_right (by decide)]
  simp only [h2,coeff_one,Nat.one_ne_zero,ite_false] at h₁
  unfold dr da
  linear_combination
    (r*y*(2-y)+a*(-y+y*(B-1)*(1-y)-2*y*B*(1-y+y*B)))*h₀ - (1-y)*h₁

theorem scaled_order [Algebra ℚ R] (B P Q r a : R) :
    -slice 1 (coeff 1 (Face.one.faceLog (RingHom.id R⟦X⟧)
      (data (C B) (C P) (C Q) (C r * X) (C a * X)))) * (1-X)^2 =
      C r * dr (C B) (C P) (C Q) X + C a * da (C B) (C P) (C Q) X := by
  have h := congrArg (transpose R) (active_log (C B) (C P) (C Q) (C r * X) (C a * X))
  apply differential
  simp only [den,num,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
    Face.transpose_X,Face.transpose_CC,Face.transpose_CX] at h
  exact h

theorem split_order (G A D : R⟦X⟧⟦X⟧) (j : ℕ) (f g : R⟦X⟧)
    (h : -G * (1-X)^2 = A + D)
    (ha : A = PowerSeries.map C f)
    (hd : D = C X * PowerSeries.map C g) :
    -slice j G * (1-X)^2 = if j = 0 then f else if j = 1 then g else 0 := by
  have he := congrArg (transpose R) h
  rw [ha,hd,map_mul,map_neg,map_pow,map_sub,map_one,map_add,map_mul,
    Face.transpose_X,Face.transpose_CX,Pole.transpose_map_C,Pole.transpose_map_C] at he
  have ht := congrArg (coeff j) he
  rw [← map_one (C : R⟦X⟧ →+* R⟦X⟧⟦X⟧), ← map_sub, ← map_pow, coeff_mul_C,map_neg,
    map_add,coeff_C,coeff_mul_C,coeff_X] at ht
  rw [slice,ht]
  split_ifs <;> first | omega | simp

theorem active_order [Algebra ℚ R] (B P Q r : R) (j : ℕ) :
    -slice j (slice 1 (coeff 1 (Face.one.faceLog (RingHom.id (A R))
      (data (C (C B)) (C (C P)) (C (C Q)) (C (C r)*X) (C X*X))))) * (1-X)^2 =
      if j = 0 then C r*dr (C B) (C P) (C Q) X else
      if j = 1 then da (C B) (C P) (C Q) X else 0 := by
  exact split_order _ _ _ _ _ _ (scaled_order (C B) (C P) (C Q) (C r) X)
    (by simp [dr,map_ofNat]) (by simp [da,map_ofNat])

end Turns.ReversalMixed.Phase.Explicit
