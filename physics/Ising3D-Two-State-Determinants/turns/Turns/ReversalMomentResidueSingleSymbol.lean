import Turns.ReversalMomentResidueSingleMark

/-!
# The unrestricted symbol is affine in Y on the one-axis face

The weight parameters are still independent, including the repeated-root
discriminant parameter j. In particular the A₂ term is retained.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone.SingleFace
open PowerSeries LastPole.Tensor

variable {R A : Type*} [CommRing R] [CommRing A]

def frontH (x j p e Y W : R) :=
  (1-x)^2 + Y*W^2*(2*p+8*e)*((1-x)^2+2*j) + j*(Y-2)

def frontU (x j q g b Y W : R) :=
  (Y*W^2*(2*g) + Y*W*b)*((1-x)^2+2*j) + q*(Y-4)

private theorem collect (x j q p e g b d₂ d₃ Y W : R) :
    core ![frontH x j p e Y W, H x j d₂, H x j d₃]
      ![frontU x j q g b Y W, U q d₂, U q d₃] -
      e * Δ x j 0 * (d₂*(Y*W^2)*(H x j d₃+U q d₃) + d₃*(Y*W^2)*(H x j d₂+U q d₂)) =
      affine x j q p e g b d₂ d₃ Y W := by
  simp [core,affine,E,A₀,A₁,A₂,V,T,frontH,frontU]
  ring

variable (f : SingleFace R A)

private theorem topH_eq (x j p e : R) :
    f.topH x j p e =
      ![frontH (f.center x) (f.center j) (f.center p) (f.center e) (C (C f.Y)) (C X),
        H (f.center x) (f.center j) (C (C f.d₂)),
        H (f.center x) (f.center j) (C (C f.d₃))] := by
  funext i
  fin_cases i <;> simp [topH,inactive,inverse,H,frontH]

private theorem topU_eq (x j q g b : R) :
    f.topU x j q g b =
      ![frontU (f.center x) (f.center j) (f.center q) (f.center g) (f.center b) (C (C f.Y)) (C X),
        U (f.center q) (C (C f.d₂)),
        U (f.center q) (C (C f.d₃))] := by
  funext i
  fin_cases i <;> simp [topU,inactive,inverse,U,frontU]
  all_goals ring

theorem mark_symbol (x j q p e g b : R) :
    f.mark (symbol x j q p e g b) =
      affine (f.center x) (f.center j) (f.center q) (f.center p) (f.center e) (f.center g)
        (f.center b) (C (C f.d₂)) (C (C f.d₃)) (C (C f.Y)) (C X) := by
  rw [mark_raw,rawFace,← collect]
  simp [topH_eq,topU_eq,topPair,inactive,inverse]

theorem mark_log_symbol [Algebra ℚ R] [Algebra ℚ A] (x j q p e g b : R) :
    f.mark (logOf (symbol x j q p e g b)) =
      logOf (affine (f.center x) (f.center j) (f.center q) (f.center p) (f.center e) (f.center g)
        (f.center b) (C (C f.d₂)) (C (C f.d₃)) (C (C f.Y)) (C X)) := by
  rw [f.mark_log (cone_symbol _ _ _ _ _ _ _) (symbol_const _ _ _ _ _ _ _),mark_symbol]

end Turns.ReversalMoment.Cone.SingleFace
