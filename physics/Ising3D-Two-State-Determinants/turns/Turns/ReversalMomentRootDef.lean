import Turns.ReversalMomentResidueSingleDefs
import Turns.ReversalMomentEstimate
import Turns.ReversalMomentAnalytic

/-!
# Analytic coefficients of the leading root

The variable in each power series is the auxiliary parameter marker.
Scaling the three inactive coordinates towards zero gives a single
strict bound μ for the nonconstant terms and for the error in a₀.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic
open PowerSeries Cone.SingleFace

variable {K : Type} [NormedField K] [IsUltrametricDist K]

def line (x : K) : (Inact K)⟦X⟧ := marker (algebraMap K (Inact K)) x

structure Realized (x j q p e g b : K) (d₂ d₃ : Inact K) (μ : ℝ)
    (a : Root (D K)) : Prop where
  hQ : constantCoeff (E (line x) (line j) (line q) (C d₂) (C d₃)) = 1
  h₀ : constantCoeff
    (A₀ (line x) (line j) (line q) (line p) (line e) (line g) (C d₂) (C d₃)) = 0
  h₁ : constantCoeff (A₁ (line x) (line j) (line q) (line b) (C d₂) (C d₃)) = 0
  h₂ : constantCoeff (A₂ (line x) (line j) (line q) (C d₂) (C d₃)) = 0
  eq₀ : E (line x) (line j) (line q) (C d₂) (C d₃) * (a.a₀ : (Inact K)⟦X⟧) =
    -A₀ (line x) (line j) (line q) (line p) (line e) (line g) (C d₂) (C d₃)
  eq₁ : E (line x) (line j) (line q) (C d₂) (C d₃) * (a.a₁ : (Inact K)⟦X⟧) =
    -A₁ (line x) (line j) (line q) (line b) (C d₂) (C d₃)
  eq₂ : E (line x) (line j) (line q) (C d₂) (C d₃) * (a.a₂ : (Inact K)⟦X⟧) =
    -A₂ (line x) (line j) (line q) (C d₂) (C d₃)
  b₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) 1
  b₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) μ
  b₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ
  initial : Bounded ((a.a₀ : (Inact K)⟦X⟧) -
    (-(2*line p+8*line e)+line e*(C d₂+C d₃))) μ
  small : ∀ ε : ℝ, μ ≤ ε → ‖p‖ ≤ ε → ‖e‖ ≤ ε → Bounded (a.a₀ : (Inact K)⟦X⟧) ε

end Turns.ReversalMoment.Analytic
